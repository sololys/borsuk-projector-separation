// tb_quadrics_h2_r45_peres24.sv
// IEEE 1800-2012 testbench compatible with Icarus Verilog 11.0+ for BOTH
// behavioral RTL simulation AND Yosys iCE40UP5K gate-level simulation (cells_sim.v).

`timescale 1ns/1ps

module tb_quadrics_h2_r45_peres24;
    logic clk;
    logic rst_n;

    logic              ray_valid_in, ray_valid_out;
    logic signed [7:0] x_in, y_in, z_in, w_in;
    logic signed [15:0] norm4_out, half_norm4_out, half_red_norm4_out;
    logic signed [7:0] z0_out, z1_out, z2_out, z3_out, z4_out, z5_out, z6_out, z7_out, z8_out;
    logic signed [7:0] h2_x_out, h2_y_out, h2_z_out, h2_w_out;
    logic signed [7:0] r45_x_out, r45_y_out, r45_z_out, r45_w_out;
    logic        [9:0] slice_mask_out;

    logic              dot_valid_in, dot_valid_out;
    logic signed [7:0] a0, a1, a2, a3, a4, a5, a6, a7, a8;
    logic signed [7:0] b0, b1, b2, b3, b4, b5, b6, b7, b8;
    logic signed [15:0] dot_out;

    logic               tor_valid_in, tor_valid_out;
    logic signed [15:0] cap_r_in, r_in;
    logic signed [63:0] det_out, expected_out;

    quadrics_h2_r45_peres24_core u_core (
        .clk(clk), .rst_n(rst_n), .valid_in(ray_valid_in),
        .x_in(x_in), .y_in(y_in), .z_in(z_in), .w_in(w_in),
        .valid_out(ray_valid_out), .norm4_out(norm4_out),
        .z0_out(z0_out), .z1_out(z1_out), .z2_out(z2_out),
        .z3_out(z3_out), .z4_out(z4_out), .z5_out(z5_out),
        .z6_out(z6_out), .z7_out(z7_out), .z8_out(z8_out),
        .h2_x_out(h2_x_out), .h2_y_out(h2_y_out), .h2_z_out(h2_z_out), .h2_w_out(h2_w_out),
        .r45_x_out(r45_x_out), .r45_y_out(r45_y_out), .r45_z_out(r45_z_out), .r45_w_out(r45_w_out),
        .half_norm4_out(half_norm4_out), .half_red_norm4_out(half_red_norm4_out),
        .slice_mask_out(slice_mask_out)
    );

    g9_dot_core u_dot (
        .clk(clk), .rst_n(rst_n), .valid_in(dot_valid_in),
        .a0(a0), .a1(a1), .a2(a2), .a3(a3), .a4(a4), .a5(a5), .a6(a6), .a7(a7), .a8(a8),
        .b0(b0), .b1(b1), .b2(b2), .b3(b3), .b4(b4), .b5(b5), .b6(b6), .b7(b7), .b8(b8),
        .valid_out(dot_valid_out), .dot_out(dot_out)
    );

    torus_det_core u_tor (
        .clk(clk), .rst_n(rst_n), .valid_in(tor_valid_in),
        .cap_r_in(cap_r_in), .r_in(r_in),
        .valid_out(tor_valid_out), .det_out(det_out), .expected_out(expected_out)
    );

    initial clk = 1'b0;
    always #5 clk = ~clk;

    logic signed [7:0] px [0:23];
    logic signed [7:0] py [0:23];
    logic signed [7:0] pz [0:23];
    logic signed [7:0] pw [0:23];

    // Flat 1D arrays (24 * 9 = 216) for full Icarus Verilog 11.0 compatibility
    logic signed [7:0] zu_arr   [0:215];
    logic signed [7:0] zh2_arr  [0:215];
    logic signed [7:0] zr45_arr [0:215];
    logic        [9:0] smask_arr [0:23];

    logic signed [15:0] samples [0:9];
    logic [63:0] expected_slices [0:9];

    logic [63:0] xor_diff_total;
    logic [63:0] parity_digest;
    logic [63:0] h2_ok, r45_ok;
    logic [31:0] n_keep, n_3, n_6, total_k4;

    function automatic logic [63:0] mix64(input logic [63:0] h, input logic [63:0] x);
        logic [63:0] rot;
        begin
            rot = {h[56:0], h[63:57]};
            mix64 = rot ^ (x + 64'h9e3779b97f4a7c15);
        end
    endfunction

    function automatic logic [63:0] sext8(input logic signed [7:0] v);
        begin
            sext8 = {{56{v[7]}}, v};
        end
    endfunction

    function automatic logic [63:0] sext16(input logic signed [15:0] v);
        begin
            sext16 = {{48{v[15]}}, v};
        end
    endfunction

    task automatic step_ray(
        input logic signed [7:0] ix, iy, iz, iw
    );
        begin
            @(negedge clk);
            ray_valid_in = 1'b1;
            x_in = ix; y_in = iy; z_in = iz; w_in = iw;
            @(posedge clk);
            #1;
            ray_valid_in = 1'b0;
        end
    endtask

    task automatic eval_g9_pair(
        input  logic signed [7:0] u0, u1, u2, u3, u4, u5, u6, u7, u8,
        input  logic signed [7:0] v0, v1, v2, v3, v4, v5, v6, v7, v8,
        output logic signed [15:0] res
    );
        begin
            @(negedge clk);
            dot_valid_in = 1'b1;
            a0 = u0; a1 = u1; a2 = u2; a3 = u3; a4 = u4; a5 = u5; a6 = u6; a7 = u7; a8 = u8;
            b0 = v0; b1 = v1; b2 = v2; b3 = v3; b4 = v4; b5 = v5; b6 = v6; b7 = v7; b8 = v8;
            @(posedge clk);
            #1;
            res = dot_out;
            dot_valid_in = 1'b0;
        end
    endtask

    function automatic integer dot4_fn(input integer ii, input integer jj);
        begin
            dot4_fn = px[ii] * px[jj] + py[ii] * py[jj] + pz[ii] * pz[jj] + pw[ii] * pw[jj];
        end
    endfunction

    function automatic logic [31:0] count_k4_mask(input logic [23:0] active_mask);
        integer ii, jj, kk, ll;
        logic [31:0] acc;
        begin
            acc = 32'd0;
            for (ii = 0; ii < 24; ii = ii + 1) begin
                if (active_mask[ii]) begin
                    for (jj = ii + 1; jj < 24; jj = jj + 1) begin
                        if (active_mask[jj] && dot4_fn(ii, jj) == 0) begin
                            for (kk = jj + 1; kk < 24; kk = kk + 1) begin
                                if (active_mask[kk] &&
                                    dot4_fn(ii, kk) == 0 && dot4_fn(jj, kk) == 0) begin
                                    for (ll = kk + 1; ll < 24; ll = ll + 1) begin
                                        if (active_mask[ll] &&
                                            dot4_fn(ii, ll) == 0 &&
                                            dot4_fn(jj, ll) == 0 &&
                                            dot4_fn(kk, ll) == 0) begin
                                            acc = acc + 32'd1;
                                        end
                                    end
                                end
                            end
                        end
                    end
                end
            end
            count_k4_mask = acc;
        end
    endfunction

    integer i, j, s_idx, b_i, b_j;
    logic signed [7:0] t1x, t1y, t1z, t1w;
    logic signed [7:0] t2x, t2y, t2z, t2w;
    logic signed [7:0] t3x, t3y, t3z, t3w;
    logic signed [7:0] t4x, t4y, t4z, t4w;
    logic signed [7:0] z2_0, z2_1, z2_2, z2_3, z2_8;
    logic signed [15:0] d_orig, d_img, orig_norm;
    logic [23:0] active;
    logic [31:0] slen, sk4;
    logic [63:0] got_pack;

    initial begin
        // A (4)
        px[0]=1; py[0]=0; pz[0]=0; pw[0]=0;
        px[1]=0; py[1]=1; pz[1]=0; pw[1]=0;
        px[2]=0; py[2]=0; pz[2]=1; pw[2]=0;
        px[3]=0; py[3]=0; pz[3]=0; pw[3]=1;
        // B_e (4) and B_o (4)
        px[4]=1; py[4]=1;  pz[4]=1;  pw[4]=1;
        px[5]=1; py[5]=1;  pz[5]=-1; pw[5]=-1;
        px[6]=1; py[6]=-1; pz[6]=1;  pw[6]=-1;
        px[7]=1; py[7]=-1; pz[7]=-1; pw[7]=1;
        px[8]=1; py[8]=1;  pz[8]=1;  pw[8]=-1;
        px[9]=1; py[9]=1;  pz[9]=-1; pw[9]=1;
        px[10]=1; py[10]=-1; pz[10]=1;  pw[10]=1;
        px[11]=1; py[11]=-1; pz[11]=-1; pw[11]=-1;
        // C_1, C_2, C_3 (12)
        px[12]=1; py[12]=1;  pz[12]=0; pw[12]=0;
        px[13]=1; py[13]=-1; pz[13]=0; pw[13]=0;
        px[14]=0; py[14]=0;  pz[14]=1; pw[14]=1;
        px[15]=0; py[15]=0;  pz[15]=1; pw[15]=-1;
        px[16]=1; py[16]=0;  pz[16]=1; pw[16]=0;
        px[17]=1; py[17]=0;  pz[17]=-1; pw[17]=0;
        px[18]=0; py[18]=1;  pz[18]=0; pw[18]=1;
        px[19]=0; py[19]=1;  pz[19]=0; pw[19]=-1;
        px[20]=1; py[20]=0;  pz[20]=0; pw[20]=1;
        px[21]=1; py[21]=0;  pz[21]=0; pw[21]=-1;
        px[22]=0; py[22]=1;  pz[22]=1; pw[22]=0;
        px[23]=0; py[23]=1;  pz[23]=-1; pw[23]=0;

        samples[0] = -16'sd10000; samples[1] = -16'sd997; samples[2] = -16'sd7;
        samples[3] = -16'sd1;     samples[4] =  16'sd0;   samples[5] =  16'sd1;
        samples[6] =  16'sd2;     samples[7] =  16'sd7;   samples[8] =  16'sd997;
        samples[9] =  16'sd10000;

        expected_slices[0] = {32'd16, 32'd12};
        expected_slices[1] = {32'd4,  32'd1};
        expected_slices[2] = {32'd6,  32'd0};
        expected_slices[3] = {32'd8,  32'd2};
        expected_slices[4] = {32'd2,  32'd0};
        expected_slices[5] = {32'd9,  32'd2};
        expected_slices[6] = {32'd5,  32'd0};
        expected_slices[7] = {32'd8,  32'd2};
        expected_slices[8] = {32'd7,  32'd0};
        expected_slices[9] = {32'd0,  32'd0};

        xor_diff_total = 64'd0;
        parity_digest  = 64'h517cc1b727220a95;
        ray_valid_in = 1'b0; dot_valid_in = 1'b0; tor_valid_in = 1'b0;
        x_in = 8'sd0; y_in = 8'sd0; z_in = 8'sd0; w_in = 8'sd0;
        a0=0; a1=0; a2=0; a3=0; a4=0; a5=0; a6=0; a7=0; a8=0;
        b0=0; b1=0; b2=0; b3=0; b4=0; b5=0; b6=0; b7=0; b8=0;
        cap_r_in = 16'sd0; r_in = 16'sd0;

        // 0. Fail-closed cold reset check
        rst_n = 1'b0;
        @(posedge clk); #1;
        if (ray_valid_out !== 1'b0 || dot_valid_out !== 1'b0 || tor_valid_out !== 1'b0 ||
            slice_mask_out !== 10'd0 || det_out !== 64'sd0) begin
            xor_diff_total = xor_diff_total | 64'h1;
        end
        rst_n = 1'b1;

        // 1..3. Per-ray RTL evaluation + digest accumulation
        h2_ok  = 64'd1;
        r45_ok = 64'd1;
        n_keep = 32'd0; n_3 = 32'd0; n_6 = 32'd0;

        for (i = 0; i < 24; i = i + 1) begin
            b_i = i * 9;
            step_ray(px[i], py[i], pz[i], pw[i]);
            orig_norm      = norm4_out;
            zu_arr[b_i+0]  = z0_out; zu_arr[b_i+1] = z1_out; zu_arr[b_i+2] = z2_out;
            zu_arr[b_i+3]  = z3_out; zu_arr[b_i+4] = z4_out; zu_arr[b_i+5] = z5_out;
            zu_arr[b_i+6]  = z6_out; zu_arr[b_i+7] = z7_out; zu_arr[b_i+8] = z8_out;
            smask_arr[i]   = slice_mask_out;

            parity_digest = mix64(parity_digest, sext8(z0_out));
            parity_digest = mix64(parity_digest, sext8(z1_out));
            parity_digest = mix64(parity_digest, sext8(z2_out));
            parity_digest = mix64(parity_digest, sext8(z3_out));
            parity_digest = mix64(parity_digest, sext8(z4_out));
            parity_digest = mix64(parity_digest, sext8(z5_out));
            parity_digest = mix64(parity_digest, sext8(z6_out));
            parity_digest = mix64(parity_digest, sext8(z7_out));
            parity_digest = mix64(parity_digest, sext8(z8_out));
            parity_digest = mix64(parity_digest, sext8(h2_x_out));
            parity_digest = mix64(parity_digest, sext8(h2_y_out));
            parity_digest = mix64(parity_digest, sext8(h2_z_out));
            parity_digest = mix64(parity_digest, sext8(h2_w_out));
            parity_digest = mix64(parity_digest, sext8(r45_x_out));
            parity_digest = mix64(parity_digest, sext8(r45_y_out));
            parity_digest = mix64(parity_digest, sext8(r45_z_out));
            parity_digest = mix64(parity_digest, sext8(r45_w_out));
            parity_digest = mix64(parity_digest, sext16(half_norm4_out));
            parity_digest = mix64(parity_digest, sext16(half_red_norm4_out));
            parity_digest = mix64(parity_digest, {54'd0, slice_mask_out});

            if (half_red_norm4_out == 16'sd1 || half_red_norm4_out == 16'sd2) n_keep = n_keep + 32'd1;
            if (half_norm4_out == 16'sd3) n_3 = n_3 + 32'd1;
            if (half_norm4_out == 16'sd6) n_6 = n_6 + 32'd1;

            t1x = h2_x_out;  t1y = h2_y_out;  t1z = h2_z_out;  t1w = h2_w_out;
            t2x = r45_x_out; t2y = r45_y_out; t2z = r45_z_out; t2w = r45_w_out;

            // H2 step 1 & 2
            step_ray(t1x, t1y, t1z, t1w);
            zh2_arr[b_i+0] = z0_out; zh2_arr[b_i+1] = z1_out; zh2_arr[b_i+2] = z2_out;
            zh2_arr[b_i+3] = z3_out; zh2_arr[b_i+4] = z4_out; zh2_arr[b_i+5] = z5_out;
            zh2_arr[b_i+6] = z6_out; zh2_arr[b_i+7] = z7_out; zh2_arr[b_i+8] = z8_out;
            if ((orig_norm == 16'sd2 && norm4_out == 16'sd2) ||
                (orig_norm != 16'sd2 && norm4_out != 16'sd2) ||
                z0_out !== zu_arr[b_i+0] ||
                z1_out !== (zu_arr[b_i+3] + zu_arr[b_i+8]) ||
                z2_out !== (zu_arr[b_i+3] - zu_arr[b_i+8])) begin
                h2_ok = 64'd0;
            end

            t3x = h2_x_out; t3y = h2_y_out; t3z = h2_z_out; t3w = h2_w_out;
            step_ray(t3x, t3y, t3z, t3w);
            if (z0_out !== zu_arr[b_i+0] || z1_out !== zu_arr[b_i+1] || z2_out !== zu_arr[b_i+2] ||
                z3_out !== zu_arr[b_i+3] || z4_out !== zu_arr[b_i+4] || z5_out !== zu_arr[b_i+5] ||
                z6_out !== zu_arr[b_i+6] || z7_out !== zu_arr[b_i+7] || z8_out !== zu_arr[b_i+8]) begin
                h2_ok = 64'd0;
            end

            // R45 steps 1..4
            step_ray(t2x, t2y, t2z, t2w);
            zr45_arr[b_i+0] = z0_out; zr45_arr[b_i+1] = z1_out; zr45_arr[b_i+2] = z2_out;
            zr45_arr[b_i+3] = z3_out; zr45_arr[b_i+4] = z4_out; zr45_arr[b_i+5] = z5_out;
            zr45_arr[b_i+6] = z6_out; zr45_arr[b_i+7] = z7_out; zr45_arr[b_i+8] = z8_out;
            if ((orig_norm == 16'sd2 && norm4_out == 16'sd2) ||
                (orig_norm != 16'sd2 && norm4_out != 16'sd2) ||
                z0_out !== zu_arr[b_i+0] ||
                z1_out !== -(zu_arr[b_i+3] + zu_arr[b_i+8]) ||
                z2_out !== -(zu_arr[b_i+3] - zu_arr[b_i+8])) begin
                r45_ok = 64'd0;
            end

            t3x = r45_x_out; t3y = r45_y_out; t3z = r45_z_out; t3w = r45_w_out;
            step_ray(t3x, t3y, t3z, t3w);
            z2_0 = z0_out; z2_1 = z1_out; z2_2 = z2_out; z2_3 = z3_out; z2_8 = z8_out;
            if (z2_0 !== zu_arr[b_i+0] || z2_1 !== -zu_arr[b_i+1] || z2_2 !== -zu_arr[b_i+2] ||
                z2_3 !== -zu_arr[b_i+3] || z2_8 !== -zu_arr[b_i+8]) begin
                r45_ok = 64'd0;
            end

            t4x = r45_x_out; t4y = r45_y_out; t4z = r45_z_out; t4w = r45_w_out;
            step_ray(t4x, t4y, t4z, t4w);
            t4x = r45_x_out; t4y = r45_y_out; t4z = r45_z_out; t4w = r45_w_out;
            step_ray(t4x, t4y, t4z, t4w);
            if (z0_out !== zu_arr[b_i+0] || z1_out !== zu_arr[b_i+1] || z2_out !== zu_arr[b_i+2] ||
                z3_out !== zu_arr[b_i+3] || z4_out !== zu_arr[b_i+4] || z5_out !== zu_arr[b_i+5] ||
                z6_out !== zu_arr[b_i+6] || z7_out !== zu_arr[b_i+7] || z8_out !== zu_arr[b_i+8]) begin
                r45_ok = 64'd0;
            end
        end

        // G_9 preservation over all 24 x 24 pairs via g9_dot_core
        for (i = 0; i < 24; i = i + 1) begin
            b_i = i * 9;
            for (j = 0; j < 24; j = j + 1) begin
                b_j = j * 9;
                eval_g9_pair(
                    zu_arr[b_i+0], zu_arr[b_i+1], zu_arr[b_i+2], zu_arr[b_i+3], zu_arr[b_i+4],
                    zu_arr[b_i+5], zu_arr[b_i+6], zu_arr[b_i+7], zu_arr[b_i+8],
                    zu_arr[b_j+0], zu_arr[b_j+1], zu_arr[b_j+2], zu_arr[b_j+3], zu_arr[b_j+4],
                    zu_arr[b_j+5], zu_arr[b_j+6], zu_arr[b_j+7], zu_arr[b_j+8], d_orig);
                parity_digest = mix64(parity_digest, sext16(d_orig));

                eval_g9_pair(
                    zh2_arr[b_i+0], zh2_arr[b_i+1], zh2_arr[b_i+2], zh2_arr[b_i+3], zh2_arr[b_i+4],
                    zh2_arr[b_i+5], zh2_arr[b_i+6], zh2_arr[b_i+7], zh2_arr[b_i+8],
                    zh2_arr[b_j+0], zh2_arr[b_j+1], zh2_arr[b_j+2], zh2_arr[b_j+3], zh2_arr[b_j+4],
                    zh2_arr[b_j+5], zh2_arr[b_j+6], zh2_arr[b_j+7], zh2_arr[b_j+8], d_img);
                if (d_img !== d_orig) h2_ok = 64'd0;

                eval_g9_pair(
                    zr45_arr[b_i+0], zr45_arr[b_i+1], zr45_arr[b_i+2], zr45_arr[b_i+3], zr45_arr[b_i+4],
                    zr45_arr[b_i+5], zr45_arr[b_i+6], zr45_arr[b_i+7], zr45_arr[b_i+8],
                    zr45_arr[b_j+0], zr45_arr[b_j+1], zr45_arr[b_j+2], zr45_arr[b_j+3], zr45_arr[b_j+4],
                    zr45_arr[b_j+5], zr45_arr[b_j+6], zr45_arr[b_j+7], zr45_arr[b_j+8], d_img);
                if (d_img !== d_orig) r45_ok = 64'd0;
            end
        end

        xor_diff_total = xor_diff_total | (h2_ok ^ 64'd1) | (r45_ok ^ 64'd1);
        xor_diff_total = xor_diff_total
                       | ({32'd0, n_keep} ^ 64'd8)
                       | ({32'd0, n_3}    ^ 64'd8)
                       | ({32'd0, n_6}    ^ 64'd8);

        // 4. Total K_4 tetrads = 24
        total_k4 = count_k4_mask(24'hFFFFFF);
        xor_diff_total = xor_diff_total | ({32'd0, total_k4} ^ 64'd24);

        // 5. 10 quadric slices from RTL slice_mask_out
        for (s_idx = 0; s_idx < 10; s_idx = s_idx + 1) begin
            active = 24'd0;
            slen   = 32'd0;
            for (i = 0; i < 24; i = i + 1) begin
                if (smask_arr[i][s_idx]) begin
                    active[i] = 1'b1;
                    slen      = slen + 32'd1;
                end
            end
            sk4      = count_k4_mask(active);
            got_pack = {slen, sk4};
            parity_digest  = mix64(parity_digest, got_pack);
            xor_diff_total = xor_diff_total | (got_pack ^ expected_slices[s_idx]);
        end

        // 6. 10 x 10 torus_det_core grid
        for (i = 0; i < 10; i = i + 1) begin
            for (j = 0; j < 10; j = j + 1) begin
                @(negedge clk);
                tor_valid_in = 1'b1;
                cap_r_in     = samples[i];
                r_in         = samples[j];
                @(posedge clk);
                #1;
                parity_digest  = mix64(parity_digest, det_out);
                xor_diff_total = xor_diff_total | (det_out ^ expected_out);
                tor_valid_in = 1'b0;
            end
        end

        $display("RTL H2=%0d R45=%0d HALF=(%0d,%0d,%0d) K4=%0d XOR_DIFF_TOTAL=0x%016h PARITY_DIGEST=0x%016h",
                 h2_ok, r45_ok, n_keep, n_3, n_6, total_k4, xor_diff_total, parity_digest);

        if (xor_diff_total !== 64'd0) begin
            $display("FAIL: XOR_DIFF_TOTAL != 0");
            $fatal(1);
        end
        $display("PASS: RTL parity verified with XOR == 0");
        $finish;
    end
endmodule
