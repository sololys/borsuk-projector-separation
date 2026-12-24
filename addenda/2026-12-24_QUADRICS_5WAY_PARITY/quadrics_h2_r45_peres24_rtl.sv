// quadrics_h2_r45_peres24_rtl.sv
// IEEE 1800-2012 SystemVerilog (0 float, 0 /, 0 %, shift-mux s in {0,1,2,4})
// Synthesizable on Lattice iCE40UP5K with 0 DSP (0 SB_MAC16) for both core
// modules (`quadrics_h2_r45_peres24_core` and `g9_dot_core`).

`timescale 1ns/1ps

module quadrics_h2_r45_peres24_core (
    input  logic              clk,
    input  logic              rst_n,
    input  logic              valid_in,
    input  logic signed [7:0] x_in,
    input  logic signed [7:0] y_in,
    input  logic signed [7:0] z_in,
    input  logic signed [7:0] w_in,

    output logic              valid_out,
    output logic signed [15:0] norm4_out,

    // 9D Walsh lift: (h1, h2, h3, Q12, Q13, Q14, Q23, Q24, Q34)
    output logic signed [7:0] z0_out,
    output logic signed [7:0] z1_out,
    output logic signed [7:0] z2_out,
    output logic signed [7:0] z3_out,
    output logic signed [7:0] z4_out,
    output logic signed [7:0] z5_out,
    output logic signed [7:0] z6_out,
    output logic signed [7:0] z7_out,
    output logic signed [7:0] z8_out,

    // Operator outputs (opH2, opR45, opHalf)
    output logic signed [7:0] h2_x_out,
    output logic signed [7:0] h2_y_out,
    output logic signed [7:0] h2_z_out,
    output logic signed [7:0] h2_w_out,

    output logic signed [7:0] r45_x_out,
    output logic signed [7:0] r45_y_out,
    output logic signed [7:0] r45_z_out,
    output logic signed [7:0] r45_w_out,

    output logic signed [15:0] half_norm4_out,
    output logic signed [15:0] half_red_norm4_out,

    // 10 quadric slices (bits 0..9 in exact Lean/C11/Rust order)
    output logic        [9:0] slice_mask_out
);
    // Exact 8x8 -> 16-bit signed products
    logic signed [15:0] xx, yy, zz, ww, xy, xz, xw, yz, yw, zw;
    logic signed [15:0] norm4_c;
    logic signed [15:0] s_xx, s_yy, s_zz, s_ww;
    logic signed [15:0] q11, q22, q33, q44;
    logic signed [15:0] h1_c, h2_c, h3_c;
    logic signed [15:0] q12_c, q13_c, q14_c, q23_c, q24_c, q34_c;

    logic signed [7:0] h2_rx, h2_ry, h2_rz, h2_rw;
    logic signed [7:0] r45_rx, r45_ry, r45_rz, r45_rw;
    logic signed [7:0] hf_z, hf_w;
    logic              h2_even, r45_even, hf_even;
    logic signed [7:0] h2_x_c, h2_y_c, h2_z_c, h2_w_c;
    logic signed [7:0] r45_x_c, r45_y_c, r45_z_c, r45_w_c;
    logic signed [15:0] half_norm4_c, half_red_norm4_c;

    logic signed [15:0] q_d1_c, q_hp_c, q_sp_c, q_ep_c, q_co_c, q_pc_c;
    logic        [9:0]  slice_mask_c;
    logic               unused_hi_bits;

    // Division-free and multiplier-free shift-mux for s = 4 / norm4 in {1, 2, 4}
    function automatic logic signed [15:0] scale_by_s(
        input logic signed [15:0] n4,
        input logic signed [15:0] val
    );
        begin
            case (n4)
                16'sd1:  scale_by_s = val <<< 2;
                16'sd2:  scale_by_s = val <<< 1;
                16'sd4:  scale_by_s = val;
                default: scale_by_s = 16'sd0;
            endcase
        end
    endfunction

    always_comb begin
        xx = x_in * x_in;
        yy = y_in * y_in;
        zz = z_in * z_in;
        ww = w_in * w_in;
        xy = x_in * y_in;
        xz = x_in * z_in;
        xw = x_in * w_in;
        yz = y_in * z_in;
        yw = y_in * w_in;
        zw = z_in * w_in;

        norm4_c = xx + yy + zz + ww;

        s_xx = scale_by_s(norm4_c, xx);
        s_yy = scale_by_s(norm4_c, yy);
        s_zz = scale_by_s(norm4_c, zz);
        s_ww = scale_by_s(norm4_c, ww);

        q11 = s_xx - 16'sd1;
        q22 = s_yy - 16'sd1;
        q33 = s_zz - 16'sd1;
        q44 = s_ww - 16'sd1;

        h1_c  = (q11 + q22 - q33 - q44) >>> 1;
        h2_c  = (q11 - q22 + q33 - q44) >>> 1;
        h3_c  = (q11 - q22 - q33 + q44) >>> 1;
        q12_c = scale_by_s(norm4_c, xy);
        q13_c = scale_by_s(norm4_c, xz);
        q14_c = scale_by_s(norm4_c, xw);
        q23_c = scale_by_s(norm4_c, yz);
        q24_c = scale_by_s(norm4_c, yw);
        q34_c = scale_by_s(norm4_c, zw);

        // opH2 + reduceEven
        h2_rx   = x_in + y_in;
        h2_ry   = x_in - y_in;
        h2_rz   = z_in + w_in;
        h2_rw   = z_in - w_in;

        // opR45 + reduceEven
        r45_rx   = x_in - y_in;
        r45_ry   = x_in + y_in;
        r45_rz   = z_in - w_in;
        r45_rw   = z_in + w_in;

        // opHalf: ||(x, y, z+w, z-w)||^2 = x^2 + y^2 + 2(z^2 + w^2) (0 extra multipliers!)
        hf_z    = z_in + w_in;
        hf_w    = z_in - w_in;

        half_norm4_c = xx + yy + ((zz + ww) <<< 1);

        // Six classical quadrics and 10 cross-multiplied slices (0 div)
        q_d1_c = xx + yy - zz - ww;
        q_hp_c = -(xx <<< 1) + (yy <<< 1) - (zw <<< 1);
        q_sp_c = xx + yy + zz - ww;
        q_ep_c = (xx <<< 1) + (yy <<< 1) - (zw <<< 1);
        q_co_c = xx + yy - zz;
        q_pc_c = xx - (zw <<< 1);

        slice_mask_c[0] = (q_d1_c == 16'sd0);
        slice_mask_c[1] = (q_hp_c == 16'sd0);
        slice_mask_c[2] = (q_sp_c == 16'sd0);
        slice_mask_c[3] = ((q_sp_c <<< 1) == norm4_c);
        slice_mask_c[4] = (q_ep_c == 16'sd0);
        slice_mask_c[5] = (q_ep_c == norm4_c);
        slice_mask_c[6] = (q_co_c == 16'sd0);
        slice_mask_c[7] = ((q_co_c <<< 2) == norm4_c);
        slice_mask_c[8] = (q_pc_c == 16'sd0);
        slice_mask_c[9] = ((q_pc_c <<< 2) == norm4_c);
    end

    // Continuous bit-selects avoid Icarus Verilog 11.0 always_comb constant-select notices
    assign h2_even  = ~(h2_rx[0] | h2_ry[0] | h2_rz[0] | h2_rw[0]);
    assign h2_x_c   = h2_even ? (h2_rx >>> 1) : h2_rx;
    assign h2_y_c   = h2_even ? (h2_ry >>> 1) : h2_ry;
    assign h2_z_c   = h2_even ? (h2_rz >>> 1) : h2_rz;
    assign h2_w_c   = h2_even ? (h2_rw >>> 1) : h2_rw;

    assign r45_even = ~(r45_rx[0] | r45_ry[0] | r45_rz[0] | r45_rw[0]);
    assign r45_x_c  = r45_even ? (r45_rx >>> 1) : r45_rx;
    assign r45_y_c  = r45_even ? (r45_ry >>> 1) : r45_ry;
    assign r45_z_c  = r45_even ? (r45_rz >>> 1) : r45_rz;
    assign r45_w_c  = r45_even ? (r45_rw >>> 1) : r45_rw;

    assign hf_even          = ~(x_in[0] | y_in[0] | hf_z[0] | hf_w[0]);
    assign half_red_norm4_c = hf_even ? (half_norm4_c >>> 2) : half_norm4_c;

    // Explicit tie-off of upper sign-extension bits for zero-warning Verilator lint
    assign unused_hi_bits = &{1'b0,
        h1_c[15:8], h2_c[15:8], h3_c[15:8],
        q12_c[15:8], q13_c[15:8], q14_c[15:8],
        q23_c[15:8], q24_c[15:8], q34_c[15:8],
        hf_z[7:1], hf_w[7:1]};

    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            valid_out          <= 1'b0;
            norm4_out          <= 16'sd0;
            z0_out             <= 8'sd0;
            z1_out             <= 8'sd0;
            z2_out             <= 8'sd0;
            z3_out             <= 8'sd0;
            z4_out             <= 8'sd0;
            z5_out             <= 8'sd0;
            z6_out             <= 8'sd0;
            z7_out             <= 8'sd0;
            z8_out             <= 8'sd0;
            h2_x_out           <= 8'sd0;
            h2_y_out           <= 8'sd0;
            h2_z_out           <= 8'sd0;
            h2_w_out           <= 8'sd0;
            r45_x_out          <= 8'sd0;
            r45_y_out          <= 8'sd0;
            r45_z_out          <= 8'sd0;
            r45_w_out          <= 8'sd0;
            half_norm4_out     <= 16'sd0;
            half_red_norm4_out <= 16'sd0;
            slice_mask_out     <= 10'd0;
        end else begin
            valid_out          <= valid_in;
            norm4_out          <= norm4_c;
            z0_out             <= h1_c[7:0];
            z1_out             <= h2_c[7:0];
            z2_out             <= h3_c[7:0];
            z3_out             <= q12_c[7:0];
            z4_out             <= q13_c[7:0];
            z5_out             <= q14_c[7:0];
            z6_out             <= q23_c[7:0];
            z7_out             <= q24_c[7:0];
            z8_out             <= q34_c[7:0];
            h2_x_out           <= h2_x_c;
            h2_y_out           <= h2_y_c;
            h2_z_out           <= h2_z_c;
            h2_w_out           <= h2_w_c;
            r45_x_out          <= r45_x_c;
            r45_y_out          <= r45_y_c;
            r45_z_out          <= r45_z_c;
            r45_w_out          <= r45_w_c;
            half_norm4_out     <= half_norm4_c;
            half_red_norm4_out <= half_red_norm4_c;
            slice_mask_out     <= slice_mask_c;
        end
    end
endmodule

module g9_dot_core (
    input  logic              clk,
    input  logic              rst_n,
    input  logic              valid_in,
    input  logic signed [7:0] a0, a1, a2, a3, a4, a5, a6, a7, a8,
    input  logic signed [7:0] b0, b1, b2, b3, b4, b5, b6, b7, b8,
    output logic              valid_out,
    output logic signed [15:0] dot_out
);
    logic signed [15:0] p0, p1, p2, p3, p4, p5, p6, p7, p8;
    logic signed [15:0] diag_c, cross_c, dot_c;

    always_comb begin
        p0      = a0 * b0;
        p1      = a1 * b1;
        p2      = a2 * b2;
        p3      = a3 * b3;
        p4      = a4 * b4;
        p5      = a5 * b5;
        p6      = a6 * b6;
        p7      = a7 * b7;
        p8      = a8 * b8;
        diag_c  = p0 + p1 + p2;
        cross_c = p3 + p4 + p5 + p6 + p7 + p8;
        dot_c   = diag_c + (cross_c <<< 1);
    end

    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            valid_out <= 1'b0;
            dot_out   <= 16'sd0;
        end else begin
            valid_out <= valid_in;
            dot_out   <= dot_c;
        end
    end
endmodule

`ifndef QUADRICS_ICE40_CORE_ONLY
module torus_det_core (
    input  logic               clk,
    input  logic               rst_n,
    input  logic               valid_in,
    input  logic signed [15:0] cap_r_in,
    input  logic signed [15:0] r_in,
    output logic               valid_out,
    output logic signed [63:0] det_out,
    output logic signed [63:0] expected_out
);
    logic signed [63:0] R64, r64, R2, r2, a, b, b2;
    logic signed [63:0] det_c, exp_c;

    assign R64   = {{48{cap_r_in[15]}}, cap_r_in};
    assign r64   = {{48{r_in[15]}}, r_in};

    always_comb begin
        R2    = R64 * R64;
        r2    = r64 * r64;
        a     = -(R2 + r2);
        b     = R2 - r2;
        b2    = b * b;

        // Exact det3(1, 1, a, 1, 1, b, a, b, b^2)
        det_c = (b2 - (b * b)) - (b2 - (b * a)) + (a * (b - a));
        exp_c = -((R2 * R2) <<< 2);
    end

    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            valid_out    <= 1'b0;
            det_out      <= 64'sd0;
            expected_out <= 64'sd0;
        end else begin
            valid_out    <= valid_in;
            det_out      <= det_c;
            expected_out <= exp_c;
        end
    end
endmodule
`endif
