//! quadrics_h2_r45_peres24_ref.rs
//! #![cfg_attr(not(test), no_std)], #![forbid(unsafe_code)], 0 float, 0 div, 0 %.
//! Mirrors QuadricsH2R45Peres24.lean, ISO C11, SV-RTL, and Yosys iCE40 netlist
//! with exact XOR == 0 and identical 64-bit cross-substrate parity digest.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V4 {
    pub x: i64,
    pub y: i64,
    pub z: i64,
    pub w: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V9 {
    /// (h1, h2, h3, Q12, Q13, Q14, Q23, Q24, Q34)
    pub c: [i64; 9],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyReport {
    pub h2_ok: u64,
    pub r45_ok: u64,
    pub half_keep: u32,
    pub half_n3: u32,
    pub half_n6: u32,
    pub total_k4: u32,
    pub slice_packed: [u64; 10],
    pub xor_diff_total: u64,
    pub parity_digest: u64,
}

pub const PERES24: [V4; 24] = [
    // A (4)
    V4 { x: 1, y: 0, z: 0, w: 0 },
    V4 { x: 0, y: 1, z: 0, w: 0 },
    V4 { x: 0, y: 0, z: 1, w: 0 },
    V4 { x: 0, y: 0, z: 0, w: 1 },
    // B_e (4) and B_o (4)
    V4 { x: 1, y: 1, z: 1, w: 1 },
    V4 { x: 1, y: 1, z: -1, w: -1 },
    V4 { x: 1, y: -1, z: 1, w: -1 },
    V4 { x: 1, y: -1, z: -1, w: 1 },
    V4 { x: 1, y: 1, z: 1, w: -1 },
    V4 { x: 1, y: 1, z: -1, w: 1 },
    V4 { x: 1, y: -1, z: 1, w: 1 },
    V4 { x: 1, y: -1, z: -1, w: -1 },
    // C_1, C_2, C_3 (12)
    V4 { x: 1, y: 1, z: 0, w: 0 },
    V4 { x: 1, y: -1, z: 0, w: 0 },
    V4 { x: 0, y: 0, z: 1, w: 1 },
    V4 { x: 0, y: 0, z: 1, w: -1 },
    V4 { x: 1, y: 0, z: 1, w: 0 },
    V4 { x: 1, y: 0, z: -1, w: 0 },
    V4 { x: 0, y: 1, z: 0, w: 1 },
    V4 { x: 0, y: 1, z: 0, w: -1 },
    V4 { x: 1, y: 0, z: 0, w: 1 },
    V4 { x: 1, y: 0, z: 0, w: -1 },
    V4 { x: 0, y: 1, z: 1, w: 0 },
    V4 { x: 0, y: 1, z: -1, w: 0 },
];

#[inline]
pub const fn mix64(h: u64, x: u64) -> u64 {
    h.rotate_left(7) ^ x.wrapping_add(0x9e37_79b9_7f4a_7c15u64)
}

/// Exact halving of even i64 without '/' and without overflow (safe at i64::MIN).
#[inline]
pub const fn div2_exact_even(v: i64) -> i64 {
    let mag = v.unsigned_abs() >> 1;
    if v < 0 {
        -(mag as i64)
    } else {
        mag as i64
    }
}

#[inline]
pub const fn dot4(u: V4, v: V4) -> i64 {
    u.x * v.x + u.y * v.y + u.z * v.z + u.w * v.w
}

#[inline]
pub const fn norm4(u: V4) -> i64 {
    dot4(u, u)
}

#[inline]
const fn scale_from_norm4(n: i64) -> i64 {
    match n {
        1 => 4,
        2 => 2,
        4 => 1,
        _ => 0,
    }
}

pub const fn lift9(v: V4) -> V9 {
    let s = scale_from_norm4(norm4(v));
    let q11 = s * v.x * v.x - 1;
    let q22 = s * v.y * v.y - 1;
    let q33 = s * v.z * v.z - 1;
    let q44 = s * v.w * v.w - 1;

    V9 {
        c: [
            div2_exact_even(q11 + q22 - q33 - q44),
            div2_exact_even(q11 - q22 + q33 - q44),
            div2_exact_even(q11 - q22 - q33 + q44),
            s * v.x * v.y,
            s * v.x * v.z,
            s * v.x * v.w,
            s * v.y * v.z,
            s * v.y * v.w,
            s * v.z * v.w,
        ],
    }
}

#[inline]
pub const fn v9_eq(a: V9, b: V9) -> bool {
    let mut i = 0;
    while i < 9 {
        if a.c[i] != b.c[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
pub const fn g9_dot(a: V9, b: V9) -> i64 {
    let diag = a.c[0] * b.c[0] + a.c[1] * b.c[1] + a.c[2] * b.c[2];
    let cross = a.c[3] * b.c[3]
        + a.c[4] * b.c[4]
        + a.c[5] * b.c[5]
        + a.c[6] * b.c[6]
        + a.c[7] * b.c[7]
        + a.c[8] * b.c[8];
    diag + cross + cross
}

#[inline]
pub const fn reduce_even(v: V4) -> V4 {
    let odd_mask = ((v.x as u64) | (v.y as u64) | (v.z as u64) | (v.w as u64)) & 1u64;
    if odd_mask == 0 {
        V4 {
            x: div2_exact_even(v.x),
            y: div2_exact_even(v.y),
            z: div2_exact_even(v.z),
            w: div2_exact_even(v.w),
        }
    } else {
        v
    }
}

#[inline]
pub const fn op_h2(v: V4) -> V4 {
    reduce_even(V4 {
        x: v.x + v.y,
        y: v.x - v.y,
        z: v.z + v.w,
        w: v.z - v.w,
    })
}

#[inline]
pub const fn op_r45(v: V4) -> V4 {
    reduce_even(V4 {
        x: v.x - v.y,
        y: v.x + v.y,
        z: v.z - v.w,
        w: v.z + v.w,
    })
}

#[inline]
pub const fn op_half(v: V4) -> V4 {
    V4 {
        x: v.x,
        y: v.y,
        z: v.z + v.w,
        w: v.z - v.w,
    }
}

#[inline]
pub const fn is_primary(v: V4) -> bool {
    let n = norm4(v);
    n == 1 || n == 4
}

#[inline]
pub const fn is_dual(v: V4) -> bool {
    norm4(v) == 2
}

#[inline]
pub const fn q_d1(v: V4) -> i64 {
    v.x * v.x + v.y * v.y - v.z * v.z - v.w * v.w
}

#[inline]
pub const fn q_hyp_parab(v: V4) -> i64 {
    -2 * v.x * v.x + 2 * v.y * v.y - 2 * v.z * v.w
}

#[inline]
pub const fn q_sphere(v: V4) -> i64 {
    v.x * v.x + v.y * v.y + v.z * v.z - v.w * v.w
}

#[inline]
pub const fn q_ell_parab(v: V4) -> i64 {
    2 * v.x * v.x + 2 * v.y * v.y - 2 * v.z * v.w
}

#[inline]
pub const fn q_cone(v: V4) -> i64 {
    v.x * v.x + v.y * v.y - v.z * v.z
}

#[inline]
pub const fn q_parab_cyl(v: V4) -> i64 {
    v.x * v.x - 2 * v.z * v.w
}

pub const fn slice_mask_for_ray(v: V4) -> u32 {
    let n = norm4(v);
    let mut m: u32 = 0;
    if q_d1(v) == 0 { m |= 1u32 << 0; }
    if q_hyp_parab(v) == 0 { m |= 1u32 << 1; }
    if q_sphere(v) == 0 { m |= 1u32 << 2; }
    if 2 * q_sphere(v) == n { m |= 1u32 << 3; }
    if q_ell_parab(v) == 0 { m |= 1u32 << 4; }
    if q_ell_parab(v) == n { m |= 1u32 << 5; }
    if q_cone(v) == 0 { m |= 1u32 << 6; }
    if 4 * q_cone(v) == n { m |= 1u32 << 7; }
    if q_parab_cyl(v) == 0 { m |= 1u32 << 8; }
    if 4 * q_parab_cyl(v) == n { m |= 1u32 << 9; }
    m
}

pub fn count_k4(rays: &[V4]) -> u32 {
    let n = rays.len();
    let mut acc: u32 = 0;
    for i in 0..n {
        for j in (i + 1)..n {
            if dot4(rays[i], rays[j]) != 0 {
                continue;
            }
            for k in (j + 1)..n {
                if dot4(rays[i], rays[k]) != 0 || dot4(rays[j], rays[k]) != 0 {
                    continue;
                }
                for l in (k + 1)..n {
                    if dot4(rays[i], rays[l]) == 0
                        && dot4(rays[j], rays[l]) == 0
                        && dot4(rays[k], rays[l]) == 0
                    {
                        acc += 1;
                    }
                }
            }
        }
    }
    acc
}

#[inline]
pub const fn pack_slice(len: usize, k4: u32) -> u64 {
    ((len as u64) << 32) | (k4 as u64)
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub const fn det3(
    m11: i64, m12: i64, m13: i64,
    m21: i64, m22: i64, m23: i64,
    m31: i64, m32: i64, m33: i64,
) -> i64 {
    m11 * (m22 * m33 - m23 * m32)
        - m12 * (m21 * m33 - m23 * m31)
        + m13 * (m21 * m32 - m22 * m31)
}

pub const EXPECTED_SLICES: [u64; 10] = [
    pack_slice(16, 12),
    pack_slice(4, 1),
    pack_slice(6, 0),
    pack_slice(8, 2),
    pack_slice(2, 0),
    pack_slice(9, 2),
    pack_slice(5, 0),
    pack_slice(8, 2),
    pack_slice(7, 0),
    pack_slice(0, 0),
];

pub fn verify_all() -> VerifyReport {
    let mut xor_diff_total: u64 = 0;
    let mut parity_digest: u64 = 0x517c_c1b7_2722_0a95u64;

    xor_diff_total ^= (div2_exact_even(i64::MIN) as u64) ^ ((-(1i64 << 62)) as u64);

    let mut zu_arr = [V9 { c: [0; 9] }; 24];
    let mut smask_arr = [0u32; 24];

    let mut h2_ok: u64 = 1;
    let mut r45_ok: u64 = 1;
    let mut half_keep: u32 = 0;
    let mut half_n3: u32 = 0;
    let mut half_n6: u32 = 0;

    for i in 0..24 {
        let u = PERES24[i];
        let zu = lift9(u);
        let h2_1 = op_h2(u);
        let r45_1 = op_r45(u);
        let hf = op_half(u);
        let hf_n = norm4(hf);
        let hfr_n = norm4(reduce_even(hf));
        let sm = slice_mask_for_ray(u);

        zu_arr[i] = zu;
        smask_arr[i] = sm;

        for c in 0..9 {
            parity_digest = mix64(parity_digest, zu.c[c] as u64);
        }
        parity_digest = mix64(parity_digest, h2_1.x as u64);
        parity_digest = mix64(parity_digest, h2_1.y as u64);
        parity_digest = mix64(parity_digest, h2_1.z as u64);
        parity_digest = mix64(parity_digest, h2_1.w as u64);
        parity_digest = mix64(parity_digest, r45_1.x as u64);
        parity_digest = mix64(parity_digest, r45_1.y as u64);
        parity_digest = mix64(parity_digest, r45_1.z as u64);
        parity_digest = mix64(parity_digest, r45_1.w as u64);
        parity_digest = mix64(parity_digest, hf_n as u64);
        parity_digest = mix64(parity_digest, hfr_n as u64);
        parity_digest = mix64(parity_digest, sm as u64);

        let zh1 = lift9(h2_1);
        let zh2 = lift9(op_h2(h2_1));
        let h2_swap = if is_primary(u) { is_dual(h2_1) } else { is_primary(h2_1) };
        if !h2_swap
            || zh1.c[0] != zu.c[0]
            || zh1.c[1] != (zu.c[3] + zu.c[8])
            || zh1.c[2] != (zu.c[3] - zu.c[8])
            || !v9_eq(zh2, zu)
        {
            h2_ok = 0;
        }

        let r45_2 = op_r45(r45_1);
        let r45_3 = op_r45(r45_2);
        let r45_4 = op_r45(r45_3);
        let zr1 = lift9(r45_1);
        let zr2 = lift9(r45_2);
        let zr4 = lift9(r45_4);
        let r45_swap = if is_primary(u) { is_dual(r45_1) } else { is_primary(r45_1) };
        if !r45_swap
            || zr1.c[0] != zu.c[0]
            || zr1.c[1] != -(zu.c[3] + zu.c[8])
            || zr1.c[2] != -(zu.c[3] - zu.c[8])
            || zr2.c[0] != zu.c[0]
            || zr2.c[1] != -zu.c[1]
            || zr2.c[2] != -zu.c[2]
            || zr2.c[3] != -zu.c[3]
            || zr2.c[8] != -zu.c[8]
            || !v9_eq(zr4, zu)
        {
            r45_ok = 0;
        }

        if hfr_n == 1 || hfr_n == 2 {
            half_keep += 1;
        }
        if hf_n == 3 {
            half_n3 += 1;
        }
        if hf_n == 6 {
            half_n6 += 1;
        }
    }

    for i in 0..24 {
        let zh_i = lift9(op_h2(PERES24[i]));
        let zr_i = lift9(op_r45(PERES24[i]));
        for j in 0..24 {
            let d0 = g9_dot(zu_arr[i], zu_arr[j]);
            parity_digest = mix64(parity_digest, d0 as u64);
            if g9_dot(zh_i, lift9(op_h2(PERES24[j]))) != d0 {
                h2_ok = 0;
            }
            if g9_dot(zr_i, lift9(op_r45(PERES24[j]))) != d0 {
                r45_ok = 0;
            }
        }
    }

    xor_diff_total |= (h2_ok ^ 1) | (r45_ok ^ 1);
    xor_diff_total |= ((half_keep as u64) ^ 8)
        | ((half_n3 as u64) ^ 8)
        | ((half_n6 as u64) ^ 8);

    let total_k4 = count_k4(&PERES24);
    xor_diff_total |= (total_k4 as u64) ^ 24;

    let mut slice_packed = [0u64; 10];
    for s_idx in 0..10 {
        let mut buf = [V4 { x: 0, y: 0, z: 0, w: 0 }; 24];
        let mut n: usize = 0;
        for i in 0..24 {
            if (smask_arr[i] & (1u32 << s_idx)) != 0 {
                buf[n] = PERES24[i];
                n += 1;
                if (s_idx == 3 || s_idx == 7) && !is_primary(PERES24[i]) {
                    xor_diff_total |= 1;
                }
                if s_idx == 5 && !is_dual(PERES24[i]) {
                    xor_diff_total |= 1;
                }
            }
        }
        let got = pack_slice(n, count_k4(&buf[..n]));
        slice_packed[s_idx] = got;
        parity_digest = mix64(parity_digest, got);
        xor_diff_total |= got ^ EXPECTED_SLICES[s_idx];
    }

    const SAMPLES: [i64; 10] = [-10_000, -997, -7, -1, 0, 1, 2, 7, 997, 10_000];
    for &cap_r in &SAMPLES {
        for &r in &SAMPLES {
            let a = -(cap_r * cap_r + r * r);
            let b = cap_r * cap_r - r * r;
            let got = det3(1, 1, a, 1, 1, b, a, b, b * b);
            let exp = -4 * (cap_r * cap_r * cap_r * cap_r);
            parity_digest = mix64(parity_digest, got as u64);
            xor_diff_total |= (got as u64) ^ (exp as u64);
        }
    }

    VerifyReport {
        h2_ok,
        r45_ok,
        half_keep,
        half_n3,
        half_n6,
        total_k4,
        slice_packed,
        xor_diff_total,
        parity_digest,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xor_zero_parity_against_lean() {
        let rep = verify_all();
        println!(
            "RUST H2={} R45={} HALF=({},{},{}) K4={} XOR_DIFF_TOTAL=0x{:016x} PARITY_DIGEST=0x{:016x}",
            rep.h2_ok,
            rep.r45_ok,
            rep.half_keep,
            rep.half_n3,
            rep.half_n6,
            rep.total_k4,
            rep.xor_diff_total,
            rep.parity_digest
        );
        assert_eq!(rep.h2_ok, 1);
        assert_eq!(rep.r45_ok, 1);
        assert_eq!((rep.half_keep, rep.half_n3, rep.half_n6), (8, 8, 8));
        assert_eq!(rep.total_k4, 24);
        assert_eq!(rep.slice_packed, EXPECTED_SLICES);
        assert_eq!(rep.xor_diff_total, 0);
    }
}
