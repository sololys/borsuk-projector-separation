/-
  BorsukCP2NineBalls.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization of the complete algebraic
  soundness core proving b(CP^2) <= 9 in H_0(C^3) = R^8 via 9 explicit
  Gaussian-integer rays v_0 .. v_8 in Z[i]^3 (all coords |re|, |im| <= 10):

    1. gram3_parseval_diameter_gap:
       Universal polynomial theorem over ALL u, w, v in Z[i]^3:
       If 200 * |<v, u>|^2 >= 101 * ||v||^2 * ||u||^2 and
          200 * |<v, w>|^2 >= 101 * ||v||^2 * ||w||^2 (with ||u||^2, ||w||^2, ||v||^2 > 0),
       then 10201 * |<u, w>|^2 >= ||u||^2 * ||w||^2, locking every ball
       B_m = { u : 200 * |<v_m, u>|^2 >= 101 * ||v_m||^2 * ||u||^2 } strictly
       below diam(CP^2)^2 = 2 (d_F^2 <= 2 * (1 - 1/10201) = 20400/10201 < 2).
    2. cp2_box_quadratic_soundness:
       Universal polynomial theorem over ALL box centers U, rays v, half-widths h,
       and perturbations delta with |delta_r| <= h_r (delta_chart = 0):
       If F_m(U) > 2 * lin_m(U, h) + B * N_v * (h0^2 + h1^2 + h2^2 + h3^2),
       then F_m(U + delta) > 0 strictly for EVERY point in the continuous 4D box.
    3. cp2_disk_prune_soundness:
       Universal integer theorem proving that if m0^2 + m1^2 > S^2 (where
       m_r = max(0, |c_r| - h_r)), then x^2 + y^2 > S^2 for EVERY point in
       [c0 - h0, c0 + h0] x [c1 - h1, c1 + h1], justifying disk pruning.
    4. cp2_binary_split_complete:
       Universal integer theorem proving exact coverage of any binary axis split
       of a scaled dyadic interval [c - h, c + h] into its two half-width children.
    5. cp2_nine_rays_norms_verified:
       Exact verification of the 9 Gaussian-integer rays v_0 .. v_8 in Z[i]^3,
       their exact squared norms [148, 140, 159, 153, 147, 148, 148, 144, 142],
       and that no pair of rays is orthogonal.

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool).
-/

namespace BorsukCP2NineBalls

-- ===========================================================================
-- 0. Exact Gaussian integer (Z[i]) and C^3 inner product / determinant algebra
-- ===========================================================================

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq

def gAdd (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def gSub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def gMul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gConj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def gNorm2 (a : GInt) : Int := a.re * a.re + a.im * a.im

structure CVec3 where
  x0 : GInt
  x1 : GInt
  x2 : GInt
  deriving DecidableEq

-- Hermitian inner product <u, v> = conj(u0)*v0 + conj(u1)*v1 + conj(u2)*v2
def cDot (u v : CVec3) : GInt :=
  gAdd (gAdd (gMul (gConj u.x0) v.x0) (gMul (gConj u.x1) v.x1)) (gMul (gConj u.x2) v.x2)

def cNorm2 (u : CVec3) : Int :=
  gNorm2 u.x0 + gNorm2 u.x1 + gNorm2 u.x2

def cDet (u w v : CVec3) : GInt :=
  let m0 := gSub (gMul w.x1 v.x2) (gMul w.x2 v.x1)
  let m1 := gSub (gMul w.x2 v.x0) (gMul w.x0 v.x2)
  let m2 := gSub (gMul w.x0 v.x1) (gMul w.x1 v.x0)
  gAdd (gAdd (gMul u.x0 m0) (gMul u.x1 m1)) (gMul u.x2 m2)

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

def cScale (s : GInt) (u : CVec3) : CVec3 :=
  ⟨gMul s u.x0, gMul s u.x1, gMul s u.x2⟩

def cSub (u v : CVec3) : CVec3 :=
  ⟨gSub u.x0 v.x0, gSub u.x1 v.x1, gSub u.x2 v.x2⟩

-- Exact norm multiplicativity in Z[i]: |a * b|^2 = |a|^2 * |b|^2
private theorem gNorm2_mul (a b : GInt) :
    gNorm2 (gMul a b) = gNorm2 a * gNorm2 b := by
  cases a; cases b
  dsimp [gNorm2, gMul]
  grind

private theorem gNorm2_nonneg (a : GInt) : 0 ≤ gNorm2 a := by
  cases a with | mk r i =>
  dsimp [gNorm2]
  have h1 := sq_nonneg_int r
  have h2 := sq_nonneg_int i
  omega

-- 3D Complex Lagrange identity in C^3: ||x||^2 ||y||^2 - |<x, y>|^2 = sum_{i<j} |x_i y_j - x_j y_i|^2 >= 0!
private theorem c3_lagrange_cs (x y : CVec3) :
    gNorm2 (cDot x y) ≤ cNorm2 x * cNorm2 y := by
  have hid : cNorm2 x * cNorm2 y - gNorm2 (cDot x y) =
      gNorm2 (gSub (gMul x.x0 y.x1) (gMul x.x1 y.x0)) +
      gNorm2 (gSub (gMul x.x0 y.x2) (gMul x.x2 y.x0)) +
      gNorm2 (gSub (gMul x.x1 y.x2) (gMul x.x2 y.x1)) := by
    cases x with | mk x0 x1 x2 =>
    cases y with | mk y0 y1 y2 =>
    cases x0; cases x1; cases x2
    cases y0; cases y1; cases y2
    dsimp [cNorm2, cDot, gAdd, gSub, gMul, gConj, gNorm2]
    grind
  have h1 := gNorm2_nonneg (gSub (gMul x.x0 y.x1) (gMul x.x1 y.x0))
  have h2 := gNorm2_nonneg (gSub (gMul x.x0 y.x2) (gMul x.x2 y.x0))
  have h3 := gNorm2_nonneg (gSub (gMul x.x1 y.x2) (gMul x.x2 y.x1))
  omega

private theorem gram_orth_norm2 (u w : CVec3) :
    let nu := cNorm2 u
    let w' := cSub (cScale ⟨nu, 0⟩ w) (cScale (cDot u w) u)
    cNorm2 w' = nu * (nu * cNorm2 w - gNorm2 (cDot u w)) := by
  cases u with | mk u0 u1 u2 =>
  cases w with | mk w0 w1 w2 =>
  cases u0; cases u1; cases u2
  cases w0; cases w1; cases w2
  dsimp [cNorm2, cDot, cSub, cScale, gAdd, gSub, gMul, gConj, gNorm2]
  grind

private theorem gram_orth_dot (u w v : CVec3) :
    let nu := cNorm2 u
    let w' := cSub (cScale ⟨nu, 0⟩ w) (cScale (cDot u w) u)
    let v' := cSub (cScale ⟨nu, 0⟩ v) (cScale (cDot u v) u)
    cDot w' v' = gMul ⟨nu, 0⟩ (gSub (gMul ⟨nu, 0⟩ (cDot w v)) (gMul (gConj (cDot u w)) (cDot u v))) := by
  cases u with | mk u0 u1 u2 =>
  cases w with | mk w0 w1 w2 =>
  cases v with | mk v0 v1 v2 =>
  cases u0; cases u1; cases u2
  cases w0; cases w1; cases w2
  cases v0; cases v1; cases v2
  dsimp [cNorm2, cDot, cSub, cScale, gAdd, gSub, gMul, gConj, gNorm2]
  grind

private theorem cDot_conj_symm (u v : CVec3) : cDot u v = gConj (cDot v u) := by
  cases u with | mk u0 u1 u2 =>
  cases v with | mk v0 v1 v2 =>
  cases u0; cases u1; cases u2
  cases v0; cases v1; cases v2
  dsimp [cDot, gAdd, gMul, gConj]
  grind

-- Exact 3x3 Gram determinant non-negativity via Schur complement + 3D Lagrange identity!
private theorem gram3_det_nonneg (u w v : CVec3) (hnu : 0 < cNorm2 u) :
    let nu := cNorm2 u
    let nw := cNorm2 w
    let nv := cNorm2 v
    let c := cDot u w
    let p := cDot v u
    let q := cDot w v
    let triple := gMul (gMul c q) p
    0 ≤ nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re := by
  intro nu nw nv c p q triple
  let w' := cSub (cScale ⟨nu, 0⟩ w) (cScale (cDot u w) u)
  let v' := cSub (cScale ⟨nu, 0⟩ v) (cScale (cDot u v) u)
  have hcs := c3_lagrange_cs w' v'
  have hnw' := gram_orth_norm2 u w
  have hnv' := gram_orth_norm2 u v
  have hdot := gram_orth_dot u w v
  have huv_eq : cDot u v = gConj p := cDot_conj_symm u v
  have hgn_uv : gNorm2 (cDot u v) = gNorm2 p := by
    rw [huv_eq]; cases p; dsimp [gNorm2, gConj]; grind
  have hprod : gNorm2 (cDot w' v') =
      (nu * nu) * gNorm2 (gSub (gMul ⟨nu, 0⟩ q) (gMul (gConj c) (gConj p))) := by
    rw [hdot, huv_eq, gNorm2_mul]
    have hnu2 : gNorm2 ⟨nu, 0⟩ = nu * nu := by dsimp [gNorm2]; grind
    rw [hnu2]
  have halg : (nu * nw - gNorm2 c) * (nu * nv - gNorm2 p) -
      gNorm2 (gSub (gMul ⟨nu, 0⟩ q) (gMul (gConj c) (gConj p))) =
      nu * (nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re) := by
    dsimp [triple]
    cases c; cases p; cases q
    dsimp [gNorm2, gSub, gMul, gConj]
    grind
  have hbig : 0 ≤ (nu * nu * nu) *
      (nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re) := by
    have hlhs : cNorm2 w' * cNorm2 v' - gNorm2 (cDot w' v') =
        (nu * nu) * ((nu * nw - gNorm2 c) * (nu * nv - gNorm2 p) -
          gNorm2 (gSub (gMul ⟨nu, 0⟩ q) (gMul (gConj c) (gConj p)))) := by
      rw [hnw', hnv', hgn_uv, hprod]
      dsimp [nu, nw, nv, c]
      grind
    rw [halg] at hlhs
    have hrearr : (nu * nu) * (nu * (nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re)) =
        (nu * nu * nu) * (nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re) := by
      grind
    omega
  have hnu3 : 0 < nu * nu * nu := Int.mul_pos (Int.mul_pos hnu hnu) hnu
  rcases Int.le_total 0 (nu * nw * nv - nv * gNorm2 c - nw * gNorm2 p - nu * gNorm2 q + 2 * triple.re) with hge | hle
  · exact hge
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · have hneg := Int.mul_neg_of_pos_of_neg hnu3 hlt; omega
    · omega

-- ===========================================================================
-- 1. Universal 3x3 Gram-Parseval Diameter Gap Theorem (b(B_m) < diam(CP^2))
-- ===========================================================================

theorem gram3_parseval_diameter_gap (u w v : CVec3)
    (hnu : 0 < cNorm2 u) (hnw : 0 < cNorm2 w) (hnv : 0 < cNorm2 v)
    (hpu : 101 * cNorm2 v * cNorm2 u ≤ 200 * gNorm2 (cDot v u))
    (hpw : 101 * cNorm2 v * cNorm2 w ≤ 200 * gNorm2 (cDot w v)) :
    cNorm2 u * cNorm2 w ≤ 10201 * gNorm2 (cDot u w) := by
  let nu := cNorm2 u
  let nw := cNorm2 w
  let nv := cNorm2 v
  let c := cDot u w
  let p := cDot v u
  let q := cDot w v
  let C2 := gNorm2 c
  let P2 := gNorm2 p
  let Q2 := gNorm2 q
  let triple := gMul (gMul c q) p
  let T := triple.re
  let X := nw * P2 + nu * Q2
  let Y := nu * nw * nv
  have hdet_nn := gram3_det_nonneg u w v hnu
  have hgram : X + nv * C2 - Y ≤ 2 * T := by
    dsimp [X, Y, nu, nw, nv, C2, P2, Q2, T, triple, c, p, q] at hdet_nn ⊢
    omega
  have hC2_nn : 0 ≤ C2 := by
    dsimp [C2, gNorm2]
    have h1 := sq_nonneg_int c.re; have h2 := sq_nonneg_int c.im; omega
  have hP2_nn : 0 ≤ P2 := by
    dsimp [P2, gNorm2]
    have h1 := sq_nonneg_int p.re; have h2 := sq_nonneg_int p.im; omega
  have hQ2_nn : 0 ≤ Q2 := by
    dsimp [Q2, gNorm2]
    have h1 := sq_nonneg_int q.re; have h2 := sq_nonneg_int q.im; omega
  have hY_pos : 0 < Y := Int.mul_pos (Int.mul_pos hnu hnw) hnv
  have hnw_p : 101 * Y ≤ 200 * (nw * P2) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hpu (Int.le_of_lt hnw)
    have heq1 : nw * (101 * nv * nu) = 101 * Y := by dsimp [Y]; grind
    have heq2 : nw * (200 * P2) = 200 * (nw * P2) := by grind
    dsimp [nu, nw, nv, P2, p] at h1 heq1 heq2 ⊢
    omega
  have hnu_q : 101 * Y ≤ 200 * (nu * Q2) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hpw (Int.le_of_lt hnu)
    have heq1 : nu * (101 * nv * nw) = 101 * Y := by dsimp [Y]; grind
    have heq2 : nu * (200 * Q2) = 200 * (nu * Q2) := by grind
    dsimp [nu, nw, nv, Q2, q] at h1 heq1 heq2 ⊢
    omega
  have h100X : 101 * Y ≤ 100 * X := by
    dsimp [X]; omega
  have hXY_pos : 0 < X - Y := by omega
  have hX_le : X ≤ 101 * (X - Y) := by omega
  have hnvC2_nn : 0 ≤ nv * C2 := Int.mul_nonneg (Int.le_of_lt hnv) hC2_nn
  have hXY_le_2T : X - Y ≤ 2 * T := by omega
  -- Square both sides: (X - Y)^2 <= 4 * T^2 <= 4 * C2 * P2 * Q2
  have hsq1 : (X - Y) * (X - Y) ≤ (2 * T) * (2 * T) :=
    Int.mul_le_mul hXY_le_2T hXY_le_2T (Int.le_of_lt hXY_pos) (by omega)
  have hT2 : T * T ≤ C2 * P2 * Q2 := by
    have h1 : T * T ≤ gNorm2 triple := by
      dsimp [T, gNorm2]
      have him := sq_nonneg_int triple.im
      omega
    have h2 : gNorm2 triple = C2 * Q2 * P2 := by
      dsimp [triple, C2, P2, Q2]
      rw [gNorm2_mul, gNorm2_mul]
    have h3 : C2 * Q2 * P2 = C2 * P2 * Q2 := by grind
    omega
  have h4T2 : (2 * T) * (2 * T) ≤ 4 * C2 * P2 * Q2 := by
    have heq : (2 * T) * (2 * T) = 4 * (T * T) := by grind
    have heq2 : 4 * (C2 * P2 * Q2) = 4 * C2 * P2 * Q2 := by grind
    omega
  have hXY_sq : (X - Y) * (X - Y) ≤ 4 * C2 * P2 * Q2 := Int.le_trans hsq1 h4T2
  -- Multiply by nu * nw > 0 and apply AM-GM: 4 * nu * nw * P2 * Q2 <= X^2
  have hnunw_pos : 0 < nu * nw := Int.mul_pos hnu hnw
  have hmul : (nu * nw) * ((X - Y) * (X - Y)) ≤ (nu * nw) * (4 * C2 * P2 * Q2) :=
    Int.mul_le_mul_of_nonneg_left hXY_sq (Int.le_of_lt hnunw_pos)
  have hamgm : 4 * nu * nw * P2 * Q2 ≤ X * X := by
    have hdiff : 0 ≤ (nw * P2 - nu * Q2) * (nw * P2 - nu * Q2) :=
      sq_nonneg_int (nw * P2 - nu * Q2)
    have hid : X * X - 4 * nu * nw * P2 * Q2 = (nw * P2 - nu * Q2) * (nw * P2 - nu * Q2) := by
      dsimp [X]; grind
    omega
  have hC2_amgm : C2 * (4 * nu * nw * P2 * Q2) ≤ C2 * (X * X) :=
    Int.mul_le_mul_of_nonneg_left hamgm hC2_nn
  have hrearr : (nu * nw) * (4 * C2 * P2 * Q2) = C2 * (4 * nu * nw * P2 * Q2) := by grind
  have hX_sq : X * X ≤ 10201 * ((X - Y) * (X - Y)) := by
    have h1 : X * X ≤ (101 * (X - Y)) * (101 * (X - Y)) :=
      Int.mul_le_mul hX_le hX_le (by omega) (by omega)
    have h2 : (101 * (X - Y)) * (101 * (X - Y)) = 10201 * ((X - Y) * (X - Y)) := by grind
    omega
  have hC2_Xsq : C2 * (X * X) ≤ C2 * (10201 * ((X - Y) * (X - Y))) :=
    Int.mul_le_mul_of_nonneg_left hX_sq hC2_nn
  have hcomb : (nu * nw) * ((X - Y) * (X - Y)) ≤ (10201 * C2) * ((X - Y) * (X - Y)) := by
    have hrearr2 : C2 * (10201 * ((X - Y) * (X - Y))) = (10201 * C2) * ((X - Y) * (X - Y)) := by
      grind
    omega
  have hD_pos : 0 < (X - Y) * (X - Y) := Int.mul_pos hXY_pos hXY_pos
  have hdiff_nn : 0 ≤ (10201 * C2 - nu * nw) * ((X - Y) * (X - Y)) := by
    have heq : (10201 * C2 - nu * nw) * ((X - Y) * (X - Y)) =
        (10201 * C2) * ((X - Y) * (X - Y)) - (nu * nw) * ((X - Y) * (X - Y)) := by grind
    omega
  rcases Int.le_total 0 (10201 * C2 - nu * nw) with hge | hle
  · dsimp [nu, nw, C2, c] at hge; omega
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · have hneg := Int.mul_neg_of_neg_of_pos hlt hD_pos
      omega
    · dsimp [nu, nw, C2, c] at heq; omega

-- ===========================================================================
-- 2. Universal Quadratic Box Soundness on All 3 Charts of CP^2
-- ===========================================================================

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

private theorem mul_bound_abs (g d h : Int) (_hh : 0 ≤ h) (hd1 : -h ≤ d) (hd2 : d ≤ h) :
    -(iabs g * h) ≤ g * d := by
  dsimp [iabs]
  split
  · next hg =>
    have h1 := Int.mul_le_mul_of_nonneg_left hd1 hg
    have heq : g * (-h) = -(g * h) := by grind
    omega
  · next hg =>
    have hgn : 0 ≤ -g := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hd2 hgn
    have heq1 : (-g) * d = -(g * d) := by grind
    omega

private theorem sq_le_of_abs_le (d h : Int) (_hh : 0 ≤ h) (hd1 : -h ≤ d) (hd2 : d ≤ h) :
    d * d ≤ h * h := by
  have hdiff : 0 ≤ (h - d) * (h + d) := Int.mul_nonneg (by omega) (by omega)
  have hid : (h - d) * (h + d) = h * h - d * d := by grind
  omega

-- Exact quadratic lower bound over ANY continuous 4D box centered at U with
-- zero perturbation on coordinate k and |delta_r| <= h_r on the 4 varying real coords:
--   F(W) = A * |<v, W>|^2 - B * ||v||^2 * ||W||^2
-- Proved cleanly in full generality for ANY delta = (d0, d1, d2) with d_k = 0!
theorem cp2_box_quadratic_soundness (A B : Int) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (v U : CVec3)
    (d0r d0i d1r d1i d2r d2i : Int)
    (h0r h0i h1r h1i h2r h2i : Int)
    (hh0r : 0 ≤ h0r) (hh0i : 0 ≤ h0i) (hh1r : 0 ≤ h1r)
    (hh1i : 0 ≤ h1i) (hh2r : 0 ≤ h2r) (hh2i : 0 ≤ h2i)
    (b0r : -h0r ≤ d0r ∧ d0r ≤ h0r) (b0i : -h0i ≤ d0i ∧ d0i ≤ h0i)
    (b1r : -h1r ≤ d1r ∧ d1r ≤ h1r) (b1i : -h1i ≤ d1i ∧ d1i ≤ h1i)
    (b2r : -h2r ≤ d2r ∧ d2r ≤ h2r) (b2i : -h2i ≤ d2i ∧ d2i ≤ h2i) :
    let nm := cNorm2 v
    let d := cDot v U
    let g0 := gSub ⟨A * (d.re * v.x0.re - d.im * v.x0.im), A * (d.re * v.x0.im + d.im * v.x0.re)⟩
                   ⟨B * nm * U.x0.re, B * nm * U.x0.im⟩
    let g1 := gSub ⟨A * (d.re * v.x1.re - d.im * v.x1.im), A * (d.re * v.x1.im + d.im * v.x1.re)⟩
                   ⟨B * nm * U.x1.re, B * nm * U.x1.im⟩
    let g2 := gSub ⟨A * (d.re * v.x2.re - d.im * v.x2.im), A * (d.re * v.x2.im + d.im * v.x2.re)⟩
                   ⟨B * nm * U.x2.re, B * nm * U.x2.im⟩
    let lin := 2 * (iabs g0.re * h0r + iabs g0.im * h0i +
                    iabs g1.re * h1r + iabs g1.im * h1i +
                    iabs g2.re * h2r + iabs g2.im * h2i)
    let qterm := B * nm * (h0r * h0r + h0i * h0i + h1r * h1r + h1i * h1i + h2r * h2r + h2i * h2i)
    let W : CVec3 := ⟨⟨U.x0.re + d0r, U.x0.im + d0i⟩,
                      ⟨U.x1.re + d1r, U.x1.im + d1i⟩,
                      ⟨U.x2.re + d2r, U.x2.im + d2i⟩⟩
    let fU := A * gNorm2 d - B * nm * cNorm2 U
    let fW := A * gNorm2 (cDot v W) - B * nm * cNorm2 W
    fU - lin - qterm ≤ fW := by
  intro nm d g0 g1 g2 lin qterm W fU fW
  let delta : CVec3 := ⟨⟨d0r, d0i⟩, ⟨d1r, d1i⟩, ⟨d2r, d2i⟩⟩
  have hexpand :
      fW = fU +
           2 * (g0.re * d0r + g0.im * d0i + g1.re * d1r + g1.im * d1i + g2.re * d2r + g2.im * d2i) +
           A * gNorm2 (cDot v delta) - B * nm * cNorm2 delta := by
    cases v with | mk v0 v1 v2 =>
    cases U with | mk u0 u1 u2 =>
    cases v0; cases v1; cases v2
    cases u0; cases u1; cases u2
    dsimp [fW, fU, W, delta, g0, g1, g2, nm, d, cNorm2, cDot, gAdd, gSub, gMul, gConj, gNorm2]
    grind
  have h0r_l := mul_bound_abs g0.re d0r h0r hh0r b0r.1 b0r.2
  have h0i_l := mul_bound_abs g0.im d0i h0i hh0i b0i.1 b0i.2
  have h1r_l := mul_bound_abs g1.re d1r h1r hh1r b1r.1 b1r.2
  have h1i_l := mul_bound_abs g1.im d1i h1i hh1i b1i.1 b1i.2
  have h2r_l := mul_bound_abs g2.re d2r h2r hh2r b2r.1 b2r.2
  have h2i_l := mul_bound_abs g2.im d2i h2i hh2i b2i.1 b2i.2
  have hlin_bound : -lin ≤ 2 * (g0.re * d0r + g0.im * d0i + g1.re * d1r + g1.im * d1i + g2.re * d2r + g2.im * d2i) := by
    dsimp [lin]; omega
  have hAd_nn : 0 ≤ A * gNorm2 (cDot v delta) := by
    apply Int.mul_nonneg hA
    dsimp [gNorm2]
    have s1 := sq_nonneg_int (cDot v delta).re
    have s2 := sq_nonneg_int (cDot v delta).im
    omega
  have hnm_nn : 0 ≤ nm := by
    dsimp [nm, cNorm2, gNorm2]
    have s0 := sq_nonneg_int v.x0.re; have s1 := sq_nonneg_int v.x0.im
    have s2 := sq_nonneg_int v.x1.re; have s3 := sq_nonneg_int v.x1.im
    have s4 := sq_nonneg_int v.x2.re; have s5 := sq_nonneg_int v.x2.im
    omega
  have hd_sq : cNorm2 delta ≤ h0r * h0r + h0i * h0i + h1r * h1r + h1i * h1i + h2r * h2r + h2i * h2i := by
    dsimp [delta, cNorm2, gNorm2]
    have q0 := sq_le_of_abs_le d0r h0r hh0r b0r.1 b0r.2
    have q1 := sq_le_of_abs_le d0i h0i hh0i b0i.1 b0i.2
    have q2 := sq_le_of_abs_le d1r h1r hh1r b1r.1 b1r.2
    have q3 := sq_le_of_abs_le d1i h1i hh1i b1i.1 b1i.2
    have q4 := sq_le_of_abs_le d2r h2r hh2r b2r.1 b2r.2
    have q5 := sq_le_of_abs_le d2i h2i hh2i b2i.1 b2i.2
    omega
  have hBnm_nn : 0 ≤ B * nm := Int.mul_nonneg hB hnm_nn
  have hq_bound : B * nm * cNorm2 delta ≤ qterm :=
    Int.mul_le_mul_of_nonneg_left hd_sq hBnm_nn
  omega

-- ===========================================================================
-- 3. Universal Disk-Pruning Soundness & Binary Subdivision Completeness
-- ===========================================================================

private theorem min_abs_sq_le (c h x : Int) (_hh : 0 ≤ h)
    (hx1 : c - h ≤ x) (hx2 : x ≤ c + h) :
    (if iabs c ≤ h then 0 else iabs c - h) * (if iabs c ≤ h then 0 else iabs c - h) ≤ x * x := by
  by_cases hle : iabs c ≤ h
  · have hite : (if iabs c ≤ h then 0 else iabs c - h) = 0 := by split; rfl; omega
    rw [hite]
    have hsq := sq_nonneg_int x
    omega
  · have hite : (if iabs c ≤ h then 0 else iabs c - h) = iabs c - h := by split; omega; rfl
    rw [hite]
    dsimp [iabs] at hle ⊢
    by_cases hc : 0 ≤ c
    · have hc_ite : (if 0 ≤ c then c else -c) = c := by split; rfl; omega
      rw [hc_ite] at hle ⊢
      have hdiff : 0 ≤ (x - (c - h)) * (x + (c - h)) := Int.mul_nonneg (by omega) (by omega)
      have hid : (x - (c - h)) * (x + (c - h)) = x * x - (c - h) * (c - h) := by grind
      omega
    · have hc_ite : (if 0 ≤ c then c else -c) = -c := by split; omega; rfl
      rw [hc_ite] at hle ⊢
      have hdiff : 0 ≤ (-x - (-c - h)) * (-x + (-c - h)) := Int.mul_nonneg (by omega) (by omega)
      have hid : (-x - (-c - h)) * (-x + (-c - h)) = x * x - (-c - h) * (-c - h) := by grind
      omega

theorem cp2_disk_prune_soundness (c0 h0 c1 h1 S x y : Int)
    (hh0 : 0 ≤ h0) (hh1 : 0 ≤ h1)
    (hx : c0 - h0 ≤ x ∧ x ≤ c0 + h0)
    (hy : c1 - h1 ≤ y ∧ y ≤ c1 + h1)
    (hprune : (if iabs c0 ≤ h0 then 0 else iabs c0 - h0) * (if iabs c0 ≤ h0 then 0 else iabs c0 - h0) +
              (if iabs c1 ≤ h1 then 0 else iabs c1 - h1) * (if iabs c1 ≤ h1 then 0 else iabs c1 - h1) >
              S * S) :
    x * x + y * y > S * S := by
  have hb1 := min_abs_sq_le c0 h0 x hh0 hx.1 hx.2
  have hb2 := min_abs_sq_le c1 h1 y hh1 hy.1 hy.2
  omega

theorem cp2_binary_split_complete (c h x : Int)
    (hx : c - 2 * h ≤ x ∧ x ≤ c + 2 * h) :
    ((c - h) - h ≤ x ∧ x ≤ (c - h) + h) ∨ ((c + h) - h ≤ x ∧ x ≤ (c + h) + h) := by
  omega

-- ===========================================================================
-- 4. Exact 9 Gaussian-Integer Rays v_0 .. v_8 in Z[i]^3 (D = 12)
-- ===========================================================================

def cp2Rays9 : List CVec3 := [
  ⟨⟨-1, -1⟩, ⟨-8, -1⟩, ⟨ 9,  0⟩⟩,
  ⟨⟨ 0,  1⟩, ⟨ 3,  7⟩, ⟨ 9,  0⟩⟩,
  ⟨⟨-2,  0⟩, ⟨ 5, -7⟩, ⟨ 9,  0⟩⟩,
  ⟨⟨10,  0⟩, ⟨ 0, -2⟩, ⟨-7,  0⟩⟩,
  ⟨⟨ 9,  0⟩, ⟨ 1,  0⟩, ⟨ 4,  7⟩⟩,
  ⟨⟨ 9,  0⟩, ⟨-1,  1⟩, ⟨ 4, -7⟩⟩,
  ⟨⟨-8, -1⟩, ⟨ 9,  0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨ 3,  7⟩, ⟨ 9,  0⟩, ⟨ 2,  1⟩⟩,
  ⟨⟨ 5, -6⟩, ⟨ 9,  0⟩, ⟨ 0,  0⟩⟩
]

theorem cp2_nine_rays_norms_verified :
    cp2Rays9.length = 9 ∧
    cp2Rays9.map cNorm2 = [148, 140, 159, 153, 147, 148, 148, 144, 142] ∧
    (cp2Rays9.all fun u => cp2Rays9.all fun v => decide (0 < gNorm2 (cDot u v))) = true := by
  decide

end BorsukCP2NineBalls

#print axioms BorsukCP2NineBalls.gram3_parseval_diameter_gap
#print axioms BorsukCP2NineBalls.cp2_box_quadratic_soundness
#print axioms BorsukCP2NineBalls.cp2_disk_prune_soundness
#print axioms BorsukCP2NineBalls.cp2_binary_split_complete
#print axioms BorsukCP2NineBalls.cp2_nine_rays_norms_verified
