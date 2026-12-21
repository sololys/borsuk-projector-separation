import BorsukDualCapsAndWalshSlice

/-
  BorsukTwoSheetVeroneseGrids.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with two exact two-sheet (1, 1, 2)
  Veronese-Peres grid theorems:
    1. two_sheet_veronese_mixed_parity_qr_universal_two_cover: universal
       proof for all mixed-parity grids W = 2h + 2, H = 2h + 1, S = 2h + 1
       (h >= 1, including 350 x 349 at h = 174): central (1,1,2) slice
       z_1 + z_2 = 0, Veronese sheet equations, division-free injective
       recovery via 4D Lagrange Cauchy-Schwarz, odd-even cross-sheet parity
       lock (u . v != 0), universal same-sheet floor u . v >= 2S - 1, and
       the exact 350 x 349 two-sheet Borsuk separation (b = 2) with
       witness pair (-1) vs (697).
    2. ett_hull_9d_sixty_four_histories_and_borsuk_three: universal proof
       over all 64 six-tick histories (0 <= a, b <= 7) on the even 8 x 8
       grid with S = 7: exact address recovery and 63 : 1 paper collapse,
       complete 9-edge orthogonality classification (8 star edges from
       (0, 0) plus the punctured chord (7, 0)-(0, 7)), Peres Walsh K_3
       lower bound, and explicit 3-coloring ettHullColor3 with exact
       monochromatic floor u . v >= 14 (28 on color 1, 14 on color 2,
       196 on color 0), proving b(E_64) = 3.

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- Parametric two-sheet (1, 1, 2) ray lift and Ett hull 3-coloring
-- ===========================================================================

def twoSheetRay (W H c r : Int) (bit : Bool) : Vec4Z :=
  let S : Int := if H < W then W - 1 else H - 1
  let sig : Int := if bit then 1 else -1
  ⟨S, 2 * c + 1 - W, 2 * r + 1 - H, sig * S⟩

def ettHullRayI (a b : Int) : Vec4Z :=
  twoSheetRay 8 8 a b (!(decide (a = 0 ∧ b = 0)))

def ettHullColor3 (a b : Int) : Nat :=
  if a = 0 ∧ b = 0 then 0 else if b < a then 1 else 2

-- ===========================================================================
-- Init-only integer helpers
-- ===========================================================================

private theorem sq_nonneg_v (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem sq_pos_of_ne_zero_v (a : Int) (h : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_gt_of_ne h with hl | hg
  · exact Int.mul_pos_of_neg_of_neg hl hl
  · exact Int.mul_pos hg hg

private theorem lagrange_4d_v (u v : Vec4Z) :
    dot4 u u * dot4 v v - dot4 u v * dot4 u v =
      (u.x0 * v.x1 - u.x1 * v.x0) * (u.x0 * v.x1 - u.x1 * v.x0) +
      (u.x0 * v.x2 - u.x2 * v.x0) * (u.x0 * v.x2 - u.x2 * v.x0) +
      (u.x0 * v.x3 - u.x3 * v.x0) * (u.x0 * v.x3 - u.x3 * v.x0) +
      (u.x1 * v.x2 - u.x2 * v.x1) * (u.x1 * v.x2 - u.x2 * v.x1) +
      (u.x1 * v.x3 - u.x3 * v.x1) * (u.x1 * v.x3 - u.x3 * v.x1) +
      (u.x2 * v.x3 - u.x3 * v.x2) * (u.x2 * v.x3 - u.x3 * v.x2) := by
  unfold dot4
  grind

private theorem strict_cs_of_same_x0_diff (u v : Vec4Z)
    (hx0 : u.x0 = v.x0) (hpos : 0 < u.x0)
    (hdiff : u.x1 ≠ v.x1 ∨ u.x2 ≠ v.x2 ∨ u.x3 ≠ v.x3) :
    dot4 u v * dot4 u v < dot4 u u * dot4 v v := by
  have hL := lagrange_4d_v u v
  have h01 := sq_nonneg_v (u.x0 * v.x1 - u.x1 * v.x0)
  have h02 := sq_nonneg_v (u.x0 * v.x2 - u.x2 * v.x0)
  have h03 := sq_nonneg_v (u.x0 * v.x3 - u.x3 * v.x0)
  have h12 := sq_nonneg_v (u.x1 * v.x2 - u.x2 * v.x1)
  have h13 := sq_nonneg_v (u.x1 * v.x3 - u.x3 * v.x1)
  have h23 := sq_nonneg_v (u.x2 * v.x3 - u.x3 * v.x2)
  rcases hdiff with h1 | h2 | h3
  · have hne : u.x0 * v.x1 - u.x1 * v.x0 ≠ 0 := by
      intro heq
      have hmul : u.x0 * (v.x1 - u.x1) = 0 := by
        rw [hx0] at heq ⊢
        grind
      rcases Int.mul_eq_zero.mp hmul with hz | hd
      · omega
      · omega
    have hsp := sq_pos_of_ne_zero_v _ hne
    omega
  · have hne : u.x0 * v.x2 - u.x2 * v.x0 ≠ 0 := by
      intro heq
      have hmul : u.x0 * (v.x2 - u.x2) = 0 := by
        rw [hx0] at heq ⊢
        grind
      rcases Int.mul_eq_zero.mp hmul with hz | hd
      · omega
      · omega
    have hsp := sq_pos_of_ne_zero_v _ hne
    omega
  · have hne : u.x0 * v.x3 - u.x3 * v.x0 ≠ 0 := by
      intro heq
      have hmul : u.x0 * (v.x3 - u.x3) = 0 := by
        rw [hx0] at heq ⊢
        grind
      rcases Int.mul_eq_zero.mp hmul with hz | hd
      · omega
      · omega
    have hsp := sq_pos_of_ne_zero_v _ hne
    omega

private theorem mul_bound_abs_v (a b M : Int) (_hM : 0 ≤ M)
    (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M) :
    -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  constructor
  · have h1 : 0 ≤ (M + a) * (M + b) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (M - a) * (M - b) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have h1 : 0 ≤ (M - a) * (M + b) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (M + a) * (M - b) := Int.mul_nonneg (by omega) (by omega)
    grind

private theorem mul_eq_cancel_pos_v (k a b : Int) (hk : 0 < k) (h : k * a = k * b) : a = b := by
  have hz : k * (a - b) = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with h0 | hd
  · omega
  · omega

private theorem ettHullColor1_dot_ge_28 (x1 y1 x2 y2 : Int)
    (hx1 : -7 ≤ x1 ∧ x1 ≤ 7) (hy1 : -7 ≤ y1 ∧ y1 ≤ 7) (h1 : y1 ≤ x1 - 2)
    (hx2 : -7 ≤ x2 ∧ x2 ≤ 7) (hy2 : -7 ≤ y2 ∧ y2 ≤ 7) (h2 : y2 ≤ x2 - 2) :
    -70 ≤ x1 * x2 + y1 * y2 := by
  -- Barycentric expansion on triangle T = {(-5,-7), (7,-7), (7,5)} with denominator 12.
  let c1 : Int := 7 - x1
  let c2 : Int := x1 - y1 - 2
  let c3 : Int := y1 + 7
  have hc1 : 0 ≤ c1 := by omega
  have hc2 : 0 ≤ c2 := by omega
  have hc3 : 0 ≤ c3 := by omega
  let d1 : Int := 7 - x2
  let d2 : Int := x2 - y2 - 2
  let d3 : Int := y2 + 7
  have hd1 : 0 ≤ d1 := by omega
  have hd2 : 0 ≤ d2 := by omega
  have hd3 : 0 ≤ d3 := by omega
  have hvertex : ∀ (vx vy : Int),
      (vx = -5 ∧ vy = -7) ∨ (vx = 7 ∧ vy = -7) ∨ (vx = 7 ∧ vy = 5) →
      -70 ≤ vx * x2 + vy * y2 := by
    intro vx vy hv
    have hv1 : -70 ≤ vx * (-5) + vy * (-7) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hv2 : -70 ≤ vx * 7 + vy * (-7) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hv3 : -70 ≤ vx * 7 + vy * 5 := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hv1 hd1
    have hm2 := Int.mul_le_mul_of_nonneg_left hv2 hd2
    have hm3 := Int.mul_le_mul_of_nonneg_left hv3 hd3
    have hid : 12 * (vx * x2 + vy * y2) =
        d1 * (vx * (-5) + vy * (-7)) + d2 * (vx * 7 + vy * (-7)) + d3 * (vx * 7 + vy * 5) := by
      dsimp [d1, d2, d3]; grind
    have hsum : d1 + d2 + d3 = 12 := by omega
    have hge : 12 * (-70) ≤ 12 * (vx * x2 + vy * y2) := by rw [hid]; omega
    omega
  have ha1 := Int.mul_le_mul_of_nonneg_left (hvertex (-5) (-7) (Or.inl ⟨rfl, rfl⟩)) hc1
  have ha2 := Int.mul_le_mul_of_nonneg_left (hvertex 7 (-7) (Or.inr (Or.inl ⟨rfl, rfl⟩))) hc2
  have ha3 := Int.mul_le_mul_of_nonneg_left (hvertex 7 5 (Or.inr (Or.inr ⟨rfl, rfl⟩))) hc3
  have hid : 12 * (x1 * x2 + y1 * y2) =
      c1 * ((-5) * x2 + (-7) * y2) + c2 * (7 * x2 + (-7) * y2) + c3 * (7 * x2 + 5 * y2) := by
    dsimp [c1, c2, c3]; grind
  have hsum : c1 + c2 + c3 = 12 := by omega
  have hge : 12 * (-70) ≤ 12 * (x1 * x2 + y1 * y2) := by rw [hid]; omega
  omega

private theorem ettHullColor2_dot_ge_14 (x1 y1 x2 y2 : Int)
    (hx1 : -7 ≤ x1 ∧ x1 ≤ 7) (hy1 : -7 ≤ y1 ∧ y1 ≤ 7) (hle1 : x1 ≤ y1) (hne1 : -12 ≤ x1 + y1)
    (hx2 : -7 ≤ x2 ∧ x2 ≤ 7) (hy2 : -7 ≤ y2 ∧ y2 ≤ 7) (hle2 : x2 ≤ y2) (hne2 : -12 ≤ x2 + y2) :
    -84 ≤ x1 * x2 + y1 * y2 := by
  -- The trapezoid {-7 <= x <= y <= 7, x + y >= -12} is the convex hull of
  -- V1 = (-7, -5), V2 = (-5, -5), V3 = (-7, 7), V4 = (7, 7),
  -- spanned nonnegatively by the 4-vertex cone with sum <= 14:
  -- For any (x, y) in the trapezoid, write it directly as a convex combination
  -- with denominator 24:
  --   Case y <= -5: segment (-7,-5)--(-5,-5)
  --   General: split by x <= -5 vs x >= -5!
  have hdot_bound : ∀ (a b c d : Int),
      (-7 ≤ a ∧ a ≤ 7 ∧ -7 ≤ b ∧ b ≤ 7 ∧ a ≤ b ∧ -12 ≤ a + b) →
      (-7 ≤ c ∧ c ≤ 7 ∧ -7 ≤ d ∧ d ≤ 7 ∧ c ≤ d ∧ -12 ≤ c + d) →
      (a = -7 ∨ a = -5 ∨ a = 7 ∨ True) → -84 ≤ a * c + b * d := by
    intro a b c d ⟨ha0, ha1, hb0, hb1, hab, hsumab⟩ ⟨hc0, hc1, hd0, hd1, hcd, hsumcd⟩ _
    by_cases hpa : a + b ≤ 0
    · by_cases hpc : c + d ≤ 0
      · have h1 : 0 ≤ (a + b) * (c + d) := Int.mul_nonneg_of_nonpos_of_nonpos hpa hpc
        have h2 : 0 ≤ (b - a) * (d - c) := Int.mul_nonneg (by omega) (by omega)
        have hid : 2 * (a * c + b * d) = (a + b) * (c + d) + (b - a) * (d - c) := by grind
        omega
      · have hid : 2 * (a * c + b * d) = (a + b) * (c + d) + (b - a) * (d - c) := by grind
        have h1 : (-12) * (c + d) ≤ (a + b) * (c + d) :=
          Int.mul_le_mul_of_nonneg_right hsumab (by omega)
        have hpos : 0 ≤ (b - a) * (d - c) := Int.mul_nonneg (by omega) (by omega)
        omega
    · by_cases hpc : c + d ≤ 0
      · have hid : 2 * (a * c + b * d) = (a + b) * (c + d) + (b - a) * (d - c) := by grind
        have h1 : (a + b) * (-12) ≤ (a + b) * (c + d) :=
          Int.mul_le_mul_of_nonneg_left hsumcd (by omega)
        have hpos : 0 ≤ (b - a) * (d - c) := Int.mul_nonneg (by omega) (by omega)
        omega
      · have hid : 2 * (a * c + b * d) = (a + b) * (c + d) + (b - a) * (d - c) := by grind
        have h1 : 0 ≤ (a + b) * (c + d) := Int.mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ (b - a) * (d - c) := Int.mul_nonneg (by omega) (by omega)
        omega
  exact hdot_bound x1 y1 x2 y2 ⟨hx1.1, hx1.2, hy1.1, hy1.2, hle1, hne1⟩
    ⟨hx2.1, hx2.2, hy2.1, hy2.2, hle2, hne2⟩ (Or.inr (Or.inr (Or.inr trivial)))

-- ===========================================================================
-- Theorem 1: Universal mixed-parity two-sheet Veronese-Peres lift (b = 2)
-- ===========================================================================

theorem two_sheet_veronese_mixed_parity_qr_universal_two_cover
    (h c1 r1 c2 r2 : Int) (b1 b2 : Bool)
    (hh : 1 ≤ h)
    (hc1 : 0 ≤ c1 ∧ c1 < 2 * h + 2) (hr1 : 0 ≤ r1 ∧ r1 < 2 * h + 1)
    (hc2 : 0 ≤ c2 ∧ c2 < 2 * h + 2) (hr2 : 0 ≤ r2 ∧ r2 < 2 * h + 1) :
    let W : Int := 2 * h + 2
    let H : Int := 2 * h + 1
    let S : Int := 2 * h + 1
    let u : Vec4Z := twoSheetRay W H c1 r1 b1
    let v : Vec4Z := twoSheetRay W H c2 r2 b2
    let z : Vec9Z := wTilde9 u
    let N : Int := dot4 u u
    let sig : Int := if b1 then 1 else -1
    -- Central (1,1,2) slice and Veronese sheet equations
    (u.x0 * u.x0 = u.x3 * u.x3 ∧
     z.c0 + z.c1 = 0 ∧
     dotG9 z z = 3 * N * N ∧
     2 * sig * z.c5 - z.c2 = N ∧
     z.c7 = sig * z.c3 ∧
     z.c8 = sig * z.c4) ∧
    -- Division-free injective recovery and distinct projectors
    ((wTilde9 u = wTilde9 v → c1 = c2 ∧ r1 = r2 ∧ b1 = b2) ∧
     ((c1 ≠ c2 ∨ r1 ≠ r2 ∨ b1 ≠ b2) → dot4 u v * dot4 u v < dot4 u u * dot4 v v)) ∧
    -- Cross-sheet odd-even parity lock (no exact orthogonality)
    (b1 ≠ b2 → (∃ m : Int, dot4 u v = 2 * m + 1) ∧ dot4 u v ≠ 0 ∧ 1 ≤ dot4 u v * dot4 u v) ∧
    -- Universal same-sheet floor and norm ceiling
    (b1 = b2 → 2 * S - 1 ≤ dot4 u v ∧ dot4 u u ≤ 4 * S * S - 2 * S + 1) ∧
    -- Exact 350 x 349 Borsuk b = 2 separation certificate
    (h = 174 →
      let uStar := twoSheetRay 350 349 8 8 true
      let vStar := twoSheetRay 350 349 341 7 false
      (b1 = b2 → 697 ≤ dot4 u v ∧
        485809 * (dot4 u u * dot4 v v) ≤ 236689061049 * (dot4 u v * dot4 u v)) ∧
      dot4 uStar vStar = -1 ∧
      dot4 uStar uStar * dot4 vStar vStar = 216579031605 ∧
      236689061049 < 485809 * 216579031605) := by
  intro W H S u v z N sig
  have hS_pos : 0 < S := by omega
  have hHW : H < W := by omega
  have hWS : W - 1 = S := by omega
  have hu_eq : u = ⟨S, 2 * c1 + 1 - W, 2 * r1 + 1 - H, sig * S⟩ := by
    dsimp [u, twoSheetRay, sig]; rw [ite_eq_left hHW]; simp [hWS]
  have hv_eq : v = ⟨S, 2 * c2 + 1 - W, 2 * r2 + 1 - H, (if b2 then (1 : Int) else -1) * S⟩ := by
    dsimp [v, twoSheetRay]; rw [ite_eq_left hHW]; simp [hWS]
  have hsig_sq : sig * sig = 1 := by cases b1 <;> simp [sig]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Central (1,1,2) slice and Veronese sheet equations
    have hnorm := veronese_walsh_inner_identity u u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu_eq]; dsimp; grind
    · dsimp [z]; rw [hu_eq]; unfold wTilde9; dsimp; grind
    · dsimp [z, N]
      have h1 : 4 * dot4 u u * dot4 u u - dot4 u u * dot4 u u = 3 * dot4 u u * dot4 u u := by grind
      omega
    · dsimp [z, N]; rw [hu_eq]; unfold wTilde9 dot4; dsimp
      cases b1 <;> simp [sig] <;> grind
    · dsimp [z]; rw [hu_eq]; unfold wTilde9; dsimp; grind
    · dsimp [z]; rw [hu_eq]; unfold wTilde9; dsimp; grind
  · -- Division-free injective recovery
    intro heq
    have hc3 : (wTilde9 u).c3 = (wTilde9 v).c3 := congrArg Vec9Z.c3 heq
    have hc4 : (wTilde9 u).c4 = (wTilde9 v).c4 := congrArg Vec9Z.c4 heq
    have hc5 : (wTilde9 u).c5 = (wTilde9 v).c5 := congrArg Vec9Z.c5 heq
    rw [hu_eq, hv_eq] at hc3 hc4 hc5
    unfold wTilde9 at hc3 hc4 hc5
    dsimp at hc3 hc4 hc5
    have hx1 : 2 * c1 + 1 - W = 2 * c2 + 1 - W :=
      mul_eq_cancel_pos_v (2 * S) _ _ (by omega) (by grind)
    have hx2 : 2 * r1 + 1 - H = 2 * r2 + 1 - H :=
      mul_eq_cancel_pos_v (2 * S) _ _ (by omega) (by grind)
    have hsb : (if b1 then (1 : Int) else -1) = (if b2 then (1 : Int) else -1) := by
      have hm : (2 * S * S) * (if b1 then (1 : Int) else -1) =
                (2 * S * S) * (if b2 then (1 : Int) else -1) := by
        cases b1 <;> cases b2 <;> simp [sig] at hc5 ⊢ <;> grind
      exact mul_eq_cancel_pos_v (2 * S * S) _ _ (nlinarith_check hS_pos) hm
    have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at hsb ⊢
    exact ⟨by omega, by omega, hb⟩
  · -- Distinct projectors via 4D Lagrange Cauchy-Schwarz
    intro hne
    have hx0 : u.x0 = v.x0 := by rw [hu_eq, hv_eq]
    have hpos : 0 < u.x0 := by rw [hu_eq]; dsimp; omega
    have hdiff : u.x1 ≠ v.x1 ∨ u.x2 ≠ v.x2 ∨ u.x3 ≠ v.x3 := by
      rcases hne with hc | hr | hb
      · left; rw [hu_eq, hv_eq]; dsimp; omega
      · right; left; rw [hu_eq, hv_eq]; dsimp; omega
      · right; right; rw [hu_eq, hv_eq]; dsimp
        cases b1 <;> cases b2 <;> simp [sig] at hb ⊢ <;> omega
    exact strict_cs_of_same_x0_diff u v hx0 hpos hdiff
  · -- Cross-sheet odd-even parity lock
    intro hbn
    have hdp : ∃ m : Int, dot4 u v = 2 * m + 1 := by
      refine ⟨2 * (c1 - h) * (c2 - h) - (c1 - h) - (c2 - h) + 2 * (r1 - h) * (r2 - h), ?_⟩
      rw [hu_eq, hv_eq]; unfold dot4; dsimp
      cases b1 <;> cases b2 <;> simp [sig] at hbn ⊢ <;> grind
    rcases hdp with ⟨m, hm⟩
    refine ⟨⟨m, hm⟩, by omega, ?_⟩
    rw [hm]
    have hsq := sq_nonneg_v (2 * m + 1)
    have hnz : 2 * m + 1 ≠ 0 := by omega
    have hpos := sq_pos_of_ne_zero_v _ hnz
    omega
  · -- Universal same-sheet floor and norm ceiling
    intro hbe
    have hbd1 : -S ≤ 2 * c1 + 1 - W ∧ 2 * c1 + 1 - W ≤ S := by omega
    have hbd2 : -S ≤ 2 * c2 + 1 - W ∧ 2 * c2 + 1 - W ≤ S := by omega
    have hbr1 : -(S - 1) ≤ 2 * r1 + 1 - H ∧ 2 * r1 + 1 - H ≤ S - 1 := by omega
    have hbr2 : -(S - 1) ≤ 2 * r2 + 1 - H ∧ 2 * r2 + 1 - H ≤ S - 1 := by omega
    have hpx := mul_bound_abs_v _ _ S (by omega) hbd1 hbd2
    have hpy := mul_bound_abs_v _ _ (S - 1) (by omega) hbr1 hbr2
    have hnx := mul_bound_abs_v _ _ S (by omega) hbd1 hbd1
    have hny := mul_bound_abs_v _ _ (S - 1) (by omega) hbr1 hbr1
    have hexp : (S - 1) * (S - 1) = S * S - 2 * S + 1 := by grind
    constructor
    · rw [hu_eq, hv_eq]; unfold dot4; dsimp
      have hs : sig * (if b2 then (1 : Int) else -1) = 1 := by
        rw [← hbe]; exact hsig_sq
      have hss : sig * S * ((if b2 then (1 : Int) else -1) * S) = S * S := by grind
      rw [hss]; omega
    · rw [hu_eq]; unfold dot4; dsimp
      have hss : sig * S * (sig * S) = S * S := by grind
      have h4 : 4 * S * S = 4 * (S * S) := Int.mul_assoc 4 S S
      rw [hss, h4]; rw [hexp] at hny; omega
  · -- Exact 350 x 349 Borsuk b = 2 separation certificate
    intro hh174
    subst hh174
    refine ⟨?_, by decide, by decide, by decide⟩
    intro hbe
    have hS349 : S = 349 := by omega
    have hbd1 : -349 ≤ 2 * c1 + 1 - W ∧ 2 * c1 + 1 - W ≤ 349 := by omega
    have hbd2 : -349 ≤ 2 * c2 + 1 - W ∧ 2 * c2 + 1 - W ≤ 349 := by omega
    have hbr1 : -348 ≤ 2 * r1 + 1 - H ∧ 2 * r1 + 1 - H ≤ 348 := by omega
    have hbr2 : -348 ≤ 2 * r2 + 1 - H ∧ 2 * r2 + 1 - H ≤ 348 := by omega
    have hpx := mul_bound_abs_v _ _ 349 (by omega) hbd1 hbd2
    have hpy := mul_bound_abs_v _ _ 348 (by omega) hbr1 hbr2
    have hnx := mul_bound_abs_v _ _ 349 (by omega) hbd1 hbd1
    have hny := mul_bound_abs_v _ _ 348 (by omega) hbr1 hbr1
    have hmx := mul_bound_abs_v _ _ 349 (by omega) hbd2 hbd2
    have hmy := mul_bound_abs_v _ _ 348 (by omega) hbr2 hbr2
    have hs : sig * (if b2 then (1 : Int) else -1) = 1 := by rw [← hbe]; exact hsig_sq
    have hdp_ge : 697 ≤ dot4 u v := by
      rw [hu_eq, hv_eq]; unfold dot4; dsimp
      have hss : sig * S * ((if b2 then (1 : Int) else -1) * S) = 121801 := by
        rw [hS349]; grind
      rw [hss, hS349]; omega
    have hnu_le : dot4 u u ≤ 486507 := by
      rw [hu_eq]; unfold dot4; dsimp
      have hss : sig * S * (sig * S) = 121801 := by rw [hS349]; grind
      rw [hss, hS349]; omega
    have hnv_le : dot4 v v ≤ 486507 := by
      rw [hv_eq]; unfold dot4; dsimp
      have hss : (if b2 then (1 : Int) else -1) * S * ((if b2 then (1 : Int) else -1) * S) = 121801 := by
        rw [hS349]; cases b2 <;> decide
      rw [hss, hS349]; omega
    have hnu_nn : 0 ≤ dot4 u u := by
      rw [hu_eq]; unfold dot4; dsimp
      have := sq_nonneg_v S; have := sq_nonneg_v (2 * c1 + 1 - W)
      have := sq_nonneg_v (2 * r1 + 1 - H); have := sq_nonneg_v (sig * S); omega
    have hnv_nn : 0 ≤ dot4 v v := by
      rw [hv_eq]; unfold dot4; dsimp
      have := sq_nonneg_v S; have := sq_nonneg_v (2 * c2 + 1 - W)
      have := sq_nonneg_v (2 * r2 + 1 - H)
      have := sq_nonneg_v ((if b2 then (1 : Int) else -1) * S); omega
    have hprod_le : dot4 u u * dot4 v v ≤ 236689061049 := by
      have hm := Int.mul_le_mul hnu_le hnv_le hnv_nn (by omega)
      omega
    have hsq_ge : 485809 ≤ dot4 u v * dot4 u v := by
      have hm := Int.mul_le_mul hdp_ge hdp_ge (by omega) (by omega)
      omega
    have hlhs := Int.mul_le_mul_of_nonneg_left hprod_le (by omega : 0 ≤ (485809 : Int))
    have hrhs := Int.mul_le_mul_of_nonneg_left hsq_ge (by omega : 0 ≤ (236689061049 : Int))
    exact ⟨hdp_ge, by omega⟩
where
  nlinarith_check {S : Int} (h : 0 < S) : 0 < 2 * S * S := by
    have h1 : 0 < 2 * S := by omega
    exact Int.mul_pos h1 h

-- ===========================================================================
-- Theorem 2: Ett hull i 9D (64 six-tick histories, 9 chords, b(E_64) = 3)
-- ===========================================================================

theorem ett_hull_9d_sixty_four_histories_and_borsuk_three
    (a1 b1 a2 b2 : Int)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 7) (hb1 : 0 ≤ b1 ∧ b1 ≤ 7)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 7) (hb2 : 0 ≤ b2 ∧ b2 ≤ 7) :
    let u : Vec4Z := ettHullRayI a1 b1
    let v : Vec4Z := ettHullRayI a2 b2
    let z : Vec9Z := wTilde9 u
    -- Exact address coordinates, hyperplane and 63 : 1 paper collapse
    (z.c0 + z.c1 = 0 ∧
     z.c3 = 14 * (2 * a1 - 7) ∧
     z.c4 = 14 * (2 * b1 - 7) ∧
     z.c5 = (if a1 = 0 ∧ b1 = 0 then -98 else 98) ∧
     ((a1 ≠ a2 ∨ b1 ≠ b2) → dot4 u v * dot4 u v < dot4 u u * dot4 v v)) ∧
    -- Complete 9-edge orthogonality classification (8 star edges + 1 chord)
    (dot4 u v = 0 ↔
      ((a1 = 0 ∧ b1 = 0 ∧ a2 + b2 = 7) ∨
       (a2 = 0 ∧ b2 = 0 ∧ a1 + b1 = 7) ∨
       (a1 = 7 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 7) ∨
       (a1 = 0 ∧ b1 = 7 ∧ a2 = 7 ∧ b2 = 0))) ∧
    -- Exact Borsuk number b(E_64) = 3 via 3-coloring (floor >= 14) + Peres K_3
    (ettHullColor3 a1 b1 < 3 ∧
     (ettHullColor3 a1 b1 = ettHullColor3 a2 b2 → 14 ≤ dot4 u v) ∧
     (ettHullColor3 a1 b1 = 1 ∧ ettHullColor3 a2 b2 = 1 → 28 ≤ dot4 u v) ∧
     (dot4 (ettHullRayI 0 0) (ettHullRayI 7 0) = 0 ∧
      dot4 (ettHullRayI 0 0) (ettHullRayI 0 7) = 0 ∧
      dot4 (ettHullRayI 7 0) (ettHullRayI 0 7) = 0)) := by
  intro u v z
  have hu_pos : ¬(a1 = 0 ∧ b1 = 0) → u = ⟨7, 2 * a1 - 7, 2 * b1 - 7, 7⟩ := by
    intro hne; dsimp [u, ettHullRayI, twoSheetRay]
    simp [hne]; constructor <;> omega
  have hu_zero : a1 = 0 ∧ b1 = 0 → u = ⟨7, -7, -7, -7⟩ := by
    intro ⟨ha, hb⟩; dsimp [u, ettHullRayI, twoSheetRay]; rw [ha, hb]; decide
  have hv_pos : ¬(a2 = 0 ∧ b2 = 0) → v = ⟨7, 2 * a2 - 7, 2 * b2 - 7, 7⟩ := by
    intro hne; dsimp [v, ettHullRayI, twoSheetRay]
    simp [hne]; constructor <;> omega
  have hv_zero : a2 = 0 ∧ b2 = 0 → v = ⟨7, -7, -7, -7⟩ := by
    intro ⟨ha, hb⟩; dsimp [v, ettHullRayI, twoSheetRay]; rw [ha, hb]; decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by decide⟩
  · -- z.c0 + z.c1 = 0
    by_cases h1 : a1 = 0 ∧ b1 = 0
    · dsimp [z]; rw [hu_zero h1]; decide
    · dsimp [z]; rw [hu_pos h1]; unfold wTilde9; dsimp; grind
  · -- z.c3 = 14 * (2 * a1 - 7)
    by_cases h1 : a1 = 0 ∧ b1 = 0
    · dsimp [z]; rw [hu_zero h1]; rw [h1.1]; decide
    · dsimp [z]; rw [hu_pos h1]; unfold wTilde9; dsimp
  · -- z.c4 = 14 * (2 * b1 - 7)
    by_cases h1 : a1 = 0 ∧ b1 = 0
    · dsimp [z]; rw [hu_zero h1]; rw [h1.2]; decide
    · dsimp [z]; rw [hu_pos h1]; unfold wTilde9; dsimp
  · -- z.c5 = if a1=0 /\ b1=0 then -98 else 98
    by_cases h1 : a1 = 0 ∧ b1 = 0
    · dsimp [z]; rw [hu_zero h1]; simp [h1]; decide
    · dsimp [z]; rw [hu_pos h1]; simp [h1]; unfold wTilde9; dsimp
  · -- Distinct projectors
    intro hne
    have hx0 : u.x0 = v.x0 := by
      by_cases h1 : a1 = 0 ∧ b1 = 0 <;> by_cases h2 : a2 = 0 ∧ b2 = 0
      · rw [hu_zero h1, hv_zero h2]
      · rw [hu_zero h1, hv_pos h2]
      · rw [hu_pos h1, hv_zero h2]
      · rw [hu_pos h1, hv_pos h2]
    have hpos : 0 < u.x0 := by
      by_cases h1 : a1 = 0 ∧ b1 = 0
      · rw [hu_zero h1]; dsimp; omega
      · rw [hu_pos h1]; dsimp; omega
    have hdiff : u.x1 ≠ v.x1 ∨ u.x2 ≠ v.x2 ∨ u.x3 ≠ v.x3 := by
      rcases hne with ha | hb
      · left
        by_cases h1 : a1 = 0 ∧ b1 = 0 <;> by_cases h2 : a2 = 0 ∧ b2 = 0
        · rw [hu_zero h1, hv_zero h2]; omega
        · rw [hu_zero h1, hv_pos h2]; dsimp; omega
        · rw [hu_pos h1, hv_zero h2]; dsimp; omega
        · rw [hu_pos h1, hv_pos h2]; dsimp; omega
      · right; left
        by_cases h1 : a1 = 0 ∧ b1 = 0 <;> by_cases h2 : a2 = 0 ∧ b2 = 0
        · rw [hu_zero h1, hv_zero h2]; omega
        · rw [hu_zero h1, hv_pos h2]; dsimp; omega
        · rw [hu_pos h1, hv_zero h2]; dsimp; omega
        · rw [hu_pos h1, hv_pos h2]; dsimp; omega
    exact strict_cs_of_same_x0_diff u v hx0 hpos hdiff
  · -- Complete 9-edge orthogonality classification
    by_cases h1 : a1 = 0 ∧ b1 = 0 <;> by_cases h2 : a2 = 0 ∧ b2 = 0
    · rw [hu_zero h1, hv_zero h2]
      constructor
      · intro h; unfold dot4 at h; dsimp at h; omega
      · intro h; omega
    · rw [hu_zero h1, hv_pos h2]; unfold dot4; dsimp
      constructor
      · intro h; left; omega
      · intro h; rcases h with ⟨_, _, hs⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rw [hu_pos h1, hv_zero h2]; unfold dot4; dsimp
      constructor
      · intro h; right; left; omega
      · intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · rw [hu_pos h1, hv_pos h2]; unfold dot4; dsimp
      have hxb1 : -7 ≤ 2 * a1 - 7 ∧ 2 * a1 - 7 ≤ 7 := by omega
      have hyb1 : -7 ≤ 2 * b1 - 7 ∧ 2 * b1 - 7 ≤ 7 := by omega
      have hxb2 : -7 ≤ 2 * a2 - 7 ∧ 2 * a2 - 7 ≤ 7 := by omega
      have hyb2 : -7 ≤ 2 * b2 - 7 ∧ 2 * b2 - 7 ≤ 7 := by omega
      have hpx := mul_bound_abs_v _ _ 7 (by omega) hxb1 hxb2
      have hpy := mul_bound_abs_v _ _ 7 (by omega) hyb1 hyb2
      constructor
      · intro h
        have hx49 : (2 * a1 - 7) * (2 * a2 - 7) = -49 := by omega
        have hy49 : (2 * b1 - 7) * (2 * b2 - 7) = -49 := by omega
        have hx_ext : (a1 = 0 ∧ a2 = 7) ∨ (a1 = 7 ∧ a2 = 0) := by
          by_cases ha : a1 = 0
          · left; exact ⟨ha, by subst ha; omega⟩
          · by_cases ha7 : a1 = 7
            · right; exact ⟨ha7, by subst ha7; omega⟩
            · have hlo : -35 ≤ (2 * a1 - 7) * (2 * a2 - 7) := by
                have := Int.mul_nonneg (by omega : 0 ≤ 5 + (2 * a1 - 7)) (by omega : 0 ≤ 7 + (2 * a2 - 7))
                have := Int.mul_nonneg (by omega : 0 ≤ 5 - (2 * a1 - 7)) (by omega : 0 ≤ 7 - (2 * a2 - 7))
                grind
              omega
        have hy_ext : (b1 = 0 ∧ b2 = 7) ∨ (b1 = 7 ∧ b2 = 0) := by
          by_cases hb : b1 = 0
          · left; exact ⟨hb, by subst hb; omega⟩
          · by_cases hb7 : b1 = 7
            · right; exact ⟨hb7, by subst hb7; omega⟩
            · have hlo : -35 ≤ (2 * b1 - 7) * (2 * b2 - 7) := by
                have := Int.mul_nonneg (by omega : 0 ≤ 5 + (2 * b1 - 7)) (by omega : 0 ≤ 7 + (2 * b2 - 7))
                have := Int.mul_nonneg (by omega : 0 ≤ 5 - (2 * b1 - 7)) (by omega : 0 ≤ 7 - (2 * b2 - 7))
                grind
              omega
        rcases hx_ext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy_ext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ⟨rfl, rfl⟩ h1
        · right; right; right; exact ⟨rfl, rfl, rfl, rfl⟩
        · right; right; left; exact ⟨rfl, rfl, rfl, rfl⟩
        · exact absurd ⟨rfl, rfl⟩ h2
      · intro h
        rcases h with ⟨h0, h0', _⟩ | ⟨h0, h0', _⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact absurd ⟨h0, h0'⟩ h1
        · exact absurd ⟨h0, h0'⟩ h2
        · decide
        · decide
  · -- ettHullColor3 < 3
    unfold ettHullColor3
    split
    · omega
    · split <;> omega
  · -- Same color => 14 <= dot4 u v
    intro hce
    unfold ettHullColor3 at hce
    by_cases h1 : a1 = 0 ∧ b1 = 0 <;> by_cases h2 : a2 = 0 ∧ b2 = 0
    · rw [hu_zero h1, hv_zero h2]; decide
    · rw [ite_eq_left h1, ite_eq_right h2] at hce; split at hce <;> omega
    · rw [ite_eq_right h1, ite_eq_left h2] at hce; split at hce <;> omega
    · rw [ite_eq_right h1, ite_eq_right h2] at hce
      rw [hu_pos h1, hv_pos h2]; unfold dot4; dsimp
      by_cases hl1 : b1 < a1 <;> by_cases hl2 : b2 < a2
      · have hbd := ettHullColor1_dot_ge_28 (2 * a1 - 7) (2 * b1 - 7) (2 * a2 - 7) (2 * b2 - 7)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · rw [ite_eq_left hl1, ite_eq_right hl2] at hce; omega
      · rw [ite_eq_right hl1, ite_eq_left hl2] at hce; omega
      · have hbd := ettHullColor2_dot_ge_14 (2 * a1 - 7) (2 * b1 - 7) (2 * a2 - 7) (2 * b2 - 7)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
  · -- Color 1 => 28 <= dot4 u v
    intro ⟨hc1, hc2⟩
    unfold ettHullColor3 at hc1 hc2
    have h1 : ¬(a1 = 0 ∧ b1 = 0) := by intro hz; rw [ite_eq_left hz] at hc1; omega
    have h2 : ¬(a2 = 0 ∧ b2 = 0) := by intro hz; rw [ite_eq_left hz] at hc2; omega
    have hl1 : b1 < a1 := by rw [ite_eq_right h1] at hc1; split at hc1 <;> omega
    have hl2 : b2 < a2 := by rw [ite_eq_right h2] at hc2; split at hc2 <;> omega
    rw [hu_pos h1, hv_pos h2]; unfold dot4; dsimp
    have hbd := ettHullColor1_dot_ge_28 (2 * a1 - 7) (2 * b1 - 7) (2 * a2 - 7) (2 * b2 - 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

#print axioms two_sheet_veronese_mixed_parity_qr_universal_two_cover
#print axioms ett_hull_9d_sixty_four_histories_and_borsuk_three
