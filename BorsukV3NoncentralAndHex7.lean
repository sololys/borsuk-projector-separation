import BorsukKappa3ClosureAndAsymmetric220

/-
  BorsukV3NoncentralAndHex7.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending BorsukProjectorSeparation
  to v3.0 across parity projection Q(u) and noncentral affine sections Y_{H,c}:
    1. a2_hex7_voronoi_vertices_and_width: exact 6-vertex Eisenstein A_2
       hexagon H_0 = {|4x+5y|<=7, |x-4y|<=7, |5x+y|<=7} on [0,7)^2 with
       max(2|x|, 2|y|, 2|x+y|) = 10/3 < 7/2 (so cos >= sin^2(pi/42) > 0),
       proving b(Y_{D_1}) <= 7 (and b(Y_{D_1,c}) <= 7 uniformly for |c| <= 1).
    2. octant8_brick_universal_kappa_lt_sqrt2: universal integer proof of
       the 8 root-free (1, 3) mod 8 Clifford octant-bricks for ALL u, v in Z^4
       on q*(u0^2+u1^2) = p*(u2^2+u3^2) with 0 < q <= p and 99*p < 140*q
       (covering all 1 <= kappa <= 7/5 < sqrt(2) and all |c| < 41/239).
    3. pythagorean_20_21_29_kappa_ge_7_5_bounds: universal integer certificate
       that the generalized 2-cap + 6-sector cover with Pythagorean slope
       (20, 21, 29) and polar cut 25*s_u^2 > 14*||u||^2 holds for ALL rational
       kappa = p/q >= 7/5 (overlapping theorem 2 at kappa = 7/5, closing
       b(Y_{D_kappa}) <= 8 for ALL kappa >= 1).
    4. asymmetric_220_subcase3_universal_polar_and_belt: universal integer
       proof for all non-traceless (2,2,0) cones alpha*u0^2 + u1^2 =
       u2^2 + delta*u3^2 with alpha^2 >= 2, delta >= 2, alpha < delta under
       polar cut 5*s_u^2 > 3*||u||^2 (completing universal b(Y_{H,c}) <= 9).
    5. noncentral_k4_obstruction_and_yd1_c_3_4_part: universal proof that
       tr(H)=0 forces c=0 for K_4, K_3 requires 3*|c| <= 1 on D_1 (witnessed
       at c=1/3), 3-part 60-deg Z[sqrt(3)] cover closes b(Y_{D1,c}) = 3 for
       all |c| > 1/3, and 4-part root-free cover holds for |c| >= 3/17.
    6. yd1_c_5_6_part_bounds_and_great_circle_norm: universal circle embedding
       gamma(t) inside Y_{D1,c} plus exact 6-part (|c| >= 1/13, Z[sqrt(3)])
       and 5-part (|c| >= 1/9, Z[phi]) integer thresholds.

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- Init-only integer helpers
-- ===========================================================================

private theorem sq_nonneg_v3 (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem abs_bounds_sq_v3 (a b : Int) (ha : 0 ≤ a) (hsq : b * b ≤ a * a) :
    0 ≤ a + b ∧ 0 ≤ a - b := by
  have hdiff : 0 ≤ (a + b) * (a - b) := by
    have : (a + b) * (a - b) = a * a - b * b := by grind
    omega
  constructor
  · rcases Int.le_total 0 (a + b) with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hpos : 0 < a - b := by omega
        have := Int.mul_neg_of_neg_of_pos hlt hpos; omega
      · omega
  · rcases Int.le_total 0 (a - b) with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hpos : 0 < a + b := by omega
        have := Int.mul_neg_of_pos_of_neg hpos hlt; omega
      · omega

private theorem abs_sq_ge_diff_v3 (U V A B N : Int)
    (hU : 0 ≤ U) (_hV : 0 ≤ V) (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hUN : A * A * N ≤ U * U) (hVN : V * V ≤ B * B * N) :
    (A - B) * (A - B) * N ≤ (U - V) * (U - V) := by
  have hBV_sq : (A * V) * (A * V) ≤ (B * U) * (B * U) := by
    have h1 : (A * V) * (A * V) = (A * A) * (V * V) := by grind
    have h2 : (B * U) * (B * U) = (B * B) * (U * U) := by grind
    have h3 : (A * A) * (V * V) ≤ (A * A) * (B * B * N) :=
      Int.mul_le_mul_of_nonneg_left hVN (sq_nonneg_v3 A)
    have h4 : (B * B) * (A * A * N) ≤ (B * B) * (U * U) :=
      Int.mul_le_mul_of_nonneg_left hUN (sq_nonneg_v3 B)
    have h5 : (A * A) * (B * B * N) = (B * B) * (A * A * N) := by grind
    omega
  have hAV_le_BU : A * V ≤ B * U := by
    have hBU : 0 ≤ B * U := Int.mul_nonneg hB hU
    have hb := abs_bounds_sq_v3 (B * U) (A * V) hBU hBV_sq
    omega
  have hlin : (A - B) * U ≤ A * (U - V) := by grind
  have hABU : 0 ≤ (A - B) * U := Int.mul_nonneg (by omega) hU
  have hsq : ((A - B) * U) * ((A - B) * U) ≤ (A * (U - V)) * (A * (U - V)) :=
    Int.mul_le_mul hlin hlin hABU (by omega)
  have hA2 : 0 < A * A := Int.mul_pos hA hA
  have hdiff : 0 ≤ (A * A) * ((U - V) * (U - V) - (A - B) * (A - B) * N) := by
    have hmul : (A - B) * (A - B) * (A * A * N) ≤ (A - B) * (A - B) * (U * U) :=
      Int.mul_le_mul_of_nonneg_left hUN (sq_nonneg_v3 (A - B))
    grind
  rcases Int.le_total 0 ((U - V) * (U - V) - (A - B) * (A - B) * N) with hge | hle
  · omega
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · have := Int.mul_neg_of_pos_of_neg hA2 hlt; omega
    · omega

private theorem abs_diff_bound_v3 (X Y : Int) :
    ((if 0 ≤ X then X else -X) - (if 0 ≤ Y then Y else -Y)) *
      ((if 0 ≤ X then X else -X) - (if 0 ≤ Y then Y else -Y)) ≤
    (X - Y) * (X - Y) := by
  by_cases hx : 0 ≤ X <;> by_cases hy : 0 ≤ Y
  · simp [hx, hy]
  · simp [hx, hy]; have : 0 ≤ 4 * X * (-Y) := (Int.mul_nonneg (by omega) (by omega)); grind
  · simp [hx, hy]; have : 0 ≤ 4 * (-X) * Y := Int.mul_nonneg (by omega) (by omega); grind
  · simp [hx, hy]; grind

-- ===========================================================================
-- 1. Eisenstein A_2 Voronoi 7-Hexagon Cover on [0, 7)^2 (b(Y_{D_1}) <= 7)
-- ===========================================================================

def a2Norm (x y : Int) : Int := x * x + x * y + y * y

def iabs3 (x : Int) : Int := if 0 ≤ x then x else -x

def a2HexVertsScaled3 : List (Int × Int) :=
  [(-4, -1), (1, -5), (5, -4), (4, 1), (-1, 5), (-5, 4)]

def a2HexDirs : List (Int × Int) :=
  [(1, 2), (2, -3), (3, -1)]

private theorem a2_rem_box (M rX rY : Int)
    (hM : 0 < M) (hrX0 : 0 ≤ rX) (hrXM : rX < M) (hrY0 : 0 ≤ rY) (hrYM : rY < M) :
    ∃ ox oy : Int,
      (if 0 ≤ 2 * (rX - M * ox) - (rY - M * oy) then 2 * (rX - M * ox) - (rY - M * oy)
        else -(2 * (rX - M * ox) - (rY - M * oy))) ≤ M ∧
      (if 0 ≤ 2 * (rY - M * oy) - (rX - M * ox) then 2 * (rY - M * oy) - (rX - M * ox)
        else -(2 * (rY - M * oy) - (rX - M * ox))) ≤ M ∧
      (if 0 ≤ (rX - M * ox) + (rY - M * oy) then (rX - M * ox) + (rY - M * oy)
        else -((rX - M * ox) + (rY - M * oy))) ≤ M := by
  by_cases h1 : rX + rY ≤ M ∧ 2 * rX ≤ M + rY ∧ 2 * rY ≤ M + rX
  · refine ⟨0, 0, ?_⟩
    simp only [Int.mul_zero, Int.sub_zero]
    refine ⟨?_, ?_, ?_⟩ <;> (split <;> omega)
  · by_cases h2 : M ≤ rX + rY ∧ rX ≤ 2 * rY ∧ rY ≤ 2 * rX
    · refine ⟨1, 1, ?_⟩
      have hm : M * 1 = M := Int.mul_one M
      rw [hm]
      refine ⟨?_, ?_, ?_⟩ <;> (split <;> omega)
    · by_cases h3 : M + rY < 2 * rX
      · refine ⟨1, 0, ?_⟩
        have hm1 : M * 1 = M := Int.mul_one M
        have hm0 : M * 0 = 0 := Int.mul_zero M
        rw [hm1, hm0, Int.sub_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (split <;> omega)
      · refine ⟨0, 1, ?_⟩
        have hm1 : M * 1 = M := Int.mul_one M
        have hm0 : M * 0 = 0 := Int.mul_zero M
        rw [hm1, hm0, Int.sub_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (split <;> omega)

theorem a2_hex7_voronoi_vertices_and_width :
    (a2HexDirs.all fun (vx, vy) => a2Norm vx vy == 7) = true ∧
    (a2HexVertsScaled3.all fun (x3, y3) =>
      iabs3 (4 * x3 + 5 * y3) ≤ 21 &&
      iabs3 (x3 - 4 * y3) ≤ 21 &&
      iabs3 (5 * x3 + y3) ≤ 21 &&
      iabs3 (2 * x3) < 21 && iabs3 (2 * y3) < 21 && iabs3 (2 * (x3 + y3)) < 21 &&
      iabs3 (2 * x3) ≤ 10 && iabs3 (2 * y3) ≤ 10 && iabs3 (2 * (x3 + y3)) ≤ 10) = true ∧
    (∀ x y : Int,
      iabs3 (4 * x + 5 * y) ≤ 7 → iabs3 (x - 4 * y) ≤ 7 → iabs3 (5 * x + y) ≤ 7 →
      a2Norm x y ≤ a2Norm (x - 1) (y - 2) ∧
      a2Norm x y ≤ a2Norm (x - 2) (y + 3) ∧
      a2Norm x y ≤ a2Norm (x - 3) (y + 1)) ∧
    (∀ S px py : Int, 0 < S →
      ∃ k l : Int,
        let dx := px - S * (k + 2 * l)
        let dy := py - S * (2 * k - 3 * l)
        iabs3 (4 * dx + 5 * dy) ≤ 7 * S ∧
        iabs3 (dx - 4 * dy) ≤ 7 * S ∧
        iabs3 (5 * dx + dy) ≤ 7 * S) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x y h1 h2 h3
    unfold iabs3 at h1 h2 h3
    have hid1 : a2Norm (x - 1) (y - 2) - a2Norm x y = 7 - (4 * x + 5 * y) := by unfold a2Norm; grind
    have hid2 : a2Norm (x - 2) (y + 3) - a2Norm x y = 7 - (x - 4 * y) := by unfold a2Norm; grind
    have hid3 : a2Norm (x - 3) (y + 1) - a2Norm x y = 7 - (5 * x + y) := by unfold a2Norm; grind
    refine ⟨?_, ?_, ?_⟩
    · split at h1 <;> omega
    · split at h2 <;> omega
    · split at h3 <;> omega
  · intro S px py hS
    let M : Int := 7 * S
    have hM_pos : 0 < M := by dsimp [M]; omega
    let X : Int := 3 * px + 2 * py
    let Y : Int := 2 * px - py
    let qX : Int := X / M
    let rX : Int := X % M
    let qY : Int := Y / M
    let rY : Int := Y % M
    have hX_id : M * qX + rX = X := Int.mul_ediv_add_emod X M
    have hY_id : M * qY + rY = Y := Int.mul_ediv_add_emod Y M
    have hrX_nn : 0 ≤ rX := Int.emod_nonneg X (by omega)
    have hrX_lt : rX < M := Int.emod_lt_of_pos X hM_pos
    have hrY_nn : 0 ≤ rY := Int.emod_nonneg Y (by omega)
    have hrY_lt : rY < M := Int.emod_lt_of_pos Y hM_pos
    have hcoords : ∀ ox oy : Int,
        let dx := px - S * ((qX + ox) + 2 * (qY + oy))
        let dy := py - S * (2 * (qX + ox) - 3 * (qY + oy))
        4 * dx + 5 * dy = 2 * (rX - M * ox) - (rY - M * oy) ∧
        dx - 4 * dy = 2 * (rY - M * oy) - (rX - M * ox) ∧
        5 * dx + dy = (rX - M * ox) + (rY - M * oy) := by
      intro ox oy
      dsimp only
      have hX_def : 3 * px + 2 * py = 7 * S * qX + rX := by dsimp [X, M] at hX_id; omega
      have hY_def : 2 * px - py = 7 * S * qY + rY := by dsimp [Y, M] at hY_id; omega
      have h7px : 7 * px = X + 2 * Y := by dsimp [X, Y]; omega
      have h7py : 7 * py = 2 * X - 3 * Y := by dsimp [X, Y]; omega
      have hdx_scale : 7 * (px - S * ((qX + ox) + 2 * (qY + oy))) =
          (rX - M * ox) + 2 * (rY - M * oy) := by
        have hx : X = M * qX + rX := hX_id.symm
        have hy : Y = M * qY + rY := hY_id.symm
        dsimp [M] at *; grind
      have hdy_scale : 7 * (py - S * (2 * (qX + ox) - 3 * (qY + oy))) =
          2 * (rX - M * ox) - 3 * (rY - M * oy) := by
        have hx : X = M * qX + rX := hX_id.symm
        have hy : Y = M * qY + rY := hY_id.symm
        dsimp [M] at *; grind
      refine ⟨?_, ?_, ?_⟩
      · have h7 : 7 * (4 * (px - S * ((qX + ox) + 2 * (qY + oy))) +
            5 * (py - S * (2 * (qX + ox) - 3 * (qY + oy)))) =
            7 * (2 * (rX - M * ox) - (rY - M * oy)) := by grind
        omega
      · have h7 : 7 * ((px - S * ((qX + ox) + 2 * (qY + oy))) -
            4 * (py - S * (2 * (qX + ox) - 3 * (qY + oy)))) =
            7 * (2 * (rY - M * oy) - (rX - M * ox)) := by grind
        omega
      · have h7 : 7 * (5 * (px - S * ((qX + ox) + 2 * (qY + oy))) +
            (py - S * (2 * (qX + ox) - 3 * (qY + oy)))) =
            7 * ((rX - M * ox) + (rY - M * oy)) := by grind
        omega
    rcases a2_rem_box M rX rY hM_pos hrX_nn hrX_lt hrY_nn hrY_lt with ⟨ox, oy, ha, hb, hc⟩
    refine ⟨qX + ox, qY + oy, ?_⟩
    rcases hcoords ox oy with ⟨hc1, hc2, hc3⟩
    unfold iabs3
    dsimp only
    rw [hc1, hc2, hc3]
    exact ⟨ha, hb, hc⟩

-- ===========================================================================
-- 2. Root-free 8-brick (1,3) mod 8 cover for 1 <= kappa <= 7/5 (< sqrt(2))
-- ===========================================================================

def octant8 (p : Vec2Z) : Nat :=
  if 0 < p.x ∧ 0 ≤ p.y then (if p.y < p.x then 0 else 1)
  else if p.x ≤ 0 ∧ 0 < p.y then (if -p.x < p.y then 2 else 3)
  else if p.x < 0 ∧ p.y ≤ 0 then (if p.x < p.y then 4 else 5)
  else (if p.x < -p.y then 6 else 7)

def rotNeg45Step (p : Vec2Z) : Vec2Z :=
  ⟨p.x + p.y, p.y - p.x⟩

def rotNeg45Pow : Nat → Vec2Z → Vec2Z
  | 0, p => p
  | n + 1, p => rotNeg45Pow n (rotNeg45Step p)

def inBrick8 (j op om : Nat) : Bool :=
  (op == j || op == (j + 1) % 8 || op == (j + 2) % 8) &&
  (om == (3 * j) % 8 || om == (3 * j + 1) % 8 || om == (3 * j + 2) % 8)

def brick8Id (op om : Nat) : Nat :=
  match (List.range 8).find? (fun j => inBrick8 j op om) with
  | some j => j
  | none => 0

def brick8Color (u : Vec4Z) : Nat :=
  brick8Id (octant8 (zetaPlus u)) (octant8 (zetaMinus u))

theorem brick8_covers_all_64_octants :
    ((List.range 8).all fun op =>
      (List.range 8).all fun om =>
        inBrick8 (brick8Id op om) op om) = true := by
  decide

private theorem sq_lt_of_lt_v3 (x y : Int) (hx : 0 ≤ x) (hxy : x < y) : x * x < y * y := by
  have h1 : y * y - x * x = (y - x) * (y + x) := by grind
  have h2 : 0 < (y - x) * (y + x) := Int.mul_pos (by omega) (by omega)
  omega

private theorem sq_le_imp_le_v3 (a b : Int) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a * a ≤ b * b) : a ≤ b := by
  rcases Int.le_total a b with h | h
  · exact h
  · rcases Int.lt_or_eq_of_le h with hlt | heq
    · have := sq_lt_of_lt_v3 b a hb hlt; omega
    · omega

private theorem sq_lt_imp_lt_v3 (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a * a < b * b) : a < b := by
  by_cases h : a < b
  · exact h
  · have := Int.mul_le_mul (by omega : b ≤ a) (by omega : b ≤ a) hb (by omega); omega

private theorem le_of_mul_pos_left_v3 (k x y : Int) (hk : 0 < k) (h : k * x ≤ k * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hkpos : 0 < k * (x - y) := Int.mul_pos hk (by omega)
    have hid : k * (x - y) = k * x - k * y := by grind
    omega

private theorem lt_of_mul_pos_left_v3 (k x y : Int) (hk : 0 < k) (h : k * x < k * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · exfalso
    have hkneg : 0 ≤ k * (x - y) := Int.mul_nonneg (by omega) (by omega)
    have hid : k * (x - y) = k * x - k * y := by grind
    omega

private theorem mul_pos_of_pos_of_neg_v3 {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h1 := Int.mul_pos ha (by omega : 0 < -b)
  have h2 : a * (-b) = -(a * b) := by grind
  omega

private theorem mul_pair_assoc_v3 (p q s : Int) : (p * q) * (p * s) = p * p * (q * s) := by grind

private theorem bool_ne_true_of_eq_false {b : Bool} (h : b = false) : ¬(b = true) := by
  rw [h]; exact Bool.false_ne_true

private theorem sq_eq_zero_v3 (x : Int) (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · exfalso
    by_cases hgt : 0 < x
    · have := Int.mul_pos hgt hgt; omega
    · have := Int.mul_pos_of_neg_of_neg (by omega : x < 0) (by omega : x < 0); omega

private theorem wedge135_cos_bound (p q : Vec2Z)
    (hpy : 0 ≤ p.y) (hpxy : 0 ≤ p.x + p.y)
    (hqy : 0 ≤ q.y) (hqxy : 0 ≤ q.x + q.y) :
    0 ≤ dot2 p q ∨ 2 * (dot2 p q * dot2 p q) ≤ norm2 p * norm2 q := by
  by_cases hpos : 0 ≤ dot2 p q
  · exact Or.inl hpos
  · right
    have hneg : dot2 p q < 0 := by omega
    by_cases hpx : 0 ≤ p.x
    · by_cases hqx : 0 ≤ q.x
      · unfold dot2 at hneg
        have : 0 ≤ p.x * q.x := Int.mul_nonneg hpx hqx
        have : 0 ≤ p.y * q.y := Int.mul_nonneg hpy hqy
        omega
      · let a : Int := -q.x
        have ha : 0 < a := by dsimp [a]; omega
        have hqy_ge_a : a ≤ q.y := by dsimp [a]; omega
        have hdot_lt : q.y * p.y < a * p.x := by unfold dot2 at hneg; dsimp [a]; grind
        have hp_gt : p.y ≤ p.x := by
          have h1 : a * p.y ≤ q.y * p.y := Int.mul_le_mul_of_nonneg_right hqy_ge_a hpy
          have h2 : 0 < a * (p.x - p.y) := by
            have : a * (p.x - p.y) = a * p.x - a * p.y := by grind
            omega
          have hp_lt := lt_of_mul_pos_left_v3 a p.y p.x ha (by omega)
          omega
        have hident :
            norm2 p * norm2 q - 2 * (dot2 p q * dot2 p q) =
              (q.y * q.y - a * a) * (p.x * p.x - p.y * p.y) + 4 * a * q.y * p.x * p.y := by
          unfold norm2 dot2; dsimp [a]; grind
        have hqdiff : 0 ≤ q.y * q.y - a * a := by
          have hid : q.y * q.y - a * a = (q.y - a) * (q.y + a) := by grind
          have := Int.mul_nonneg (by omega : 0 ≤ q.y - a) (by omega : 0 ≤ q.y + a)
          omega
        have hpdiff : 0 ≤ p.x * p.x - p.y * p.y := by
          have hid : p.x * p.x - p.y * p.y = (p.x - p.y) * (p.x + p.y) := by grind
          have := Int.mul_nonneg (by omega : 0 ≤ p.x - p.y) (by omega : 0 ≤ p.x + p.y)
          omega
        have ht1 : 0 ≤ (q.y * q.y - a * a) * (p.x * p.x - p.y * p.y) :=
          Int.mul_nonneg hqdiff hpdiff
        have ht2 : 0 ≤ 4 * a * q.y * p.x * p.y :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hqy) hpx) hpy
        omega
    · by_cases hqx : 0 ≤ q.x
      · let a : Int := -p.x
        have ha : 0 < a := by dsimp [a]; omega
        have hpy_ge_a : a ≤ p.y := by dsimp [a]; omega
        have hdot_lt : p.y * q.y < a * q.x := by unfold dot2 at hneg; dsimp [a]; grind
        have hq_gt : q.y ≤ q.x := by
          have h1 : a * q.y ≤ p.y * q.y := Int.mul_le_mul_of_nonneg_right hpy_ge_a hqy
          have h2 := lt_of_mul_pos_left_v3 a q.y q.x ha (by omega)
          omega
        have hident :
            norm2 p * norm2 q - 2 * (dot2 p q * dot2 p q) =
              (p.y * p.y - a * a) * (q.x * q.x - q.y * q.y) + 4 * a * p.y * q.x * q.y := by
          unfold norm2 dot2; dsimp [a]; grind
        have hpdiff : 0 ≤ p.y * p.y - a * a := by
          have hid : p.y * p.y - a * a = (p.y - a) * (p.y + a) := by grind
          have := Int.mul_nonneg (by omega : 0 ≤ p.y - a) (by omega : 0 ≤ p.y + a)
          omega
        have hqdiff : 0 ≤ q.x * q.x - q.y * q.y := by
          have hid : q.x * q.x - q.y * q.y = (q.x - q.y) * (q.x + q.y) := by grind
          have := Int.mul_nonneg (by omega : 0 ≤ q.x - q.y) (by omega : 0 ≤ q.x + q.y)
          omega
        have ht1 : 0 ≤ (p.y * p.y - a * a) * (q.x * q.x - q.y * q.y) :=
          Int.mul_nonneg hpdiff hqdiff
        have ht2 : 0 ≤ 4 * a * p.y * q.x * q.y :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hpy) hqx) hqy
        omega
      · unfold dot2 at hneg
        have : 0 < p.x * q.x := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        have : 0 ≤ p.y * q.y := Int.mul_nonneg hpy hqy
        omega

private theorem rotNeg45Step_preserves_ratio (p q : Vec2Z) :
    dot2 (rotNeg45Step p) (rotNeg45Step q) = 2 * dot2 p q ∧
    norm2 (rotNeg45Step p) = 2 * norm2 p := by
  unfold dot2 norm2 rotNeg45Step
  grind

private theorem rotNeg45Pow_preserves_cos (n : Nat) (p q : Vec2Z) :
    (0 ≤ dot2 (rotNeg45Pow n p) (rotNeg45Pow n q) ∨
      2 * (dot2 (rotNeg45Pow n p) (rotNeg45Pow n q) * dot2 (rotNeg45Pow n p) (rotNeg45Pow n q)) ≤
      norm2 (rotNeg45Pow n p) * norm2 (rotNeg45Pow n q)) →
    (0 ≤ dot2 p q ∨ 2 * (dot2 p q * dot2 p q) ≤ norm2 p * norm2 q) := by
  induction n generalizing p q with
  | zero => intro h; exact h
  | succ k ih =>
    intro h
    have hstep := ih (rotNeg45Step p) (rotNeg45Step q) h
    have hp := rotNeg45Step_preserves_ratio p q
    have hq := rotNeg45Step_preserves_ratio q p
    cases hstep with
    | inl hpos => left; omega
    | inr hsq =>
      right
      rw [hp.1, hp.2, hq.2] at hsq
      have h4 : 4 * (2 * (dot2 p q * dot2 p q)) ≤ 4 * (norm2 p * norm2 q) := by grind
      exact le_of_mul_pos_left_v3 4 _ _ (by omega) h4

private theorem octant8_lt_eight (p : Vec2Z) : octant8 p < 8 := by
  unfold octant8
  by_cases h01 : 0 < p.x ∧ 0 ≤ p.y
  · rw [ite_eq_left h01]; split <;> omega
  · rw [ite_eq_right h01]
    by_cases h23 : p.x ≤ 0 ∧ 0 < p.y
    · rw [ite_eq_left h23]; split <;> omega
    · rw [ite_eq_right h23]
      by_cases h45 : p.x < 0 ∧ p.y ≤ 0
      · rw [ite_eq_left h45]; split <;> omega
      · rw [ite_eq_right h45]; split <;> omega

private theorem octant8_rot_step (p : Vec2Z) (h : p.x ≠ 0 ∨ p.y ≠ 0) :
    octant8 (rotNeg45Step p) = (octant8 p + 7) % 8 := by
  unfold octant8 rotNeg45Step
  dsimp only
  by_cases h01 : 0 < p.x ∧ 0 ≤ p.y
  · by_cases h0 : p.y < p.x
    · rw [ite_eq_left h01, ite_eq_left h0]
      have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
      have hnot2 : ¬(p.x + p.y ≤ 0 ∧ 0 < p.y - p.x) := by omega
      have hnot3 : ¬(p.x + p.y < 0 ∧ p.y - p.x ≤ 0) := by omega
      have h7 : ¬(p.x + p.y < -(p.y - p.x)) := by omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_right h7]
    · rw [ite_eq_left h01, ite_eq_right h0]
      have ha : 0 < p.x + p.y ∧ 0 ≤ p.y - p.x := by omega
      have hb : p.y - p.x < p.x + p.y := by omega
      rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right h01]
    by_cases h23 : p.x ≤ 0 ∧ 0 < p.y
    · by_cases h2 : -p.x < p.y
      · rw [ite_eq_left h23, ite_eq_left h2]
        have ha : 0 < p.x + p.y ∧ 0 ≤ p.y - p.x := by omega
        have hb : ¬(p.y - p.x < p.x + p.y) := by omega
        rw [ite_eq_left ha, ite_eq_right hb]
      · rw [ite_eq_left h23, ite_eq_right h2]
        have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
        have ha : p.x + p.y ≤ 0 ∧ 0 < p.y - p.x := by omega
        have hb : -(p.x + p.y) < p.y - p.x := by omega
        rw [ite_eq_right hnot1, ite_eq_left ha, ite_eq_left hb]
    · rw [ite_eq_right h23]
      by_cases h45 : p.x < 0 ∧ p.y ≤ 0
      · by_cases h4 : p.x < p.y
        · rw [ite_eq_left h45, ite_eq_left h4]
          have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
          have ha : p.x + p.y ≤ 0 ∧ 0 < p.y - p.x := by omega
          have hb : ¬(-(p.x + p.y) < p.y - p.x) := by omega
          rw [ite_eq_right hnot1, ite_eq_left ha, ite_eq_right hb]
        · rw [ite_eq_left h45, ite_eq_right h4]
          have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
          have hnot2 : ¬(p.x + p.y ≤ 0 ∧ 0 < p.y - p.x) := by omega
          have ha : p.x + p.y < 0 ∧ p.y - p.x ≤ 0 := by omega
          have hb : p.x + p.y < p.y - p.x := by omega
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left ha, ite_eq_left hb]
      · rw [ite_eq_right h45]
        have hz67 : 0 ≤ p.x ∧ p.y < 0 := by rcases h with hx | hy <;> omega
        by_cases h6 : p.x < -p.y
        · rw [ite_eq_left h6]
          have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
          have hnot2 : ¬(p.x + p.y ≤ 0 ∧ 0 < p.y - p.x) := by omega
          have ha : p.x + p.y < 0 ∧ p.y - p.x ≤ 0 := by omega
          have hb : ¬(p.x + p.y < p.y - p.x) := by omega
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left ha, ite_eq_right hb]
        · rw [ite_eq_right h6]
          have hnot1 : ¬(0 < p.x + p.y ∧ 0 ≤ p.y - p.x) := by omega
          have hnot2 : ¬(p.x + p.y ≤ 0 ∧ 0 < p.y - p.x) := by omega
          have hnot3 : ¬(p.x + p.y < 0 ∧ p.y - p.x ≤ 0) := by omega
          have h6' : p.x + p.y < -(p.y - p.x) := by omega
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_left h6']

private theorem octant8_wedge135_cos_bound (j : Nat) (_hj : j < 8) (p q : Vec2Z)
    (hp0 : p.x ≠ 0 ∨ p.y ≠ 0) (hq0 : q.x ≠ 0 ∨ q.y ≠ 0)
    (hp : octant8 p = j ∨ octant8 p = (j + 1) % 8 ∨ octant8 p = (j + 2) % 8)
    (hq : octant8 q = j ∨ octant8 q = (j + 1) % 8 ∨ octant8 q = (j + 2) % 8) :
    0 ≤ dot2 p q ∨ 2 * (dot2 p q * dot2 p q) ≤ norm2 p * norm2 q := by
  have rot_in_012 : ∀ r : Vec2Z, (r.x ≠ 0 ∨ r.y ≠ 0) →
      (octant8 r = j ∨ octant8 r = (j + 1) % 8 ∨ octant8 r = (j + 2) % 8) →
      0 ≤ (rotNeg45Pow j r).y ∧ 0 ≤ (rotNeg45Pow j r).x + (rotNeg45Pow j r).y := by
    intro r hr0 hr
    have step_oct : ∀ (m : Nat) (z : Vec2Z), (z.x ≠ 0 ∨ z.y ≠ 0) →
        octant8 (rotNeg45Pow m z) = (octant8 z + 7 * m) % 8 ∧
        ((rotNeg45Pow m z).x ≠ 0 ∨ (rotNeg45Pow m z).y ≠ 0) := by
      intro m
      induction m with
      | zero =>
        intro z hz
        simp only [rotNeg45Pow, Nat.mul_zero, Nat.add_zero]
        exact ⟨(Nat.mod_eq_of_lt (octant8_lt_eight z)).symm, hz⟩
      | succ k ihk =>
        intro z hz
        have hnz : (rotNeg45Step z).x ≠ 0 ∨ (rotNeg45Step z).y ≠ 0 := by
          unfold rotNeg45Step
          dsimp only at *
          by_cases hxy : z.x + z.y = 0
          · right; intro heq; rcases hz with hzx | hzy <;> omega
          · exact Or.inl hxy
        have hrec := ihk (rotNeg45Step z) hnz
        have hs := octant8_rot_step z hz
        simp only [rotNeg45Pow]
        constructor
        · rw [hrec.1, hs, Nat.mod_add_mod]
          rw [show octant8 z + 7 + 7 * k = octant8 z + 7 * (k + 1) by omega]
        · exact hrec.2
    have hmo := (step_oct j r hr0).1
    have ho : octant8 (rotNeg45Pow j r) = 0 ∨
        octant8 (rotNeg45Pow j r) = 1 ∨
        octant8 (rotNeg45Pow j r) = 2 := by
      rcases hr with hr0' | hr1 | hr2
      · rw [hr0', show j + 7 * j = 8 * j by omega, Nat.mul_mod_right] at hmo
        exact Or.inl hmo
      · rw [hr1, Nat.mod_add_mod, show j + 1 + 7 * j = 8 * j + 1 by omega, Nat.mul_add_mod] at hmo
        exact Or.inr (Or.inl hmo)
      · rw [hr2, Nat.mod_add_mod, show j + 2 + 7 * j = 8 * j + 2 by omega, Nat.mul_add_mod] at hmo
        exact Or.inr (Or.inr hmo)
    have hdef : ∀ w : Vec2Z, (octant8 w = 0 ∨ octant8 w = 1 ∨ octant8 w = 2) →
        0 ≤ w.y ∧ 0 ≤ w.x + w.y := by
      intro w hw
      unfold octant8 at hw
      by_cases h01 : 0 < w.x ∧ 0 ≤ w.y
      · omega
      · rw [ite_eq_right h01] at hw
        by_cases h23 : w.x ≤ 0 ∧ 0 < w.y
        · by_cases h2 : -w.x < w.y
          · rw [ite_eq_left h23, ite_eq_left h2] at hw; omega
          · rw [ite_eq_left h23, ite_eq_right h2] at hw; omega
        · rw [ite_eq_right h23] at hw
          by_cases h45 : w.x < 0 ∧ w.y ≤ 0
          · rw [ite_eq_left h45] at hw; split at hw <;> omega
          · rw [ite_eq_right h45] at hw; split at hw <;> omega
    exact hdef (rotNeg45Pow j r) ho
  have hpr := rot_in_012 p hp0 hp
  have hqr := rot_in_012 q hq0 hq
  exact rotNeg45Pow_preserves_cos j p q (wedge135_cos_bound _ _ hpr.1 hpr.2 hqr.1 hqr.2)





private theorem brick8Id_spec (op om : Nat) (hop : op < 8) (hom : om < 8) :
    brick8Id op om < 8 ∧ inBrick8 (brick8Id op om) op om = true := by
  have hcov : ((List.range 8).all fun a =>
      (List.range 8).all fun b =>
        decide (brick8Id a b < 8) && inBrick8 (brick8Id a b) a b) = true := by
    decide
  rw [List.all_eq_true] at hcov
  have h1 := hcov op (List.mem_range.mpr hop)
  rw [List.all_eq_true] at h1
  have h2 := h1 om (List.mem_range.mpr hom)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

private theorem zeta_neg4_eq (u : Vec4Z) :
    zetaPlus (neg4 u) = zetaPlus u ∧ zetaMinus (neg4 u) = zetaMinus u := by
  unfold zetaPlus zetaMinus neg4
  constructor <;> (congr 1 <;> grind)

theorem brick8Color_lt_eight (u : Vec4Z) : brick8Color u < 8 := by
  unfold brick8Color
  exact (brick8Id_spec _ _ (octant8_lt_eight _) (octant8_lt_eight _)).1

theorem brick8Color_neg (u : Vec4Z) : brick8Color (neg4 u) = brick8Color u := by
  unfold brick8Color
  rw [(zeta_neg4_eq u).1, (zeta_neg4_eq u).2]

private theorem wedge135_factor_lower (p q N2 Z : Int)
    (hp : 0 < p) (hq : 0 < q) (hN2 : 0 ≤ N2)
    (hBound : 0 ≤ Z ∨ 2 * (q * Z) * (q * Z) ≤ (p * N2) * (p * N2)) :
    41 * (p * N2) ≤ 140 * (p * N2 + q * Z) := by
  let M : Int := p * N2
  let S : Int := p * N2 + q * Z
  have hM : 0 ≤ M := Int.mul_nonneg (by omega) hN2
  cases hBound with
  | inl hZ =>
    have : 0 ≤ q * Z := Int.mul_nonneg (by omega) hZ
    omega
  | inr hsq =>
    rcases Int.le_total 0 (q * Z) with hqZ | hqZn
    · omega
    · have hS : 0 ≤ S := by
        have h1 : (q * Z) * (q * Z) ≤ 2 * (q * Z) * (q * Z) := by
          have := sq_nonneg_v3 (q * Z); grind
        have h2 : 2 * (q * Z) * (q * Z) ≤ M * M := by dsimp [M]; exact hsq
        have hqz_sq : (q * Z) * (q * Z) ≤ M * M := by omega
        have hb := abs_bounds_sq_v3 M (q * Z) hM hqz_sq
        dsimp [S, M]; omega
      apply Classical.byContradiction; intro hlt
      have hlt' : 140 * S < 41 * M := by omega
      have hMS : 99 * M < 140 * (M - S) := by omega
      have hMS_nn : 0 ≤ M - S := by dsimp [M, S]; omega
      have hsq_bad : (99 * M) * (99 * M) < (140 * (M - S)) * (140 * (M - S)) :=
        sq_lt_of_lt_v3 (99 * M) (140 * (M - S)) (by omega) hMS
      have h2 : 2 * ((M - S) * (M - S)) ≤ M * M := by
        have : M - S = -(q * Z) := by dsimp [M, S]; omega
        rw [this]; grind
      have hmul : 39200 * ((M - S) * (M - S)) ≤ 19600 * (M * M) := by omega
      have hbad2 : 19602 * (M * M) < 39200 * ((M - S) * (M - S)) := by grind
      have hnnM2 : 0 ≤ M * M := sq_nonneg_v3 M
      omega

private theorem inBrick8_split (j op om : Nat) (h : inBrick8 j op om = true) :
    (op = j ∨ op = (j + 1) % 8 ∨ op = (j + 2) % 8) ∧
    (om = (3 * j) % 8 ∨ om = ((3 * j) % 8 + 1) % 8 ∨ om = ((3 * j) % 8 + 2) % 8) := by
  unfold inBrick8 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_⟩
  · rcases h.1 with (hp | hp) | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  · rcases h.2 with (hm | hm) | hm
    · exact Or.inl hm
    · right; left; rw [hm, Nat.mod_add_mod]
    · right; right; rw [hm, Nat.mod_add_mod]

private theorem brick8_cos_from_color (u v : Vec4Z)
    (hua_pos : 0 < u.x0 * u.x0 + u.x1 * u.x1)
    (hub_pos : 0 < u.x2 * u.x2 + u.x3 * u.x3)
    (hva_pos : 0 < v.x0 * v.x0 + v.x1 * v.x1)
    (hvb_pos : 0 < v.x2 * v.x2 + v.x3 * v.x3)
    (hcol : brick8Color u = brick8Color v) :
    (0 ≤ dot2 (zetaPlus u) (zetaPlus v) ∨
      2 * (dot2 (zetaPlus u) (zetaPlus v) * dot2 (zetaPlus u) (zetaPlus v)) ≤
        norm2 (zetaPlus u) * norm2 (zetaPlus v)) ∧
    (0 ≤ dot2 (zetaMinus u) (zetaMinus v) ∨
      2 * (dot2 (zetaMinus u) (zetaMinus v) * dot2 (zetaMinus u) (zetaMinus v)) ≤
        norm2 (zetaMinus u) * norm2 (zetaMinus v)) := by
  have hsp_u := brick8Id_spec (octant8 (zetaPlus u)) (octant8 (zetaMinus u))
    (octant8_lt_eight _) (octant8_lt_eight _)
  have hsp_v := brick8Id_spec (octant8 (zetaPlus v)) (octant8 (zetaMinus v))
    (octant8_lt_eight _) (octant8_lt_eight _)
  have hiu := inBrick8_split _ _ _ hsp_u.2
  have hcol' : brick8Id (octant8 (zetaPlus u)) (octant8 (zetaMinus u)) =
      brick8Id (octant8 (zetaPlus v)) (octant8 (zetaMinus v)) := hcol
  have hiv' : inBrick8 (brick8Id (octant8 (zetaPlus u)) (octant8 (zetaMinus u)))
      (octant8 (zetaPlus v)) (octant8 (zetaMinus v)) = true := by
    rw [hcol']; exact hsp_v.2
  have hiv := inBrick8_split _ _ _ hiv'
  have hj_lt : brick8Id (octant8 (zetaPlus u)) (octant8 (zetaMinus u)) < 8 := hsp_u.1
  have hn_zp_u : norm2 (zetaPlus u) = (u.x0 * u.x0 + u.x1 * u.x1) * (u.x2 * u.x2 + u.x3 * u.x3) := by
    unfold norm2 zetaPlus; grind
  have hn_zp_v : norm2 (zetaPlus v) = (v.x0 * v.x0 + v.x1 * v.x1) * (v.x2 * v.x2 + v.x3 * v.x3) := by
    unfold norm2 zetaPlus; grind
  have hn_zm_u : norm2 (zetaMinus u) = (u.x0 * u.x0 + u.x1 * u.x1) * (u.x2 * u.x2 + u.x3 * u.x3) := by
    unfold norm2 zetaMinus; grind
  have hn_zm_v : norm2 (zetaMinus v) = (v.x0 * v.x0 + v.x1 * v.x1) * (v.x2 * v.x2 + v.x3 * v.x3) := by
    unfold norm2 zetaMinus; grind
  have nz_of_norm2_pos : ∀ w : Vec2Z, 0 < norm2 w → w.x ≠ 0 ∨ w.y ≠ 0 := by
    intro w hw; unfold norm2 at hw
    by_cases hx : w.x = 0
    · right; intro hy; rw [hx, hy] at hw; omega
    · exact Or.inl hx
  have hnz_p_u := nz_of_norm2_pos (zetaPlus u) (by rw [hn_zp_u]; exact Int.mul_pos hua_pos hub_pos)
  have hnz_m_u := nz_of_norm2_pos (zetaMinus u) (by rw [hn_zm_u]; exact Int.mul_pos hua_pos hub_pos)
  have hnz_p_v := nz_of_norm2_pos (zetaPlus v) (by rw [hn_zp_v]; exact Int.mul_pos hva_pos hvb_pos)
  have hnz_m_v := nz_of_norm2_pos (zetaMinus v) (by rw [hn_zm_v]; exact Int.mul_pos hva_pos hvb_pos)
  have hcos_p := octant8_wedge135_cos_bound _ hj_lt (zetaPlus u) (zetaPlus v) hnz_p_u hnz_p_v hiu.1 hiv.1
  have hjm_lt : (3 * brick8Id (octant8 (zetaPlus u)) (octant8 (zetaMinus u))) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hcos_m := octant8_wedge135_cos_bound _ hjm_lt (zetaMinus u) (zetaMinus v) hnz_m_u hnz_m_v hiu.2 hiv.2
  exact ⟨hcos_p, hcos_m⟩

private theorem octant8_brick_alg_core_le (p q ua ub va vb A1 A2 B1 B2 Zp Zm : Int)
    (hq : 0 < q) (hp : 0 < p) (hbound : 99 * p < 140 * q)
    (hua_pos : 0 < ua) (hub_pos : 0 < ub) (hva_pos : 0 < va) (hvb_pos : 0 < vb)
    (hub_le : q * ua ≤ p * ub) (hvb_le : q * va ≤ p * vb)
    (hBA : ub * vb ≤ ua * va)
    (hzp_id : Zp = A1 * B1 - A2 * B2) (hzm_id : Zm = A1 * B1 + A2 * B2)
    (hAsq_id : A1 * A1 + A2 * A2 = ua * va) (hBsq_id : B1 * B1 + B2 * B2 = ub * vb)
    (hcos_p : 0 ≤ Zp ∨ 2 * (Zp * Zp) ≤ (ua * ub) * (va * vb))
    (hcos_m : 0 ≤ Zm ∨ 2 * (Zm * Zm) ≤ (ua * ub) * (va * vb)) :
    (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) ≤
      140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) ∧
    A1 + B1 ≠ 0 := by
  let Asq := ua * va
  let Bsq := ub * vb
  have hBsq_pos : 0 < Bsq := Int.mul_pos hub_pos hvb_pos
  have hBA' : Bsq ≤ Asq := hBA
  have hAB_ratio : q * q * Asq ≤ p * p * Bsq := by
    have hqva_nn : 0 ≤ q * va := Int.mul_nonneg (by omega) (by omega)
    have hpub_nn : 0 ≤ p * ub := Int.mul_nonneg (by omega) (by omega)
    have hmul : (q * ua) * (q * va) ≤ (p * ub) * (p * vb) :=
      Int.mul_le_mul hub_le hvb_le hqva_nn hpub_nn
    dsimp [Asq, Bsq]; grind
  have factor_low : ∀ Z : Int,
      (0 ≤ Z ∨ 2 * (Z * Z) ≤ (ua * ub) * (va * vb)) →
      (140 * q - 99 * p) * Bsq ≤ 140 * q * (Bsq + Z) := by
    intro Z hZ
    cases hZ with
    | inl h =>
      have hqz : 0 ≤ q * Z := Int.mul_nonneg (by omega) h
      have hpb : 0 ≤ 99 * p * Bsq := Int.mul_nonneg (by omega) (by omega)
      have hid1 : (140 * q - 99 * p) * Bsq = 140 * q * Bsq - 99 * p * Bsq := by grind
      have hid2 : 140 * q * (Bsq + Z) = 140 * q * Bsq + 140 * (q * Z) := by grind
      omega
    | inr h =>
      have h1 : (ua * ub) * (va * vb) = Asq * Bsq := by dsimp [Asq, Bsq]; grind
      have h2 : q * q * (2 * (Z * Z)) ≤ q * q * (Asq * Bsq) :=
        Int.mul_le_mul_of_nonneg_left (by rw [← h1]; exact h) (sq_nonneg_v3 q)
      have h3 : (q * q * Asq) * Bsq ≤ (p * p * Bsq) * Bsq :=
        Int.mul_le_mul_of_nonneg_right hAB_ratio (by omega)
      have h99 : 2 * ((q * Z) * (q * Z)) ≤ (p * Bsq) * (p * Bsq) := by grind
      have hmul99 : (99 * 99) * (2 * ((q * Z) * (q * Z))) ≤
          (99 * 99) * ((p * Bsq) * (p * Bsq)) :=
        Int.mul_le_mul_of_nonneg_left h99 (by omega)
      have hqz_nn : 0 ≤ (q * Z) * (q * Z) := sq_nonneg_v3 (q * Z)
      have hsq_cmp : (140 * (q * Z)) * (140 * (q * Z)) ≤ (99 * p * Bsq) * (99 * p * Bsq) := by
        have h19600 : 19600 * ((q * Z) * (q * Z)) ≤ 19602 * ((q * Z) * (q * Z)) := by
          have : 0 ≤ 2 * ((q * Z) * (q * Z)) := by omega
          grind
        grind
      have hM_nn : 0 ≤ 99 * p * Bsq := Int.mul_nonneg (by omega) (by omega)
      have hb := abs_bounds_sq_v3 (99 * p * Bsq) (140 * (q * Z)) hM_nn hsq_cmp
      have hqZ : 0 ≤ 99 * p * Bsq + 140 * (q * Z) := hb.1
      grind
  have hp_low : (140 * q - 99 * p) * Bsq ≤ 140 * q * (Bsq + Zp) := factor_low Zp hcos_p
  have hm_low : (140 * q - 99 * p) * Bsq ≤ 140 * q * (Bsq + Zm) := factor_low Zm hcos_m
  have hL_nn : 0 ≤ (140 * q - 99 * p) * Bsq := Int.mul_nonneg (by omega) (by omega)
  have hp_prod : ((140 * q - 99 * p) * Bsq) * ((140 * q - 99 * p) * Bsq) ≤
      (140 * q * (Bsq + Zp)) * (140 * q * (Bsq + Zm)) :=
    Int.mul_le_mul hp_low hm_low hL_nn (by omega)
  have hpoly : (Bsq + Zp) * (Bsq + Zm) =
      Bsq * ((A1 + B1) * (A1 + B1)) + (Bsq - Asq) * (B2 * B2) := by
    dsimp [Asq, Bsq]
    rw [hzp_id, hzm_id, ← hAsq_id, ← hBsq_id]
    grind
  have hrem_nn : 0 ≤ (Asq - Bsq) * (B2 * B2) := Int.mul_nonneg (by omega) (sq_nonneg_v3 B2)
  have hup : (Bsq + Zp) * (Bsq + Zm) ≤ Bsq * ((A1 + B1) * (A1 + B1)) := by
    have : (Bsq - Asq) * (B2 * B2) = -((Asq - Bsq) * (B2 * B2)) := by grind
    omega
  have h140q_sq : 0 ≤ (140 * q) * (140 * q) := sq_nonneg_v3 (140 * q)
  have hmul2 : ((140 * q) * (140 * q)) * ((Bsq + Zp) * (Bsq + Zm)) ≤
      ((140 * q) * (140 * q)) * (Bsq * ((A1 + B1) * (A1 + B1))) :=
    Int.mul_le_mul_of_nonneg_left hup h140q_sq
  have hcomb : ((140 * q - 99 * p) * (140 * q - 99 * p) * Bsq) * Bsq ≤
      (140 * 140 * (q * q) * ((A1 + B1) * (A1 + B1))) * Bsq := by grind
  have hcore : (140 * q - 99 * p) * (140 * q - 99 * p) * Bsq ≤
      140 * 140 * (q * q) * ((A1 + B1) * (A1 + B1)) := by
    rcases Int.le_total 0
        (140 * 140 * (q * q) * ((A1 + B1) * (A1 + B1)) -
          (140 * q - 99 * p) * (140 * q - 99 * p) * Bsq) with hge | hle
    · omega
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hneg := Int.mul_neg_of_pos_of_neg hBsq_pos hlt
        grind
      · omega
  have hnu : q * (ua + ub) ≤ (p + q) * ub := by grind
  have hnv : q * (va + vb) ≤ (p + q) * vb := by grind
  have hqnorm_nn : 0 ≤ q * (va + vb) := Int.mul_nonneg (by omega) (by omega)
  have hpub_nn : 0 ≤ (p + q) * ub := Int.mul_nonneg (by omega) (by omega)
  have hn_prod : (q * (ua + ub)) * (q * (va + vb)) ≤ ((p + q) * ub) * ((p + q) * vb) :=
    Int.mul_le_mul hnu hnv hqnorm_nn hpub_nn
  have hnorm_le : q * q * ((ua + ub) * (va + vb)) ≤ (p + q) * (p + q) * Bsq := by
    dsimp [Bsq]; grind
  have hGap2 : 0 ≤ (140 * q - 99 * p) * (140 * q - 99 * p) := sq_nonneg_v3 (140 * q - 99 * p)
  have hPQ2 : 0 ≤ (p + q) * (p + q) := sq_nonneg_v3 (p + q)
  have hleft : (140 * q - 99 * p) * (140 * q - 99 * p) * (q * q * ((ua + ub) * (va + vb))) ≤
      (140 * q - 99 * p) * (140 * q - 99 * p) * ((p + q) * (p + q) * Bsq) :=
    Int.mul_le_mul_of_nonneg_left hnorm_le hGap2
  have hright : (p + q) * (p + q) * ((140 * q - 99 * p) * (140 * q - 99 * p) * Bsq) ≤
      (p + q) * (p + q) * (140 * 140 * (q * q) * ((A1 + B1) * (A1 + B1))) :=
    Int.mul_le_mul_of_nonneg_left hcore hPQ2
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have hq2_diff : 0 ≤ (q * q) * (140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) -
      (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb)) := by grind
  have hfin : (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) ≤
      140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) := by
    rcases Int.le_total 0
        (140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) -
          (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb)) with hge | hle
    · omega
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hneg := Int.mul_neg_of_pos_of_neg hq2_pos hlt
        omega
      · omega
  refine ⟨hfin, ?_⟩
  intro hz
  rw [hz] at hfin
  have hgap_pos : 0 < 140 * q - 99 * p := by omega
  have h1 : 0 < (140 * q - 99 * p) * (140 * q - 99 * p) := Int.mul_pos hgap_pos hgap_pos
  have h2 : 0 < (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) :=
    Int.mul_pos h1 (by omega)
  have h3 : 0 < (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) :=
    Int.mul_pos h2 (by omega)
  omega

theorem octant8_brick_universal_dkappa_lt_sqrt2 (p q : Int) (u v : Vec4Z)
    (hq : 0 < q) (hp : 0 < p) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hunz : u ≠ ⟨0, 0, 0, 0⟩) (hvnz : v ≠ ⟨0, 0, 0, 0⟩)
    (hu : p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3))
    (hv : p * (v.x0 * v.x0) + q * (v.x1 * v.x1) = q * (v.x2 * v.x2) + p * (v.x3 * v.x3))
    (hcol : brick8Color u = brick8Color v) :
    (140 * q - 99 * p) * (140 * q - 99 * p) * dot4 u u * dot4 v v ≤
      140 * 140 * (p + q) * (p + q) * (dot4 u v * dot4 u v) ∧
    dot4 u v ≠ 0 := by
  let ua := u.x0 * u.x0 + u.x1 * u.x1
  let ub := u.x2 * u.x2 + u.x3 * u.x3
  let va := v.x0 * v.x0 + v.x1 * v.x1
  let vb := v.x2 * v.x2 + v.x3 * v.x3
  have hua_nn : 0 ≤ ua := by dsimp [ua]; have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1; omega
  have hub_nn : 0 ≤ ub := by dsimp [ub]; have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3; omega
  have hva_nn : 0 ≤ va := by dsimp [va]; have := sq_nonneg_v3 v.x0; have := sq_nonneg_v3 v.x1; omega
  have hvb_nn : 0 ≤ vb := by dsimp [vb]; have := sq_nonneg_v3 v.x2; have := sq_nonneg_v3 v.x3; omega
  have sq_eq_zero_v3 : ∀ z : Int, z * z = 0 → z = 0 := by
    intro z hz
    by_cases h : z = 0
    · exact h
    · rcases Int.le_total z 0 with hn | hp'
      · have hp0 : 0 < (-z) * (-z) := Int.mul_pos (by omega) (by omega)
        have heq : (-z) * (-z) = z * z := by grind
        omega
      · have hp0 : 0 < z * z := Int.mul_pos (by omega) (by omega)
        omega
  have hu_nz_sum : 0 < ua + ub := by
    have h0 := sq_nonneg_v3 u.x0; have h1 := sq_nonneg_v3 u.x1
    have h2 := sq_nonneg_v3 u.x2; have h3 := sq_nonneg_v3 u.x3
    rcases Int.lt_or_eq_of_le (show 0 ≤ ua + ub by omega) with hpos | heq
    · exact hpos
    · exfalso
      have h00 : u.x0 = 0 := sq_eq_zero_v3 u.x0 (by omega)
      have h11 : u.x1 = 0 := sq_eq_zero_v3 u.x1 (by omega)
      have h22 : u.x2 = 0 := sq_eq_zero_v3 u.x2 (by omega)
      have h33 : u.x3 = 0 := sq_eq_zero_v3 u.x3 (by omega)
      exact hunz (by cases u; simp_all)
  have hv_nz_sum : 0 < va + vb := by
    have h0 := sq_nonneg_v3 v.x0; have h1 := sq_nonneg_v3 v.x1
    have h2 := sq_nonneg_v3 v.x2; have h3 := sq_nonneg_v3 v.x3
    rcases Int.lt_or_eq_of_le (show 0 ≤ va + vb by omega) with hpos | heq
    · exact hpos
    · exfalso
      have h00 : v.x0 = 0 := sq_eq_zero_v3 v.x0 (by omega)
      have h11 : v.x1 = 0 := sq_eq_zero_v3 v.x1 (by omega)
      have h22 : v.x2 = 0 := sq_eq_zero_v3 v.x2 (by omega)
      have h33 : v.x3 = 0 := sq_eq_zero_v3 v.x3 (by omega)
      exact hvnz (by cases v; simp_all)
  have cone_bounds : ∀ x0 x1 x2 x3 : Int,
      p * (x0 * x0) + q * (x1 * x1) = q * (x2 * x2) + p * (x3 * x3) →
      q * (x0 * x0 + x1 * x1) ≤ p * (x2 * x2 + x3 * x3) ∧
      q * (x2 * x2 + x3 * x3) ≤ p * (x0 * x0 + x1 * x1) := by
    intro x0 x1 x2 x3 hc
    have h0 := sq_nonneg_v3 x0; have h1 := sq_nonneg_v3 x1
    have h2 := sq_nonneg_v3 x2; have h3 := sq_nonneg_v3 x3
    have d0 : q * (x0 * x0) ≤ p * (x0 * x0) := Int.mul_le_mul_of_nonneg_right hqp h0
    have d3 : q * (x3 * x3) ≤ p * (x3 * x3) := Int.mul_le_mul_of_nonneg_right hqp h3
    have d1 : q * (x1 * x1) ≤ p * (x1 * x1) := Int.mul_le_mul_of_nonneg_right hqp h1
    have d2 : q * (x2 * x2) ≤ p * (x2 * x2) := Int.mul_le_mul_of_nonneg_right hqp h2
    grind
  have hu_cone := cone_bounds u.x0 u.x1 u.x2 u.x3 hu
  have hv_cone := cone_bounds v.x0 v.x1 v.x2 v.x3 hv
  have hua_le_ub : q * ua ≤ p * ub := hu_cone.1
  have hub_le_ua : q * ub ≤ p * ua := hu_cone.2
  have hva_le_vb : q * va ≤ p * vb := hv_cone.1
  have hvb_le_va : q * vb ≤ p * va := hv_cone.2
  have pos_of_cone : ∀ a b : Int, 0 ≤ a → 0 ≤ b → 0 < a + b →
      q * a ≤ p * b → q * b ≤ p * a → 0 < a ∧ 0 < b := by
    intro a b ha hb hab qab qba
    refine ⟨?_, ?_⟩
    · rcases Int.lt_or_eq_of_le ha with hp' | he
      · exact hp'
      · have hqb : q * b ≤ 0 := by rw [← he] at qba; omega
        have hb0 : b ≤ 0 := by
          rcases Int.le_total b 0 with hl | hg
          · exact hl
          · rcases Int.lt_or_eq_of_le hg with hgt | _
            · have := Int.mul_pos hq hgt; omega
            · omega
        omega
    · rcases Int.lt_or_eq_of_le hb with hp' | he
      · exact hp'
      · have hqa : q * a ≤ 0 := by rw [← he] at qab; omega
        have ha0 : a ≤ 0 := by
          rcases Int.le_total a 0 with hl | hg
          · exact hl
          · rcases Int.lt_or_eq_of_le hg with hgt | _
            · have := Int.mul_pos hq hgt; omega
            · omega
        omega
  have hu_pos := pos_of_cone ua ub hua_nn hub_nn hu_nz_sum hua_le_ub hub_le_ua
  have hv_pos := pos_of_cone va vb hva_nn hvb_nn hv_nz_sum hva_le_vb hvb_le_va
  have hcos := brick8_cos_from_color u v hu_pos.1 hu_pos.2 hv_pos.1 hv_pos.2 hcol
  let A1 := u.x0 * v.x0 + u.x1 * v.x1
  let A2 := u.x1 * v.x0 - u.x0 * v.x1
  let B1 := u.x2 * v.x2 + u.x3 * v.x3
  let B2 := u.x3 * v.x2 - u.x2 * v.x3
  have hZp_eq : dot2 (zetaPlus u) (zetaPlus v) = A1 * B1 - A2 * B2 := by
    dsimp [A1, A2, B1, B2]; unfold dot2 zetaPlus; grind
  have hZm_eq : dot2 (zetaMinus u) (zetaMinus v) = A1 * B1 + A2 * B2 := by
    dsimp [A1, A2, B1, B2]; unfold dot2 zetaMinus; grind
  have hn_zp_u : norm2 (zetaPlus u) = ua * ub := by
    dsimp [ua, ub]; unfold norm2 zetaPlus; grind
  have hn_zp_v : norm2 (zetaPlus v) = va * vb := by
    dsimp [va, vb]; unfold norm2 zetaPlus; grind
  have hn_zm_u : norm2 (zetaMinus u) = ua * ub := by
    dsimp [ua, ub]; unfold norm2 zetaMinus; grind
  have hn_zm_v : norm2 (zetaMinus v) = va * vb := by
    dsimp [va, vb]; unfold norm2 zetaMinus; grind
  have hcp : 0 ≤ A1 * B1 - A2 * B2 ∨
      2 * ((A1 * B1 - A2 * B2) * (A1 * B1 - A2 * B2)) ≤ (ua * ub) * (va * vb) := by
    rw [← hZp_eq, ← hn_zp_u, ← hn_zp_v]; exact hcos.1
  have hcm : 0 ≤ A1 * B1 + A2 * B2 ∨
      2 * ((A1 * B1 + A2 * B2) * (A1 * B1 + A2 * B2)) ≤ (ua * ub) * (va * vb) := by
    rw [← hZm_eq, ← hn_zm_u, ← hn_zm_v]; exact hcos.2
  have hAsq : A1 * A1 + A2 * A2 = ua * va := by dsimp [A1, A2, ua, va]; grind
  have hBsq : B1 * B1 + B2 * B2 = ub * vb := by dsimp [B1, B2, ub, vb]; grind
  have hdot4 : dot4 u v = A1 + B1 := by dsimp [A1, B1]; unfold dot4; grind
  have hnu_eq : dot4 u u = ua + ub := by dsimp [ua, ub]; unfold dot4; grind
  have hnv_eq : dot4 v v = va + vb := by dsimp [va, vb]; unfold dot4; grind
  rw [hnu_eq, hnv_eq, hdot4]
  rcases Int.le_total (ub * vb) (ua * va) with hBA | hAB
  · exact octant8_brick_alg_core_le p q ua ub va vb A1 A2 B1 B2
      (A1 * B1 - A2 * B2) (A1 * B1 + A2 * B2) hq hp hbound
      hu_pos.1 hu_pos.2 hv_pos.1 hv_pos.2 hua_le_ub hva_le_vb hBA
      rfl rfl hAsq hBsq hcp hcm
  · have res := octant8_brick_alg_core_le p q ub ua vb va B1 B2 A1 A2
        (B1 * A1 - B2 * A2) (B1 * A1 + B2 * A2) hq hp hbound
        hu_pos.2 hu_pos.1 hv_pos.2 hv_pos.1 hub_le_ua hvb_le_va hAB
        rfl rfl hBsq hAsq
        (by rw [show B1 * A1 - B2 * A2 = A1 * B1 - A2 * B2 by grind,
                show (ub * ua) * (vb * va) = (ua * ub) * (va * vb) by grind]; exact hcp)
        (by rw [show B1 * A1 + B2 * A2 = A1 * B1 + A2 * B2 by grind,
                show (ub * ua) * (vb * va) = (ua * ub) * (va * vb) by grind]; exact hcm)
    have hid_sum : B1 + A1 = A1 + B1 := by omega
    rw [show ub + ua = ua + ub by omega, show vb + va = va + vb by omega, hid_sum] at res
    exact res

#print axioms octant8_brick_universal_dkappa_lt_sqrt2

private theorem octant8_brick_alg_core (p q ua ub va vb A1 A2 B1 B2 Zp Zm : Int)
    (hq : 0 < q) (hp : 0 < p) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hub_pos : 0 < ub) (hvb_pos : 0 < vb)
    (hub_eq : q * ua = p * ub) (hvb_eq : q * va = p * vb)
    (hzp_id : Zp = A1 * B1 - A2 * B2) (hzm_id : Zm = A1 * B1 + A2 * B2)
    (hAsq_id : A1 * A1 + A2 * A2 = ua * va) (hBsq_id : B1 * B1 + B2 * B2 = ub * vb)
    (hcos_p : 0 ≤ Zp ∨ 2 * (Zp * Zp) ≤ (ua * ub) * (va * vb))
    (hcos_m : 0 ≤ Zm ∨ 2 * (Zm * Zm) ≤ (ua * ub) * (va * vb)) :
    (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) ≤
      140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) ∧
    A1 + B1 ≠ 0 := by
  let Asq := ua * va
  let Bsq := ub * vb
  have hBsq_pos : 0 < Bsq := Int.mul_pos hub_pos hvb_pos
  have hAB_ratio : q * q * Asq = p * p * Bsq := by
    have : (q * ua) * (q * va) = (p * ub) * (p * vb) := by rw [hub_eq, hvb_eq]
    dsimp [Asq, Bsq]; grind
  have hzp_bd : 0 ≤ Zp ∨ 2 * (q * Zp) * (q * Zp) ≤ (p * Bsq) * (p * Bsq) := by
    cases hcos_p with
    | inl h => exact Or.inl h
    | inr h =>
      right
      have h1 : (ua * ub) * (va * vb) = Asq * Bsq := by dsimp [Asq, Bsq]; grind
      have hq2 : q * q * (2 * (Zp * Zp)) ≤ q * q * (Asq * Bsq) :=
        Int.mul_le_mul_of_nonneg_left (by rw [← h1]; exact h) (sq_nonneg_v3 q)
      rw [show q * q * (Asq * Bsq) = (q * q * Asq) * Bsq by grind, hAB_ratio] at hq2
      grind
  have hzm_bd : 0 ≤ Zm ∨ 2 * (q * Zm) * (q * Zm) ≤ (p * Bsq) * (p * Bsq) := by
    cases hcos_m with
    | inl h => exact Or.inl h
    | inr h =>
      right
      have h1 : (ua * ub) * (va * vb) = Asq * Bsq := by dsimp [Asq, Bsq]; grind
      have hq2 : q * q * (2 * (Zm * Zm)) ≤ q * q * (Asq * Bsq) :=
        Int.mul_le_mul_of_nonneg_left (by rw [← h1]; exact h) (sq_nonneg_v3 q)
      rw [show q * q * (Asq * Bsq) = (q * q * Asq) * Bsq by grind, hAB_ratio] at hq2
      grind
  have hfp := wedge135_factor_lower p q Bsq Zp hp hq (by omega) hzp_bd
  have hfm := wedge135_factor_lower p q Bsq Zm hp hq (by omega) hzm_bd
  have hpoly_id : (p * Bsq + q * Zp) * (p * Bsq + q * Zm) = Bsq * ((q * A1 + p * B1) * (q * A1 + p * B1)) := by
    rw [hzp_id, hzm_id]
    have hp1 : A2 * A2 = Asq - A1 * A1 := by dsimp [Asq]; omega
    have hp2 : B2 * B2 = Bsq - B1 * B1 := by dsimp [Bsq]; omega
    have hexp :
        (p * Bsq + q * (A1 * B1 - A2 * B2)) * (p * Bsq + q * (A1 * B1 + A2 * B2)) =
        (p * Bsq + q * A1 * B1) * (p * Bsq + q * A1 * B1) - q * q * ((A2 * A2) * (B2 * B2)) := by
      grind
    rw [hexp, hp1, hp2]
    have hkill : p * p * Bsq - q * q * Asq = 0 := by rw [← hAB_ratio]; grind
    grind
  have hprod_lb : (41 * (p * Bsq)) * (41 * (p * Bsq)) ≤
      (140 * (p * Bsq + q * Zp)) * (140 * (p * Bsq + q * Zm)) :=
    Int.mul_le_mul hfp hfm (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
      (by have hpb_pos : 0 < p * Bsq := Int.mul_pos hp hBsq_pos; omega)
  have h_rearr : Bsq * ((41 * p) * (41 * p) * Bsq) ≤ Bsq * (140 * (q * A1 + p * B1) * (140 * (q * A1 + p * B1))) := by
    have hL : Bsq * ((41 * p) * (41 * p) * Bsq) = (41 * (p * Bsq)) * (41 * (p * Bsq)) := by grind
    have hM1 : (140 * (p * Bsq + q * Zp)) * (140 * (p * Bsq + q * Zm)) =
        140 * 140 * ((p * Bsq + q * Zp) * (p * Bsq + q * Zm)) := by grind
    have hR : 140 * 140 * (Bsq * ((q * A1 + p * B1) * (q * A1 + p * B1))) =
        Bsq * (140 * (q * A1 + p * B1) * (140 * (q * A1 + p * B1))) := by grind
    rw [hL]
    rw [hpoly_id, hR] at hM1
    rw [← hM1]
    exact hprod_lb
  have hUN : (41 * p) * (41 * p) * Bsq ≤ (140 * (q * A1 + p * B1)) * (140 * (q * A1 + p * B1)) :=
    le_of_mul_pos_left_v3 Bsq _ _ hBsq_pos h_rearr
  let X : Int := 140 * (q * A1 + p * B1)
  let Y : Int := 140 * (p - q) * B1
  let U : Int := if 0 ≤ X then X else -X
  let V : Int := if 0 ≤ Y then Y else -Y
  have hU_nn : 0 ≤ U := by dsimp [U]; split <;> omega
  have hV_nn : 0 ≤ V := by dsimp [V]; split <;> omega
  have hU_sq : (41 * p) * (41 * p) * Bsq ≤ U * U := by
    have : U * U = X * X := by dsimp [U]; split <;> grind
    rw [this]; exact hUN
  have hV_sq : V * V ≤ (140 * (p - q)) * (140 * (p - q)) * Bsq := by
    have : V * V = Y * Y := by dsimp [V]; split <;> grind
    rw [this]
    have hB1_le : B1 * B1 ≤ Bsq := by have := sq_nonneg_v3 B2; dsimp [Bsq]; omega
    have hm := Int.mul_le_mul_of_nonneg_left hB1_le (sq_nonneg_v3 (140 * (p - q)))
    have hY_eq : Y * Y = (140 * (p - q)) * (140 * (p - q)) * (B1 * B1) := by dsimp [Y]; grind
    have hR_eq : (140 * (p - q)) * (140 * (p - q)) * Bsq =
        ((140 * (p - q)) * (140 * (p - q))) * Bsq := by grind
    omega
  have hdiff_lb := abs_sq_ge_diff_v3 U V (41 * p) (140 * (p - q)) Bsq
    hU_nn hV_nn (by omega) (by omega) (by omega) hU_sq hV_sq
  have htri := abs_diff_bound_v3 X Y
  have hXY : X - Y = 140 * q * (A1 + B1) := by dsimp [X, Y]; grind
  have hBsq_dot : (140 * q - 99 * p) * (140 * q - 99 * p) * Bsq ≤
      (140 * q * (A1 + B1)) * (140 * q * (A1 + B1)) := by
    have hA_B : 41 * p - 140 * (p - q) = 140 * q - 99 * p := by omega
    rw [hA_B] at hdiff_lb
    rw [← hXY]
    exact Int.le_trans hdiff_lb htri
  have hnu_ub : (p + q) * ub = q * (ua + ub) := by
    have : q * (ua + ub) = q * ua + q * ub := by grind
    rw [hub_eq] at this; grind
  have hnv_vb : (p + q) * vb = q * (va + vb) := by
    have : q * (va + vb) = q * va + q * vb := by grind
    rw [hvb_eq] at this; grind
  have hnorm_eq : (p + q) * (p + q) * Bsq = q * q * ((ua + ub) * (va + vb)) := by
    have h1 : ((p + q) * ub) * ((p + q) * vb) = (p + q) * (p + q) * Bsq := by dsimp [Bsq]; grind
    have h2 : (q * (ua + ub)) * (q * (va + vb)) = q * q * ((ua + ub) * (va + vb)) := by grind
    rw [hnu_ub, hnv_vb] at h1; omega
  have hfull_q2 :
      q * q * ((140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb)) ≤
      q * q * (140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1))) := by
    have hm := Int.mul_le_mul_of_nonneg_left hBsq_dot (sq_nonneg_v3 (p + q))
    have hL : q * q * ((140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb)) =
        (140 * q - 99 * p) * (140 * q - 99 * p) * ((p + q) * (p + q) * Bsq) := by
      rw [hnorm_eq]; grind
    have hM1 : (140 * q - 99 * p) * (140 * q - 99 * p) * ((p + q) * (p + q) * Bsq) =
        (p + q) * (p + q) * ((140 * q - 99 * p) * (140 * q - 99 * p) * Bsq) := by grind
    have hR : (p + q) * (p + q) * ((140 * q * (A1 + B1)) * (140 * q * (A1 + B1))) =
        q * q * (140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1))) := by grind
    omega
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have hfinal_le :
      (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) ≤
        140 * 140 * (p + q) * (p + q) * ((A1 + B1) * (A1 + B1)) :=
    le_of_mul_pos_left_v3 (q * q) _ _ hq2_pos hfull_q2
  refine ⟨hfinal_le, ?_⟩
  intro hzero
  rw [hzero] at hfinal_le
  have h_right0 : 140 * 140 * (p + q) * (p + q) * (0 * 0) = 0 := by grind
  rw [h_right0] at hfinal_le
  have hua_nn : 0 ≤ ua :=
    le_of_mul_pos_left_v3 q 0 ua hq (by rw [Int.mul_zero, hub_eq]; exact (Int.mul_nonneg (by omega) (by omega)))
  have hva_nn : 0 ≤ va :=
    le_of_mul_pos_left_v3 q 0 va hq (by rw [Int.mul_zero, hvb_eq]; exact Int.mul_nonneg (by omega) (by omega))
  have hpos_lhs : 0 < (140 * q - 99 * p) * (140 * q - 99 * p) * (ua + ub) * (va + vb) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  omega

private theorem octant8_brick_from_cos (p q : Int) (u v : Vec4Z)
    (hq : 0 < q) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hu_pos : 0 < dot4 u u) (hv_pos : 0 < dot4 v v)
    (hu_bal : q * (u.x0 * u.x0 + u.x1 * u.x1) = p * (u.x2 * u.x2 + u.x3 * u.x3))
    (hv_bal : q * (v.x0 * v.x0 + v.x1 * v.x1) = p * (v.x2 * v.x2 + v.x3 * v.x3))
    (hcos_p : 0 ≤ dot2 (zetaPlus u) (zetaPlus v) ∨
      2 * (dot2 (zetaPlus u) (zetaPlus v) * dot2 (zetaPlus u) (zetaPlus v)) ≤
        norm2 (zetaPlus u) * norm2 (zetaPlus v))
    (hcos_m : 0 ≤ dot2 (zetaMinus u) (zetaMinus v) ∨
      2 * (dot2 (zetaMinus u) (zetaMinus v) * dot2 (zetaMinus u) (zetaMinus v)) ≤
        norm2 (zetaMinus u) * norm2 (zetaMinus v)) :
    (140 * q - 99 * p) * (140 * q - 99 * p) * dot4 u u * dot4 v v ≤
      140 * 140 * (p + q) * (p + q) * (dot4 u v * dot4 u v) ∧
    dot4 u v ≠ 0 := by
  have hp_pos : 0 < p := by omega
  have hub_pos : 0 < u.x2 * u.x2 + u.x3 * u.x3 := by
    by_cases h0 : u.x2 * u.x2 + u.x3 * u.x3 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (u.x0 * u.x0 + u.x1 * u.x1) = 0 := by rw [hu_bal, h0, h0p]
      by_cases hgt : 0 < u.x0 * u.x0 + u.x1 * u.x1
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hu_pos
        have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1; omega
    · have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3; omega
  have hvb_pos : 0 < v.x2 * v.x2 + v.x3 * v.x3 := by
    by_cases h0 : v.x2 * v.x2 + v.x3 * v.x3 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (v.x0 * v.x0 + v.x1 * v.x1) = 0 := by rw [hv_bal, h0, h0p]
      by_cases hgt : 0 < v.x0 * v.x0 + v.x1 * v.x1
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hv_pos
        have := sq_nonneg_v3 v.x0; have := sq_nonneg_v3 v.x1; omega
    · have := sq_nonneg_v3 v.x2; have := sq_nonneg_v3 v.x3; omega
  have halg := octant8_brick_alg_core p q
    (u.x0 * u.x0 + u.x1 * u.x1) (u.x2 * u.x2 + u.x3 * u.x3)
    (v.x0 * v.x0 + v.x1 * v.x1) (v.x2 * v.x2 + v.x3 * v.x3)
    (u.x0 * v.x0 + u.x1 * v.x1) (u.x1 * v.x0 - u.x0 * v.x1)
    (u.x2 * v.x2 + u.x3 * v.x3) (u.x3 * v.x2 - u.x2 * v.x3)
    (dot2 (zetaPlus u) (zetaPlus v)) (dot2 (zetaMinus u) (zetaMinus v))
    hq hp_pos hqp hbound hub_pos hvb_pos hu_bal hv_bal
    (by unfold dot2 zetaPlus; grind)
    (by unfold dot2 zetaMinus; grind)
    (by grind) (by grind)
    (by rcases hcos_p with h | h; exact Or.inl h; right; unfold dot2 zetaPlus at ⊢; unfold dot2 norm2 zetaPlus at h; grind)
    (by rcases hcos_m with h | h; exact Or.inl h; right; unfold dot2 zetaMinus at ⊢; unfold dot2 norm2 zetaMinus at h; grind)
  have hduu : dot4 u u = (u.x0 * u.x0 + u.x1 * u.x1) + (u.x2 * u.x2 + u.x3 * u.x3) := by
    unfold dot4; omega
  have hdvv : dot4 v v = (v.x0 * v.x0 + v.x1 * v.x1) + (v.x2 * v.x2 + v.x3 * v.x3) := by
    unfold dot4; omega
  have hduv : dot4 u v = (u.x0 * v.x0 + u.x1 * v.x1) + (u.x2 * v.x2 + u.x3 * v.x3) := by
    unfold dot4; omega
  rw [← hduu, ← hdvv, ← hduv] at halg
  exact halg

private theorem octant8_brick_universal_core (p q : Int) (u v : Vec4Z)
    (hq : 0 < q) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hu_pos : 0 < dot4 u u) (hv_pos : 0 < dot4 v v)
    (hu_bal : q * (u.x0 * u.x0 + u.x1 * u.x1) = p * (u.x2 * u.x2 + u.x3 * u.x3))
    (hv_bal : q * (v.x0 * v.x0 + v.x1 * v.x1) = p * (v.x2 * v.x2 + v.x3 * v.x3))
    (hcol : brick8Color u = brick8Color v) :
    (140 * q - 99 * p) * (140 * q - 99 * p) * dot4 u u * dot4 v v ≤
      140 * 140 * (p + q) * (p + q) * (dot4 u v * dot4 u v) ∧
    dot4 u v ≠ 0 := by
  have hp_pos : 0 < p := by omega
  have hub_pos : 0 < u.x2 * u.x2 + u.x3 * u.x3 := by
    by_cases h0 : u.x2 * u.x2 + u.x3 * u.x3 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (u.x0 * u.x0 + u.x1 * u.x1) = 0 := by rw [hu_bal, h0, h0p]
      by_cases hgt : 0 < u.x0 * u.x0 + u.x1 * u.x1
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hu_pos
        have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1; omega
    · have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3; omega
  have hua_pos : 0 < u.x0 * u.x0 + u.x1 * u.x1 := by
    have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1
    rcases Int.lt_or_eq_of_le (by omega : 0 ≤ u.x0 * u.x0 + u.x1 * u.x1) with h | h
    · exact h
    · have h0q : q * 0 = 0 := Int.mul_zero q
      have : p * (u.x2 * u.x2 + u.x3 * u.x3) = 0 := by rw [← hu_bal, ← h, h0q]
      have := Int.mul_pos hp_pos hub_pos; omega
  have hvb_pos : 0 < v.x2 * v.x2 + v.x3 * v.x3 := by
    by_cases h0 : v.x2 * v.x2 + v.x3 * v.x3 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (v.x0 * v.x0 + v.x1 * v.x1) = 0 := by rw [hv_bal, h0, h0p]
      by_cases hgt : 0 < v.x0 * v.x0 + v.x1 * v.x1
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hv_pos
        have := sq_nonneg_v3 v.x0; have := sq_nonneg_v3 v.x1; omega
    · have := sq_nonneg_v3 v.x2; have := sq_nonneg_v3 v.x3; omega
  have hva_pos : 0 < v.x0 * v.x0 + v.x1 * v.x1 := by
    have := sq_nonneg_v3 v.x0; have := sq_nonneg_v3 v.x1
    rcases Int.lt_or_eq_of_le (by omega : 0 ≤ v.x0 * v.x0 + v.x1 * v.x1) with h | h
    · exact h
    · have h0q : q * 0 = 0 := Int.mul_zero q
      have : p * (v.x2 * v.x2 + v.x3 * v.x3) = 0 := by rw [← hv_bal, ← h, h0q]
      have := Int.mul_pos hp_pos hvb_pos; omega
  have hcos := brick8_cos_from_color u v hua_pos hub_pos hva_pos hvb_pos hcol
  exact octant8_brick_from_cos p q u v hq hqp hbound hu_pos hv_pos hu_bal hv_bal hcos.1 hcos.2

theorem octant8_brick_universal_kappa_lt_sqrt2 (p q : Int) (u v : Vec4Z)
    (hq : 0 < q) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hu_pos : 0 < dot4 u u) (hv_pos : 0 < dot4 v v)
    (hu_bal : q * (u.x0 * u.x0 + u.x1 * u.x1) = p * (u.x2 * u.x2 + u.x3 * u.x3))
    (hv_bal : q * (v.x0 * v.x0 + v.x1 * v.x1) = p * (v.x2 * v.x2 + v.x3 * v.x3))
    (hcol : brick8Color u = brick8Color v) :
    brick8Color u < 8 ∧ brick8Color (neg4 u) = brick8Color u ∧
    (140 * q - 99 * p) * (140 * q - 99 * p) * dot4 u u * dot4 v v ≤
      140 * 140 * (p + q) * (p + q) * (dot4 u v * dot4 u v) ∧
    dot4 u v ≠ 0 := by
  have hc := octant8_brick_universal_core p q u v hq hqp hbound hu_pos hv_pos hu_bal hv_bal hcol
  exact ⟨brick8Color_lt_eight u, brick8Color_neg u, hc.1, hc.2⟩

theorem octant8_brick_universal_swap (p q : Int) (u v : Vec4Z)
    (hq : 0 < q) (hqp : q ≤ p) (hbound : 99 * p < 140 * q)
    (hu_pos : 0 < dot4 u u) (hv_pos : 0 < dot4 v v)
    (hu_bal : p * (u.x0 * u.x0 + u.x1 * u.x1) = q * (u.x2 * u.x2 + u.x3 * u.x3))
    (hv_bal : p * (v.x0 * v.x0 + v.x1 * v.x1) = q * (v.x2 * v.x2 + v.x3 * v.x3))
    (hcol : brick8Color u = brick8Color v) :
    dot4 u v ≠ 0 := by
  have hp_pos : 0 < p := by omega
  have hua_pos : 0 < u.x0 * u.x0 + u.x1 * u.x1 := by
    by_cases h0 : u.x0 * u.x0 + u.x1 * u.x1 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (u.x2 * u.x2 + u.x3 * u.x3) = 0 := by rw [← hu_bal, h0, h0p]
      by_cases hgt : 0 < u.x2 * u.x2 + u.x3 * u.x3
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hu_pos
        have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3; omega
    · have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1; omega
  have hub_pos : 0 < u.x2 * u.x2 + u.x3 * u.x3 := by
    have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3
    rcases Int.lt_or_eq_of_le (by omega : 0 ≤ u.x2 * u.x2 + u.x3 * u.x3) with h | h
    · exact h
    · have h0q : q * 0 = 0 := Int.mul_zero q
      have : p * (u.x0 * u.x0 + u.x1 * u.x1) = 0 := by rw [hu_bal, ← h, h0q]
      have := Int.mul_pos hp_pos hua_pos; omega
  have hva_pos : 0 < v.x0 * v.x0 + v.x1 * v.x1 := by
    by_cases h0 : v.x0 * v.x0 + v.x1 * v.x1 = 0
    · have h0p : p * 0 = 0 := Int.mul_zero p
      have hq0 : q * (v.x2 * v.x2 + v.x3 * v.x3) = 0 := by rw [← hv_bal, h0, h0p]
      by_cases hgt : 0 < v.x2 * v.x2 + v.x3 * v.x3
      · have := Int.mul_pos hq hgt; omega
      · unfold dot4 at hv_pos
        have := sq_nonneg_v3 v.x2; have := sq_nonneg_v3 v.x3; omega
    · have := sq_nonneg_v3 v.x0; have := sq_nonneg_v3 v.x1; omega
  have hvb_pos : 0 < v.x2 * v.x2 + v.x3 * v.x3 := by
    have := sq_nonneg_v3 v.x2; have := sq_nonneg_v3 v.x3
    rcases Int.lt_or_eq_of_le (by omega : 0 ≤ v.x2 * v.x2 + v.x3 * v.x3) with h | h
    · exact h
    · have h0q : q * 0 = 0 := Int.mul_zero q
      have : p * (v.x0 * v.x0 + v.x1 * v.x1) = 0 := by rw [hv_bal, ← h, h0q]
      have := Int.mul_pos hp_pos hva_pos; omega
  have hcos := brick8_cos_from_color u v hua_pos hub_pos hva_pos hvb_pos hcol
  let su : Vec4Z := ⟨u.x2, u.x3, u.x0, u.x1⟩
  let sv : Vec4Z := ⟨v.x2, v.x3, v.x0, v.x1⟩
  have hdp_s : dot2 (zetaPlus su) (zetaPlus sv) = dot2 (zetaPlus u) (zetaPlus v) := by
    unfold dot2 zetaPlus su sv; grind
  have hdm_s : dot2 (zetaMinus su) (zetaMinus sv) = dot2 (zetaMinus u) (zetaMinus v) := by
    unfold dot2 zetaMinus su sv; grind
  have hnp_su : norm2 (zetaPlus su) = norm2 (zetaPlus u) := by
    unfold norm2 zetaPlus su; grind
  have hnp_sv : norm2 (zetaPlus sv) = norm2 (zetaPlus v) := by
    unfold norm2 zetaPlus sv; grind
  have hnm_su : norm2 (zetaMinus su) = norm2 (zetaMinus u) := by
    unfold norm2 zetaMinus su; grind
  have hnm_sv : norm2 (zetaMinus sv) = norm2 (zetaMinus v) := by
    unfold norm2 zetaMinus sv; grind
  have hcos_ps : 0 ≤ dot2 (zetaPlus su) (zetaPlus sv) ∨
      2 * (dot2 (zetaPlus su) (zetaPlus sv) * dot2 (zetaPlus su) (zetaPlus sv)) ≤
        norm2 (zetaPlus su) * norm2 (zetaPlus sv) := by
    rw [hdp_s, hnp_su, hnp_sv]; exact hcos.1
  have hcos_ms : 0 ≤ dot2 (zetaMinus su) (zetaMinus sv) ∨
      2 * (dot2 (zetaMinus su) (zetaMinus sv) * dot2 (zetaMinus su) (zetaMinus sv)) ≤
        norm2 (zetaMinus su) * norm2 (zetaMinus sv) := by
    rw [hdm_s, hnm_su, hnm_sv]; exact hcos.2
  have hsu_pos : 0 < dot4 su su := by unfold dot4 su; unfold dot4 at hu_pos; grind
  have hsv_pos : 0 < dot4 sv sv := by unfold dot4 sv; unfold dot4 at hv_pos; grind
  have hsu_bal : q * (su.x0 * su.x0 + su.x1 * su.x1) = p * (su.x2 * su.x2 + su.x3 * su.x3) := by
    dsimp [su]; omega
  have hsv_bal : q * (sv.x0 * sv.x0 + sv.x1 * sv.x1) = p * (sv.x2 * sv.x2 + sv.x3 * sv.x3) := by
    dsimp [sv]; omega
  have hdot : dot4 su sv = dot4 u v := by unfold dot4 su sv; grind
  have hneq := (octant8_brick_from_cos p q su sv hq hqp hbound hsu_pos hsv_pos hsu_bal hsv_bal hcos_ps hcos_ms).2
  rw [hdot] at hneq
  exact hneq

-- ===========================================================================
-- 3. Universal Pythagorean (20, 21, 29) 8-part cover for kappa >= 7/5 AND
-- 4. Asymmetric (2,2,0) Subcase 3 closure (shared belt & polar machinery)
-- ===========================================================================

private theorem upperHalf2_norm_pos (x y : Int) (h : upperHalf2 x y = true) :
    0 < x * x + y * y := by
  unfold upperHalf2 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hy | ⟨rfl, hx⟩
  · have := sq_nonneg_v3 x; have := Int.mul_pos hy hy; omega
  · have := Int.mul_pos hx hx; omega

private theorem upperHalf2_opposite_neg (x y : Int) (hnz : x ≠ 0 ∨ y ≠ 0)
    (hf : upperHalf2 x y = false) : upperHalf2 (-x) (-y) = true := by
  unfold upperHalf2 at hf ⊢
  by_cases hy : 0 < y
  · have ht : (decide (0 < y) || (y == 0 && decide (0 < x))) = true := by simp [hy]
    rw [ht] at hf; cases hf
  · by_cases hy0 : y = 0
    · subst hy0
      by_cases hx : 0 < x
      · have ht : (decide (0 < (0 : Int)) || ((0 : Int) == 0 && decide (0 < x))) = true := by simp [hx]
        rw [ht] at hf; cases hf
      · have hxneg : x < 0 := by rcases hnz with h | h <;> omega
        simp [hxneg]
    · have hyneg : y < 0 := by omega
      simp [hyneg]

private theorem tilde1423_neg_v3 (u : Vec4Z) : tilde1423 (neg4 u) = tilde1423 u := by
  by_cases hz : u = ⟨0, 0, 0, 0⟩
  · subst hz; decide
  · have fp_neg : firstPos1423 (neg4 u) = !(firstPos1423 u) := by
      cases u with | mk x0 x1 x2 x3 =>
      unfold firstPos1423 neg4
      dsimp only
      have bne_of_ne : ∀ z : Int, z ≠ 0 → (z != 0) = true ∧ (-z != 0) = true := by
        intro z hzn
        refine ⟨by simp [hzn], by simp [show -z ≠ 0 by omega]⟩
      by_cases h0 : x0 = 0
      · subst h0
        have hz0 : (-(0 : Int) != 0) = false := rfl
        have hz0' : ((0 : Int) != 0) = false := rfl
        rw [hz0, hz0']
        by_cases h3 : x3 = 0
        · subst h3
          rw [hz0, hz0']
          by_cases h1 : x1 = 0
          · subst h1
            rw [hz0, hz0']
            have h2 : x2 ≠ 0 := fun h => hz (by subst h; rfl)
            have hb := bne_of_ne x2 h2
            rw [hb.1, hb.2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h2p : 0 < x2
            · rw [decide_eq_true h2p, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h2p, decide_eq_true (by omega)]; rfl
          · have hb := bne_of_ne x1 h1
            rw [hb.1, hb.2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h1p : 0 < x1
            · rw [decide_eq_true h1p, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h1p, decide_eq_true (by omega)]; rfl
        · have hb := bne_of_ne x3 h3
          rw [hb.1, hb.2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h3p : 0 < x3
          · rw [decide_eq_true h3p, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false h3p, decide_eq_true (by omega)]; rfl
      · have hb := bne_of_ne x0 h0
        rw [hb.1, hb.2]
        simp only [↓reduceIte]
        by_cases h0p : 0 < x0
        · rw [decide_eq_true h0p, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h0p, decide_eq_true (by omega)]; rfl
    unfold tilde1423
    have hnn : neg4 (neg4 u) = u := by cases u; unfold neg4; dsimp only; congr 1 <;> omega
    rw [fp_neg, hnn]
    cases firstPos1423 u <;> rfl

private theorem tilde1423_x0_nn (u : Vec4Z) : 0 ≤ (tilde1423 u).x0 := by
  unfold tilde1423 neg4
  by_cases h0 : u.x0 = 0
  · cases firstPos1423 u <;> simp [h0] <;> omega
  · unfold firstPos1423
    have hxb : (u.x0 != 0) = true := by simp [h0]
    simp only [hxb, ↓reduceIte]
    by_cases h0p : 0 < u.x0
    · simp [decide_eq_true h0p]; omega
    · simp [decide_eq_false h0p]; omega

private theorem tilde1423_sq_props (u : Vec4Z) :
    (tilde1423 u).x0 * (tilde1423 u).x0 = u.x0 * u.x0 ∧
    (tilde1423 u).x1 * (tilde1423 u).x1 = u.x1 * u.x1 ∧
    (tilde1423 u).x2 * (tilde1423 u).x2 = u.x2 * u.x2 ∧
    (tilde1423 u).x3 * (tilde1423 u).x3 = u.x3 * u.x3 ∧
    dot4 (tilde1423 u) (tilde1423 u) = dot4 u u := by
  unfold tilde1423 neg4 dot4
  split <;> refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem tilde1423_dot_sq (u v : Vec4Z) :
    dot4 (tilde1423 u) (tilde1423 v) * dot4 (tilde1423 u) (tilde1423 v) =
      dot4 u v * dot4 u v := by
  unfold tilde1423 neg4 dot4
  split <;> split <;> grind

def pythSector20_21 (x1 x2 : Int) : Nat :=
  if 0 ≤ x2 && 20 * x2 ≤ 21 * x1 then 0
  else if 0 ≤ x2 && 20 * x2 ≤ -(21 * x1) then 2
  else 1

private theorem pythSector20_21_lt_three (x1 x2 : Int) : pythSector20_21 x1 x2 < 3 := by
  unfold pythSector20_21; split
  · omega
  · split <;> omega

def z3Gen8Color (u : Vec4Z) : Nat :=
  let tu := tilde1423 u
  if 14 * dot4 u u < 25 * (u.x0 * u.x0 + u.x3 * u.x3) then
    if 0 ≤ tu.x3 then 6 else 7
  else if upperHalf2 tu.x1 tu.x2 then
    pythSector20_21 tu.x1 tu.x2
  else
    3 + pythSector20_21 (-tu.x1) (-tu.x2)

theorem z3Gen8Color_lt_eight (u : Vec4Z) : z3Gen8Color u < 8 := by
  unfold z3Gen8Color
  dsimp only
  split
  · split <;> omega
  · split
    · exact Nat.lt_trans (pythSector20_21_lt_three _ _) (by omega)
    · have := pythSector20_21_lt_three (-(tilde1423 u).x1) (-(tilde1423 u).x2); omega

theorem z3Gen8Color_neg (u : Vec4Z) : z3Gen8Color (neg4 u) = z3Gen8Color u := by
  unfold z3Gen8Color
  have h1 : dot4 (neg4 u) (neg4 u) = dot4 u u := by unfold dot4 neg4; grind
  have h2 : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x3 * u.x3 := by unfold neg4; grind
  rw [tilde1423_neg_v3 u, h1, h2]

def asymSubcase3Color (u : Vec4Z) : Nat :=
  let tu := tilde1423 u
  if 3 * dot4 u u < 5 * (u.x0 * u.x0 + u.x3 * u.x3) then
    if 0 ≤ tu.x3 then 6 else 7
  else if upperHalf2 tu.x1 tu.x2 then
    pythSector20_21 tu.x1 tu.x2
  else
    3 + pythSector20_21 (-tu.x1) (-tu.x2)

theorem asymSubcase3Color_lt_eight (u : Vec4Z) : asymSubcase3Color u < 8 := by
  unfold asymSubcase3Color
  dsimp only
  split
  · split <;> omega
  · split
    · exact Nat.lt_trans (pythSector20_21_lt_three _ _) (by omega)
    · have := pythSector20_21_lt_three (-(tilde1423 u).x1) (-(tilde1423 u).x2); omega

theorem asymSubcase3Color_neg (u : Vec4Z) : asymSubcase3Color (neg4 u) = asymSubcase3Color u := by
  unfold asymSubcase3Color
  have h1 : dot4 (neg4 u) (neg4 u) = dot4 u u := by unfold dot4 neg4; grind
  have h2 : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x3 * u.x3 := by unfold neg4; grind
  rw [tilde1423_neg_v3 u, h1, h2]

private theorem pyth20_21_sector0_dot_lb (u1 u2 v1 v2 : Int)
    (hu2 : 0 ≤ u2) (hsu : 20 * u2 ≤ 21 * u1)
    (hv2 : 0 ≤ v2) (hsv : 20 * v2 ≤ 21 * v1) :
    0 ≤ u1 * v1 + u2 * v2 ∧
    0 ≤ u1 * v1 ∧ 0 ≤ u2 * v2 ∧
    400 * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) ≤
      841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
  have hu1 : 0 ≤ u1 := by omega
  have hv1 : 0 ≤ v1 := by omega
  have hp1 : 0 ≤ u1 * v1 := Int.mul_nonneg hu1 hv1
  have hp2 : 0 ≤ u2 * v2 := Int.mul_nonneg hu2 hv2
  have hf1 : 0 ≤ u1 * (21 * v1 - 20 * v2) + u2 * (21 * v2 + 20 * v1) :=
    Int.add_nonneg (Int.mul_nonneg hu1 (by omega)) (Int.mul_nonneg hu2 (by omega))
  have hf2 : 0 ≤ v1 * (21 * u1 - 20 * u2) + v2 * (21 * u2 + 20 * u1) :=
    Int.add_nonneg (Int.mul_nonneg hv1 (by omega)) (Int.mul_nonneg hv2 (by omega))
  have hmul := Int.mul_nonneg hf1 hf2
  have hid :
      (u1 * (21 * v1 - 20 * v2) + u2 * (21 * v2 + 20 * v1)) *
      (v1 * (21 * u1 - 20 * u2) + v2 * (21 * u2 + 20 * u1)) =
      841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) -
      400 * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) := by grind
  exact ⟨by omega, hp1, hp2, by omega⟩

private theorem pyth20_21_sector1_dot_pos (u1 u2 v1 v2 : Int)
    (hu2 : 0 < u2) (hsu1 : -(20 * u2) < 21 * u1) (hsu2 : 21 * u1 < 20 * u2)
    (hv2 : 0 < v2) (hsv1 : -(20 * v2) < 21 * v1) (hsv2 : 21 * v1 < 20 * v2) :
    0 < u1 * v1 + u2 * v2 ∧ u1 * u1 < u2 * u2 ∧ v1 * v1 < v2 * v2 := by
  have hu_sq : u1 * u1 < u2 * u2 := by
    let au : Int := if 0 ≤ u1 then u1 else -u1
    have h441 : (21 * au) * (21 * au) < (20 * u2) * (20 * u2) :=
      sq_lt_of_lt_v3 (21 * au) (20 * u2) (by dsimp [au]; split <;> omega)
        (by dsimp [au]; split <;> omega)
    have hau2 : au * au = u1 * u1 := by dsimp [au]; split <;> grind
    have : 441 * (u1 * u1) < 400 * (u2 * u2) := by rw [← hau2]; grind
    have : 0 < u2 * u2 := Int.mul_pos hu2 hu2
    have : 0 ≤ u1 * u1 := sq_nonneg_v3 u1
    omega
  have hv_sq : v1 * v1 < v2 * v2 := by
    let av : Int := if 0 ≤ v1 then v1 else -v1
    have h441 : (21 * av) * (21 * av) < (20 * v2) * (20 * v2) :=
      sq_lt_of_lt_v3 (21 * av) (20 * v2) (by dsimp [av]; split <;> omega)
        (by dsimp [av]; split <;> omega)
    have hav2 : av * av = v1 * v1 := by dsimp [av]; split <;> grind
    have : 441 * (v1 * v1) < 400 * (v2 * v2) := by rw [← hav2]; grind
    have : 0 < v2 * v2 := Int.mul_pos hv2 hv2
    have : 0 ≤ v1 * v1 := sq_nonneg_v3 v1
    omega
  let P : Int := 20 * u2 + 21 * u1
  let Q : Int := 20 * u2 - 21 * u1
  let R : Int := 20 * v2 + 21 * v1
  let S : Int := 20 * v2 - 21 * v1
  have hPR : 0 < P * R := Int.mul_pos (by omega) (by omega)
  have hQS : 0 < Q * S := Int.mul_pos (by omega) (by omega)
  have : 0 < u2 * v2 := Int.mul_pos hu2 hv2
  have h882 : 882 * (u1 * v1 + u2 * v2) = P * R + Q * S + 82 * (u2 * v2) := by
    dsimp [P, Q, R, S]; grind
  exact ⟨by omega, hu_sq, hv_sq⟩

private theorem abcd_cross_diff_sq_le (a b c d : Int)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hadbc : a * d ≤ b * c) :
    (b * d - a * c) * (b * d - a * c) ≤ (b * b - a * a) * (d * d) := by
  have h1 : a * (d * d) ≤ b * c * d := by
    have hm := Int.mul_le_mul_of_nonneg_right hadbc (by omega : 0 ≤ d)
    grind
  have h2 : a * (c * c) ≤ b * c * d := by
    have hc1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
    have hm1 : a * c * c ≤ b * c * c := Int.mul_le_mul_of_nonneg_right hc1 hc
    have hm2 : b * c * c ≤ b * c * d :=
      Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg (by omega) hc)
    grind
  have hsum : a * (d * d + c * c) ≤ 2 * b * c * d := by grind
  have h3 : a * a * (d * d + c * c) ≤ 2 * a * b * c * d := by
    have hm := Int.mul_le_mul_of_nonneg_left hsum ha
    grind
  grind

private theorem belt_20_21_29_general_excl (Mn Md Kn Kd a b c d u1 u2 v1 v2 : Int)
    (hMd : 0 < Md) (hKd : 0 < Kd) (hMn : 0 < Mn) (hKn : 0 < Kn)
    (hKeff : Kn * Md ≤ Mn * Kd)
    (hCaseB_lt : 841 * Mn * Kn < 800 * Md * Kd)
    (hCaseA_lt : Mn * Kn < Md * Kd)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsu_bd : Md * (a * a + b * b) ≤ Mn * (u1 * u1 + u2 * u2))
    (hsv_bd : Md * (c * c + d * d) ≤ Mn * (v1 * v1 + v2 * v2))
    (hdu_bd : b * b ≤ a * a ∨ Kd * (b * b - a * a) ≤ Kn * (u1 * u1 - u2 * u2))
    (hdv_bd : d * d ≤ c * c ∨ Kd * (d * d - c * c) ≤ Kn * (v1 * v1 - v2 * v2))
    (hsame_sec : pythSector20_21 u1 u2 = pythSector20_21 v1 v2)
    (huU : upperHalf2 u1 u2 = true) (hvU : upperHalf2 v1 v2 = true) :
    (a * c - b * d) + (u1 * v1 + u2 * v2) ≠ 0 := by
  have hur_p : 0 < u1 * u1 + u2 * u2 := upperHalf2_norm_pos u1 u2 huU
  have hvr_p : 0 < v1 * v1 + v2 * v2 := upperHalf2_norm_pos v1 v2 hvU
  have hSec_prop :
      (0 < u1 * v1 + u2 * v2) ∧
      ((u1 * u1 < u2 * u2 ∧ v1 * v1 < v2 * v2) ∨
        (0 ≤ u1 * v1 ∧ 0 ≤ u2 * v2 ∧
         400 * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) ≤
           841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)))) := by
    have hu2_ge : 0 ≤ u2 := by
      unfold upperHalf2 at huU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at huU
      omega
    have hv2_ge : 0 ≤ v2 := by
      unfold upperHalf2 at hvU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvU
      omega
    unfold pythSector20_21 at hsame_sec
    by_cases hp0 : 0 ≤ u2 ∧ 20 * u2 ≤ 21 * u1
    · have hb0 : (decide (0 ≤ u2) && decide (20 * u2 ≤ 21 * u1)) = true := by
        simp [hp0.1, hp0.2]
      by_cases hq0 : 0 ≤ v2 ∧ 20 * v2 ≤ 21 * v1
      · have hdot := pyth20_21_sector0_dot_lb u1 u2 v1 v2 hp0.1 hp0.2 hq0.1 hq0.2
        have hpos_r : 0 < u1 * v1 + u2 * v2 := by
          have h841p : 0 < 841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
            have := Int.mul_pos hur_p hvr_p; omega
          apply Classical.byContradiction; intro h0
          have hz : u1 * v1 + u2 * v2 = 0 := by omega
          rw [hz] at h841p; omega
        exact ⟨hpos_r, Or.inr ⟨hdot.2.1, hdot.2.2.1, hdot.2.2.2⟩⟩
      · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = false := by
          rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
        rw [ite_eq_left hb0, ite_eq_right (bool_ne_true_of_eq_false hqb0)] at hsame_sec
        split at hsame_sec <;> omega
    · have hb0 : (decide (0 ≤ u2) && decide (20 * u2 ≤ 21 * u1)) = false := by
        rw [decide_eq_true hu2_ge, decide_eq_false (by omega)]; rfl
      by_cases hq0 : 0 ≤ v2 ∧ 20 * v2 ≤ 21 * v1
      · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = true := by
          simp [hq0.1, hq0.2]
        rw [ite_eq_right (bool_ne_true_of_eq_false hb0), ite_eq_left hqb0] at hsame_sec
        split at hsame_sec <;> omega
      · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = false := by
          rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
        rw [ite_eq_right (bool_ne_true_of_eq_false hb0),
            ite_eq_right (bool_ne_true_of_eq_false hqb0)] at hsame_sec
        by_cases hp2 : 0 ≤ u2 ∧ 20 * u2 ≤ -(21 * u1)
        · have hb2 : (decide (0 ≤ u2) && decide (20 * u2 ≤ -(21 * u1))) = true := by
            simp [hp2.1, hp2.2]
          by_cases hq2 : 0 ≤ v2 ∧ 20 * v2 ≤ -(21 * v1)
          · have hdot := pyth20_21_sector0_dot_lb (-u1) u2 (-v1) v2 hp2.1 (by omega) hq2.1 (by omega)
            have h1 : (-u1) * (-v1) + u2 * v2 = u1 * v1 + u2 * v2 := by grind
            have h2 : (-u1) * (-u1) + u2 * u2 = u1 * u1 + u2 * u2 := by grind
            have h3 : (-v1) * (-v1) + v2 * v2 = v1 * v1 + v2 * v2 := by grind
            have h4 : (-u1) * (-v1) = u1 * v1 := by grind
            rw [h1, h2, h3, h4] at hdot
            have hpos_r : 0 < u1 * v1 + u2 * v2 := by
              have h841p : 0 < 841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
                have := Int.mul_pos hur_p hvr_p; omega
              apply Classical.byContradiction; intro h0
              have hz : u1 * v1 + u2 * v2 = 0 := by omega
              rw [hz] at h841p; omega
            exact ⟨hpos_r, Or.inr ⟨hdot.2.1, hdot.2.2.1, hdot.2.2.2⟩⟩
          · have hqb2 : (decide (0 ≤ v2) && decide (20 * v2 ≤ -(21 * v1))) = false := by
              rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
            rw [ite_eq_left hb2, ite_eq_right (bool_ne_true_of_eq_false hqb2)] at hsame_sec; omega
        · have hb2 : (decide (0 ≤ u2) && decide (20 * u2 ≤ -(21 * u1))) = false := by
            rw [decide_eq_true hu2_ge, decide_eq_false (by omega)]; rfl
          by_cases hq2 : 0 ≤ v2 ∧ 20 * v2 ≤ -(21 * v1)
          · have hqb2 : (decide (0 ≤ v2) && decide (20 * v2 ≤ -(21 * v1))) = true := by
              simp [hq2.1, hq2.2]
            rw [ite_eq_right (bool_ne_true_of_eq_false hb2), ite_eq_left hqb2] at hsame_sec; omega
          · have hu2_pos : 0 < u2 := by
              rcases Int.lt_or_eq_of_le hu2_ge with hx | rfl
              · exact hx
              · omega
            have hv2_pos : 0 < v2 := by
              rcases Int.lt_or_eq_of_le hv2_ge with hx | rfl
              · exact hx
              · omega
            have hmid := pyth20_21_sector1_dot_pos u1 u2 v1 v2
              hu2_pos (by omega) (by omega) hv2_pos (by omega) (by omega)
            exact ⟨hmid.1, Or.inl ⟨hmid.2.1, hmid.2.2⟩⟩
  rcases Int.le_total (b * d) (a * c) with hbd_le | hbd_gt
  · omega
  · have hS_lt_r : (b * d - a * c) * (b * d - a * c) <
        (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) := by
      rcases hSec_prop.2 with ⟨hu12, hv12⟩ | ⟨huv1_nn, huv2_nn, hcos_sq⟩
      · have hb_le : b * b ≤ a * a := by
          rcases hdu_bd with h | h
          · exact h
          · have hkn_neg : Kn * (u1 * u1 - u2 * u2) < 0 := mul_pos_of_pos_of_neg_v3 hKn (by omega)
            have hkd_neg : Kd * (b * b - a * a) < 0 := by omega
            by_cases hle : b * b ≤ a * a
            · exact hle
            · exfalso; have := (Int.mul_nonneg (by omega : 0 ≤ Kd) (by omega : 0 ≤ b * b - a * a)); omega
        have hd_le : d * d ≤ c * c := by
          rcases hdv_bd with h | h
          · exact h
          · have hkn_neg : Kn * (v1 * v1 - v2 * v2) < 0 := mul_pos_of_pos_of_neg_v3 hKn (by omega)
            have hkd_neg : Kd * (d * d - c * c) < 0 := by omega
            by_cases hle : d * d ≤ c * c
            · exact hle
            · exfalso; have := Int.mul_nonneg (by omega : 0 ≤ Kd) (by omega : 0 ≤ d * d - c * c); omega
        have hm := Int.mul_le_mul (sq_le_imp_le_v3 b a hb ha hb_le) (sq_le_imp_le_v3 d c hd hc hd_le) hd ha
        have hzero : b * d - a * c = 0 := by omega
        rw [hzero, Int.mul_zero]
        exact Int.mul_pos hSec_prop.1 hSec_prop.1
      · by_cases hb_le : b * b ≤ a * a <;> by_cases hd_le : d * d ≤ c * c
        · have hm := Int.mul_le_mul (sq_le_imp_le_v3 b a hb ha hb_le) (sq_le_imp_le_v3 d c hd hc hd_le) hd ha
          have hzero : b * d - a * c = 0 := by omega
          rw [hzero, Int.mul_zero]
          exact Int.mul_pos hSec_prop.1 hSec_prop.1
        · -- Case B_uv: b <= a, c < d
          have hba := sq_le_imp_le_v3 b a hb ha hb_le
          have hcd : c ≤ d := sq_le_imp_le_v3 c d hc hd (by omega)
          have hdiff : b * d - a * c ≤ (d - c) * b := by
            have := Int.mul_le_mul_of_nonneg_right hba hc; grind
          have hsq1 : (b * d - a * c) * (b * d - a * c) ≤ (d - c) * (d - c) * (b * b) := by
            have := Int.mul_le_mul hdiff hdiff (by omega : 0 ≤ b * d - a * c) (Int.mul_nonneg (by omega) hb)
            grind
          have hsq2 : (d - c) * (d - c) ≤ d * d - c * c := by
            have := Int.mul_nonneg hc (by omega : 0 ≤ d - c); grind
          have hsq3 : (b * d - a * c) * (b * d - a * c) ≤ (d * d - c * c) * (b * b) :=
            Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_right hsq2 (sq_nonneg_v3 b))
          have hdv_r : Kd * (d * d - c * c) ≤ Kn * (v1 * v1 + v2 * v2) := by
            rcases hdv_bd with h | h
            · omega
            · have hkv : 0 ≤ Kn * (v2 * v2) := Int.mul_nonneg (by omega) (sq_nonneg_v3 v2)
              have hsp : Kn * (v1 * v1 + v2 * v2) - Kn * (v1 * v1 - v2 * v2) = 2 * (Kn * (v2 * v2)) := by grind
              omega
          have hbu_r : 2 * Md * (b * b) ≤ Mn * (u1 * u1 + u2 * u2) := by
            have h2bb : 2 * (b * b) ≤ a * a + b * b := by omega
            have hm := Int.mul_le_mul_of_nonneg_left h2bb (by omega : 0 ≤ Md)
            have h2eq : Md * (2 * (b * b)) = 2 * Md * (b * b) := by grind
            omega
          have hprod : 2 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) := by
            have hm1 := Int.mul_le_mul_of_nonneg_left hsq3 (Int.mul_nonneg (by omega : 0 ≤ 2 * Md) (by omega : 0 ≤ Kd))
            have hm2 := Int.mul_le_mul hdv_r hbu_r (Int.mul_nonneg (by omega : 0 ≤ 2 * Md) (sq_nonneg_v3 b))
              (Int.mul_nonneg (by omega : 0 ≤ Kn) (by omega))
            have hL : 2 * Md * Kd * ((d * d - c * c) * (b * b)) =
                (Kd * (d * d - c * c)) * (2 * Md * (b * b)) := by grind
            have hR : (Kn * (v1 * v1 + v2 * v2)) * (Mn * (u1 * u1 + u2 * u2)) =
                Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) := by grind
            omega
          have h800 : 800 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
            have hm1 := Int.mul_le_mul_of_nonneg_left hprod (by omega : (0 : Int) ≤ 400)
            have hm2 := Int.mul_le_mul_of_nonneg_left hcos_sq (Int.mul_nonneg (by omega : 0 ≤ Mn) (by omega : 0 ≤ Kn))
            have hL : 400 * (2 * Md * Kd * ((b * d - a * c) * (b * d - a * c))) =
                800 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) := by grind
            have hM1 : 400 * (Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2))) =
                (Mn * Kn) * (400 * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2))) := by grind
            have hR : (Mn * Kn) * (841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2))) =
                841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by grind
            omega
          have hgap : (800 * Md * Kd - 841 * Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) > 0 :=
            Int.mul_pos (by omega) (Int.mul_pos hSec_prop.1 hSec_prop.1)
          by_cases hlt : (b * d - a * c) * (b * d - a * c) < (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)
          · exact hlt
          · exfalso
            have hm := Int.mul_le_mul_of_nonneg_left (by omega : (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤
              (b * d - a * c) * (b * d - a * c)) (Int.mul_nonneg (by omega : 0 ≤ 800 * Md) (by omega : 0 ≤ Kd))
            have hsub : 800 * Md * Kd * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) -
                841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) =
                (800 * Md * Kd - 841 * Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by grind
            omega
        · -- Case B_vu: a < b, d <= c
          have hdc := sq_le_imp_le_v3 d c hd hc hd_le
          have hab : a ≤ b := sq_le_imp_le_v3 a b ha hb (by omega)
          have hdiff : b * d - a * c ≤ (b - a) * d := by
            have := Int.mul_le_mul_of_nonneg_right hdc ha; grind
          have hsq1 : (b * d - a * c) * (b * d - a * c) ≤ (b - a) * (b - a) * (d * d) := by
            have := Int.mul_le_mul hdiff hdiff (by omega : 0 ≤ b * d - a * c) (Int.mul_nonneg (by omega) hd)
            grind
          have hsq2 : (b - a) * (b - a) ≤ b * b - a * a := by
            have := Int.mul_nonneg ha (by omega : 0 ≤ b - a); grind
          have hsq3 : (b * d - a * c) * (b * d - a * c) ≤ (b * b - a * a) * (d * d) :=
            Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_right hsq2 (sq_nonneg_v3 d))
          have hdu_r : Kd * (b * b - a * a) ≤ Kn * (u1 * u1 + u2 * u2) := by
            rcases hdu_bd with h | h
            · omega
            · have hku : 0 ≤ Kn * (u2 * u2) := Int.mul_nonneg (by omega) (sq_nonneg_v3 u2)
              have hsp : Kn * (u1 * u1 + u2 * u2) - Kn * (u1 * u1 - u2 * u2) = 2 * (Kn * (u2 * u2)) := by grind
              omega
          have hdv_r : 2 * Md * (d * d) ≤ Mn * (v1 * v1 + v2 * v2) := by
            have h2dd : 2 * (d * d) ≤ c * c + d * d := by omega
            have hm := Int.mul_le_mul_of_nonneg_left h2dd (by omega : 0 ≤ Md)
            have h2eq : Md * (2 * (d * d)) = 2 * Md * (d * d) := by grind
            omega
          have hprod : 2 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) := by
            have hm1 := Int.mul_le_mul_of_nonneg_left hsq3 (Int.mul_nonneg (by omega : 0 ≤ 2 * Md) (by omega : 0 ≤ Kd))
            have hm2 := Int.mul_le_mul hdu_r hdv_r (Int.mul_nonneg (by omega : 0 ≤ 2 * Md) (sq_nonneg_v3 d))
              (Int.mul_nonneg (by omega : 0 ≤ Kn) (by omega))
            have hL : 2 * Md * Kd * ((b * b - a * a) * (d * d)) =
                (Kd * (b * b - a * a)) * (2 * Md * (d * d)) := by grind
            have hR : (Kn * (u1 * u1 + u2 * u2)) * (Mn * (v1 * v1 + v2 * v2)) =
                Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2)) := by grind
            omega
          have h800 : 800 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
            have hm1 := Int.mul_le_mul_of_nonneg_left hprod (by omega : (0 : Int) ≤ 400)
            have hm2 := Int.mul_le_mul_of_nonneg_left hcos_sq (Int.mul_nonneg (by omega : 0 ≤ Mn) (by omega : 0 ≤ Kn))
            have hL : 400 * (2 * Md * Kd * ((b * d - a * c) * (b * d - a * c))) =
                800 * Md * Kd * ((b * d - a * c) * (b * d - a * c)) := by grind
            have hM1 : 400 * (Mn * Kn * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2))) =
                (Mn * Kn) * (400 * ((u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2))) := by grind
            have hR : (Mn * Kn) * (841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2))) =
                841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by grind
            omega
          have hgap : (800 * Md * Kd - 841 * Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) > 0 :=
            Int.mul_pos (by omega) (Int.mul_pos hSec_prop.1 hSec_prop.1)
          by_cases hlt : (b * d - a * c) * (b * d - a * c) < (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)
          · exact hlt
          · exfalso
            have hm := Int.mul_le_mul_of_nonneg_left (by omega : (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤
              (b * d - a * c) * (b * d - a * c)) (Int.mul_nonneg (by omega : 0 ≤ 800 * Md) (by omega : 0 ≤ Kd))
            have hsub : 800 * Md * Kd * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) -
                841 * Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) =
                (800 * Md * Kd - 841 * Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by grind
            omega
        · -- Case A (strict a^2 < b^2 and c^2 < d^2)
          have hab := sq_le_imp_le_v3 a b ha hb (by omega)
          have hcd := sq_le_imp_le_v3 c d hc hd (by omega)
          have hdu_e : Kd * (b * b - a * a) ≤ Kn * (u1 * u1 - u2 * u2) := by
            rcases hdu_bd with h | h
            · omega
            · exact h
          have hdv_e : Kd * (d * d - c * c) ≤ Kn * (v1 * v1 - v2 * v2) := by
            rcases hdv_bd with h | h
            · omega
            · exact h
          have hu12 : u2 * u2 ≤ u1 * u1 := by
            have : 0 ≤ Kd * (b * b - a * a) := Int.mul_nonneg (by omega) (by omega)
            by_cases hle : u2 * u2 ≤ u1 * u1
            · exact hle
            · exfalso; have := mul_pos_of_pos_of_neg_v3 hKn (by omega : u1 * u1 - u2 * u2 < 0); omega
          have hv12 : v2 * v2 ≤ v1 * v1 := by
            have : 0 ≤ Kd * (d * d - c * c) := Int.mul_nonneg (by omega) (by omega)
            by_cases hle : v2 * v2 ≤ v1 * v1
            · exact hle
            · exfalso; have := mul_pos_of_pos_of_neg_v3 hKn (by omega : v1 * v1 - v2 * v2 < 0); omega
          have huv_sq_le : (u1 * v1) * (u1 * v1) ≤ (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) := by
            have hm := Int.mul_le_mul_of_nonneg_left (by omega : u1 * v1 ≤ u1 * v1 + u2 * v2) huv1_nn
            have hm2 := Int.mul_le_mul_of_nonneg_right (by omega : u1 * v1 ≤ u1 * v1 + u2 * v2)
              (by omega : 0 ≤ u1 * v1 + u2 * v2)
            omega
          have h_u1v1_step : ∀ (x y r s p1 p2 q1 q2 : Int),
              0 ≤ x → x ≤ y → 0 ≤ r → r ≤ s → x * s ≤ y * r →
              Kd * (y * y - x * x) ≤ Kn * (p1 * p1 - p2 * p2) →
              Kd * (s * s - r * r) ≤ Kn * (q1 * q1 - q2 * q2) →
              Md * (r * r + s * s) ≤ Mn * (q1 * q1 + q2 * q2) →
              p2 * p2 ≤ p1 * p1 → q2 * q2 ≤ q1 * q1 →
              Md * Kd * ((y * s - x * r) * (y * s - x * r)) ≤ Mn * Kn * ((p1 * q1) * (p1 * q1)) := by
            intro x y r s p1 p2 q1 q2 hx hxy hr hrs hcr hx_bd hs_bd hs_tot hp12 hq12
            have hcross := abcd_cross_diff_sq_le x y r s hx hxy hr hrs hcr
            have hdiff_le : Kd * (y * y - x * x) ≤ Kn * (p1 * p1) := by
              have hk0 : 0 ≤ Kn * (p2 * p2) := (Int.mul_nonneg (by omega) (sq_nonneg_v3 p2))
              have hsp : Kn * (p1 * p1 - p2 * p2) = Kn * (p1 * p1) - Kn * (p2 * p2) := by grind
              omega
            have h2md_sq : Md * (s * s) ≤ Mn * (q1 * q1) := by
              have h1 := Int.mul_le_mul_of_nonneg_left hs_bd (by omega : 0 ≤ Md)
              have h2 := Int.mul_le_mul_of_nonneg_left hs_tot (by omega : 0 ≤ Kd)
              have hsum_bd : 2 * Md * Kd * (s * s) ≤
                  (Md * Kn + Kd * Mn) * (q1 * q1) + (Kd * Mn - Md * Kn) * (q2 * q2) := by
                have hL : 2 * Md * Kd * (s * s) =
                    Md * (Kd * (s * s - r * r)) + Kd * (Md * (r * r + s * s)) := by grind
                have hR : (Md * Kn + Kd * Mn) * (q1 * q1) + (Kd * Mn - Md * Kn) * (q2 * q2) =
                    Md * (Kn * (q1 * q1 - q2 * q2)) + Kd * (Mn * (q1 * q1 + q2 * q2)) := by grind
                omega
              have hKeff' : Md * Kn ≤ Kd * Mn := by have := hKeff; grind
              have hq2_bd : (Kd * Mn - Md * Kn) * (q2 * q2) ≤ (Kd * Mn - Md * Kn) * (q1 * q1) :=
                Int.mul_le_mul_of_nonneg_left hq12 (by omega)
              have htot_kd : (2 * Kd) * (Md * (s * s)) ≤ (2 * Kd) * (Mn * (q1 * q1)) := by
                have hL : (2 * Kd) * (Md * (s * s)) = 2 * Md * Kd * (s * s) := by grind
                have hR : (2 * Kd) * (Mn * (q1 * q1)) =
                    (Md * Kn + Kd * Mn) * (q1 * q1) + (Kd * Mn - Md * Kn) * (q1 * q1) := by grind
                omega
              exact le_of_mul_pos_left_v3 (2 * Kd) _ _ (by omega) htot_kd
            have hprod := Int.mul_le_mul hdiff_le h2md_sq (Int.mul_nonneg (by omega : 0 ≤ Md) (sq_nonneg_v3 s))
              (Int.mul_nonneg (by omega : 0 ≤ Kn) (sq_nonneg_v3 p1))
            have hmul := Int.mul_le_mul_of_nonneg_left hcross (Int.mul_nonneg (by omega : 0 ≤ Md) (by omega : 0 ≤ Kd))
            have hL : Md * Kd * ((s * s - r * r) * 0 + (y * y - x * x) * (s * s)) =
                (Kd * (y * y - x * x)) * (Md * (s * s)) := by grind
            have hR : (Kn * (p1 * p1)) * (Mn * (q1 * q1)) = Mn * Kn * ((p1 * q1) * (p1 * q1)) := by grind
            have hL2 : Md * Kd * ((y * y - x * x) * (s * s)) = (Kd * (y * y - x * x)) * (Md * (s * s)) := by grind
            rw [← hL2] at hprod; rw [hR] at hprod; exact Int.le_trans hmul hprod
          have hstep : Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              Mn * Kn * ((u1 * v1) * (u1 * v1)) := by
            rcases Int.le_total (a * d) (b * c) with hbc | had
            · exact h_u1v1_step a b c d u1 u2 v1 v2 ha hab hc hcd hbc hdu_e hdv_e hsv_bd hu12 hv12
            · have := h_u1v1_step c d a b v1 v2 u1 u2 hc hcd ha hab (by grind) hdv_e hdu_e hsu_bd hv12 hu12
              have h1 : (d * b - c * a) * (d * b - c * a) = (b * d - a * c) * (b * d - a * c) := by grind
              have h2 : (v1 * u1) * (v1 * u1) = (u1 * v1) * (u1 * v1) := by grind
              rw [h1, h2] at this; exact this
          have hfull_A : Md * Kd * ((b * d - a * c) * (b * d - a * c)) ≤
              Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
            have := Int.mul_le_mul_of_nonneg_left huv_sq_le (Int.mul_nonneg (by omega : 0 ≤ Mn) (by omega : 0 ≤ Kn))
            omega
          have hgap : (Md * Kd - Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) > 0 :=
            Int.mul_pos (by omega) (Int.mul_pos hSec_prop.1 hSec_prop.1)
          by_cases hlt : (b * d - a * c) * (b * d - a * c) < (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)
          · exact hlt
          · exfalso
            have := Int.mul_le_mul_of_nonneg_left (by omega : (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤
              (b * d - a * c) * (b * d - a * c)) (Int.mul_nonneg (by omega : 0 ≤ Md) (by omega : 0 ≤ Kd))
            have hsub : Md * Kd * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) -
                Mn * Kn * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) =
                (Md * Kd - Mn * Kn) * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by grind
            omega
    have hlt_abs : b * d - a * c < u1 * v1 + u2 * v2 :=
      sq_lt_imp_lt_v3 (b * d - a * c) (u1 * v1 + u2 * v2) (by omega) (by omega) hS_lt_r
    omega

private theorem pythSector20_21_dot_pos (u1 u2 v1 v2 : Int)
    (huU : upperHalf2 u1 u2 = true) (hvU : upperHalf2 v1 v2 = true)
    (hsec : pythSector20_21 u1 u2 = pythSector20_21 v1 v2) :
    0 < u1 * v1 + u2 * v2 := by
  have hur_p : 0 < u1 * u1 + u2 * u2 := upperHalf2_norm_pos u1 u2 huU
  have hvr_p : 0 < v1 * v1 + v2 * v2 := upperHalf2_norm_pos v1 v2 hvU
  have hu2_ge : 0 ≤ u2 := by
    unfold upperHalf2 at huU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at huU
    omega
  have hv2_ge : 0 ≤ v2 := by
    unfold upperHalf2 at hvU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvU
    omega
  unfold pythSector20_21 at hsec
  by_cases hp0 : 0 ≤ u2 ∧ 20 * u2 ≤ 21 * u1
  · have hb0 : (decide (0 ≤ u2) && decide (20 * u2 ≤ 21 * u1)) = true := by simp [hp0.1, hp0.2]
    by_cases hq0 : 0 ≤ v2 ∧ 20 * v2 ≤ 21 * v1
    · have hdot := pyth20_21_sector0_dot_lb u1 u2 v1 v2 hp0.1 hp0.2 hq0.1 hq0.2
      have h841p : 0 < 841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
        have := Int.mul_pos hur_p hvr_p; omega
      apply Classical.byContradiction; intro h0
      have hz : u1 * v1 + u2 * v2 = 0 := by omega
      rw [hz] at h841p; omega
    · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = false := by
        rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
      rw [ite_eq_left hb0, ite_eq_right (bool_ne_true_of_eq_false hqb0)] at hsec
      split at hsec <;> omega
  · have hb0 : (decide (0 ≤ u2) && decide (20 * u2 ≤ 21 * u1)) = false := by
      rw [decide_eq_true hu2_ge, decide_eq_false (by omega)]; rfl
    by_cases hq0 : 0 ≤ v2 ∧ 20 * v2 ≤ 21 * v1
    · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = true := by simp [hq0.1, hq0.2]
      rw [ite_eq_right (bool_ne_true_of_eq_false hb0), ite_eq_left hqb0] at hsec
      split at hsec <;> omega
    · have hqb0 : (decide (0 ≤ v2) && decide (20 * v2 ≤ 21 * v1)) = false := by
        rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
      rw [ite_eq_right (bool_ne_true_of_eq_false hb0),
          ite_eq_right (bool_ne_true_of_eq_false hqb0)] at hsec
      by_cases hp2 : 0 ≤ u2 ∧ 20 * u2 ≤ -(21 * u1)
      · have hb2 : (decide (0 ≤ u2) && decide (20 * u2 ≤ -(21 * u1))) = true := by simp [hp2.1, hp2.2]
        by_cases hq2 : 0 ≤ v2 ∧ 20 * v2 ≤ -(21 * v1)
        · have hdot := pyth20_21_sector0_dot_lb (-u1) u2 (-v1) v2 hp2.1 (by omega) hq2.1 (by omega)
          have h1 : (-u1) * (-v1) + u2 * v2 = u1 * v1 + u2 * v2 := by grind
          have h2 : (-u1) * (-u1) + u2 * u2 = u1 * u1 + u2 * u2 := by grind
          have h3 : (-v1) * (-v1) + v2 * v2 = v1 * v1 + v2 * v2 := by grind
          rw [h1, h2, h3] at hdot
          have h841p : 0 < 841 * ((u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2)) := by
            have := Int.mul_pos hur_p hvr_p; omega
          apply Classical.byContradiction; intro h0
          have hz : u1 * v1 + u2 * v2 = 0 := by omega
          rw [hz] at h841p; omega
        · have hqb2 : (decide (0 ≤ v2) && decide (20 * v2 ≤ -(21 * v1))) = false := by
            rw [decide_eq_true hv2_ge, decide_eq_false (by omega)]; rfl
          rw [ite_eq_left hb2, ite_eq_right (bool_ne_true_of_eq_false hqb2)] at hsec; omega
      · have hb2 : (decide (0 ≤ u2) && decide (20 * u2 ≤ -(21 * u1))) = false := by
          rw [decide_eq_true hu2_ge, decide_eq_false (by omega)]; rfl
        by_cases hq2 : 0 ≤ v2 ∧ 20 * v2 ≤ -(21 * v1)
        · have hqb2 : (decide (0 ≤ v2) && decide (20 * v2 ≤ -(21 * v1))) = true := by simp [hq2.1, hq2.2]
          rw [ite_eq_right (bool_ne_true_of_eq_false hb2), ite_eq_left hqb2] at hsec; omega
        · have hu2_pos : 0 < u2 := by
            rcases Int.lt_or_eq_of_le hu2_ge with hx | rfl
            · exact hx
            · omega
          have hv2_pos : 0 < v2 := by
            rcases Int.lt_or_eq_of_le hv2_ge with hx | rfl
            · exact hx
            · omega
          exact (pyth20_21_sector1_dot_pos u1 u2 v1 v2
            hu2_pos (by omega) (by omega) hv2_pos (by omega) (by omega)).1

private theorem belt_20_21_29_full (Mn Md Kn Kd : Int) (tu tv : Vec4Z)
    (hMd : 0 < Md) (hKd : 0 < Kd) (hMn : 0 < Mn) (hKn : 0 < Kn)
    (hKeff : Kn * Md ≤ Mn * Kd)
    (hCaseB_lt : 841 * Mn * Kn < 800 * Md * Kd)
    (hCaseA_lt : Mn * Kn < Md * Kd)
    (hu0 : 0 ≤ tu.x0) (hv0 : 0 ≤ tv.x0)
    (hru_pos : 0 < tu.x1 * tu.x1 + tu.x2 * tu.x2)
    (hrv_pos : 0 < tv.x1 * tv.x1 + tv.x2 * tv.x2)
    (hsu_bd : Md * (tu.x0 * tu.x0 + tu.x3 * tu.x3) ≤ Mn * (tu.x1 * tu.x1 + tu.x2 * tu.x2))
    (hsv_bd : Md * (tv.x0 * tv.x0 + tv.x3 * tv.x3) ≤ Mn * (tv.x1 * tv.x1 + tv.x2 * tv.x2))
    (hdu_bd : tu.x3 * tu.x3 ≤ tu.x0 * tu.x0 ∨ Kd * (tu.x3 * tu.x3 - tu.x0 * tu.x0) ≤ Kn * (tu.x1 * tu.x1 - tu.x2 * tu.x2))
    (hdv_bd : tv.x3 * tv.x3 ≤ tv.x0 * tv.x0 ∨ Kd * (tv.x3 * tv.x3 - tv.x0 * tv.x0) ≤ Kn * (tv.x1 * tv.x1 - tv.x2 * tv.x2))
    (hbranch : (if upperHalf2 tu.x1 tu.x2 then pythSector20_21 tu.x1 tu.x2 else 3 + pythSector20_21 (-tu.x1) (-tu.x2)) =
               (if upperHalf2 tv.x1 tv.x2 then pythSector20_21 tv.x1 tv.x2 else 3 + pythSector20_21 (-tv.x1) (-tv.x2))) :
    dot4 tu tv ≠ 0 := by
  let a := tu.x0
  let b := if 0 ≤ tu.x3 then tu.x3 else -tu.x3
  let c := tv.x0
  let d := if 0 ≤ tv.x3 then tv.x3 else -tv.x3
  have ha_nn : 0 ≤ a := hu0
  have hc_nn : 0 ≤ c := hv0
  have hb_nn : 0 ≤ b := by dsimp [b]; split <;> omega
  have hd_nn : 0 ≤ d := by dsimp [d]; split <;> omega
  have hb2 : b * b = tu.x3 * tu.x3 := by dsimp [b]; split <;> grind
  have hd2 : d * d = tv.x3 * tv.x3 := by dsimp [d]; split <;> grind
  have hsu_bd' : Md * (a * a + b * b) ≤ Mn * (tu.x1 * tu.x1 + tu.x2 * tu.x2) := by rw [hb2]; exact hsu_bd
  have hsv_bd' : Md * (c * c + d * d) ≤ Mn * (tv.x1 * tv.x1 + tv.x2 * tv.x2) := by rw [hd2]; exact hsv_bd
  have hdu_bd' : b * b ≤ a * a ∨ Kd * (b * b - a * a) ≤ Kn * (tu.x1 * tu.x1 - tu.x2 * tu.x2) := by
    rw [hb2]; exact hdu_bd
  have hdv_bd' : d * d ≤ c * c ∨ Kd * (d * d - c * c) ≤ Kn * (tv.x1 * tv.x1 - tv.x2 * tv.x2) := by
    rw [hd2]; exact hdv_bd
  have htu_r_nz : tu.x1 ≠ 0 ∨ tu.x2 ≠ 0 := by
    by_cases h1 : tu.x1 = 0
    · right; intro h2; rw [h1, h2] at hru_pos; omega
    · exact Or.inl h1
  have htv_r_nz : tv.x1 ≠ 0 ∨ tv.x2 ≠ 0 := by
    by_cases h1 : tv.x1 = 0
    · right; intro h2; rw [h1, h2] at hrv_pos; omega
    · exact Or.inl h1
  have hs_cases : (0 ≤ tu.x0 * tv.x0 + tu.x3 * tv.x3) ∨
      tu.x0 * tv.x0 + tu.x3 * tv.x3 = a * c - b * d := by
    rcases Int.le_total 0 (tu.x3 * tv.x3) with hp | hn
    · left; exact Int.add_nonneg (Int.mul_nonneg hu0 hv0) hp
    · right
      dsimp [a, b, c, d]
      by_cases h3u : 0 ≤ tu.x3 <;> by_cases h3v : 0 ≤ tv.x3
      · have := Int.mul_nonneg h3u h3v
        have : tu.x3 * tv.x3 = 0 := by omega
        rw [ite_eq_left h3u, ite_eq_left h3v]; omega
      · rw [ite_eq_left h3u, ite_eq_right h3v]; grind
      · rw [ite_eq_right h3u, ite_eq_left h3v]; grind
      · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : tu.x3 ≤ 0) (by omega : tv.x3 ≤ 0)
        have : tu.x3 * tv.x3 = 0 := by omega
        rw [ite_eq_right h3u, ite_eq_right h3v]; grind
  by_cases huU : upperHalf2 tu.x1 tu.x2
  · have hvU : upperHalf2 tv.x1 tv.x2 = true := by
      rw [ite_eq_left huU] at hbranch
      apply Classical.byContradiction; intro hnv
      have hbf : upperHalf2 tv.x1 tv.x2 = false := by
        cases hb : upperHalf2 tv.x1 tv.x2; rfl; rw [hb] at hnv; exact absurd rfl hnv
      rw [ite_eq_right (bool_ne_true_of_eq_false hbf)] at hbranch
      have := pythSector20_21_lt_three tu.x1 tu.x2
      omega
    rw [ite_eq_left huU, ite_eq_left hvU] at hbranch
    rcases hs_cases with hs_nn | hs_opp
    · have hr := pythSector20_21_dot_pos tu.x1 tu.x2 tv.x1 tv.x2 huU hvU hbranch
      unfold dot4; omega
    · have hex := belt_20_21_29_general_excl Mn Md Kn Kd a b c d tu.x1 tu.x2 tv.x1 tv.x2
        hMd hKd hMn hKn hKeff hCaseB_lt hCaseA_lt ha_nn hb_nn hc_nn hd_nn
        hsu_bd' hsv_bd' hdu_bd' hdv_bd' hbranch huU hvU
      unfold dot4; rw [← hs_opp] at hex; omega
  · have huUf : upperHalf2 tu.x1 tu.x2 = false := by
      cases hb : upperHalf2 tu.x1 tu.x2; rfl; rw [hb] at huU; exact absurd rfl huU
    have hvUf : upperHalf2 tv.x1 tv.x2 = false := by
      rw [ite_eq_right huU] at hbranch
      by_cases hvt : upperHalf2 tv.x1 tv.x2 = true
      · rw [ite_eq_left hvt] at hbranch
        have := pythSector20_21_lt_three tv.x1 tv.x2
        omega
      · cases hb : upperHalf2 tv.x1 tv.x2; rfl; rw [hb] at hvt; exact absurd rfl hvt
    rw [ite_eq_right huU, ite_eq_right (bool_ne_true_of_eq_false hvUf)] at hbranch
    have hsec : pythSector20_21 (-tu.x1) (-tu.x2) = pythSector20_21 (-tv.x1) (-tv.x2) := by omega
    have huU' := upperHalf2_opposite_neg tu.x1 tu.x2 htu_r_nz huUf
    have hvU' := upperHalf2_opposite_neg tv.x1 tv.x2 htv_r_nz hvUf
    rcases hs_cases with hs_nn | hs_opp
    · have hr := pythSector20_21_dot_pos (-tu.x1) (-tu.x2) (-tv.x1) (-tv.x2) huU' hvU' hsec
      unfold dot4; grind
    · have hsu' : Md * (a * a + b * b) ≤ Mn * ((-tu.x1) * (-tu.x1) + (-tu.x2) * (-tu.x2)) := by
        have : (-tu.x1) * (-tu.x1) + (-tu.x2) * (-tu.x2) = tu.x1 * tu.x1 + tu.x2 * tu.x2 := by grind
        rw [this]; exact hsu_bd'
      have hsv' : Md * (c * c + d * d) ≤ Mn * ((-tv.x1) * (-tv.x1) + (-tv.x2) * (-tv.x2)) := by
        have : (-tv.x1) * (-tv.x1) + (-tv.x2) * (-tv.x2) = tv.x1 * tv.x1 + tv.x2 * tv.x2 := by grind
        rw [this]; exact hsv_bd'
      have hdu' : b * b ≤ a * a ∨ Kd * (b * b - a * a) ≤ Kn * ((-tu.x1) * (-tu.x1) - (-tu.x2) * (-tu.x2)) := by
        have : (-tu.x1) * (-tu.x1) - (-tu.x2) * (-tu.x2) = tu.x1 * tu.x1 - tu.x2 * tu.x2 := by grind
        rw [this]; exact hdu_bd'
      have hdv' : d * d ≤ c * c ∨ Kd * (d * d - c * c) ≤ Kn * ((-tv.x1) * (-tv.x1) - (-tv.x2) * (-tv.x2)) := by
        have : (-tv.x1) * (-tv.x1) - (-tv.x2) * (-tv.x2) = tv.x1 * tv.x1 - tv.x2 * tv.x2 := by grind
        rw [this]; exact hdv_bd'
      have hex := belt_20_21_29_general_excl Mn Md Kn Kd a b c d (-tu.x1) (-tu.x2) (-tv.x1) (-tv.x2)
        hMd hKd hMn hKn hKeff hCaseB_lt hCaseA_lt ha_nn hb_nn hc_nn hd_nn
        hsu' hsv' hdu' hdv' hsec huU' hvU'
      unfold dot4
      have h1 : (-tu.x1) * (-tv.x1) + (-tu.x2) * (-tv.x2) = tu.x1 * tv.x1 + tu.x2 * tv.x2 := by grind
      rw [h1, ← hs_opp] at hex
      omega

private theorem abs_sub_sq_le_max_v3 (x y M : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : x * x < M) (hyM : y * y < M) :
    (x - y) * (x - y) < M := by
  rcases Int.le_total x y with hxy | hyx
  · have h0 : 0 ≤ y - x := by omega
    have hle : y - x ≤ y := by omega
    have hsq := Int.mul_le_mul hle hle h0 hy
    have heq : (x - y) * (x - y) = (y - x) * (y - x) := by grind
    omega
  · have h0 : 0 ≤ x - y := by omega
    have hle : x - y ≤ x := by omega
    have hsq := Int.mul_le_mul hle hle h0 hx
    omega

private theorem z_cone_7_5_bounds (p q d_s d_r r : Int)
    (hp : 0 < p) (hq : 0 < q) (hpq : 7 * q ≤ 5 * p) (hr_nn : 0 ≤ r)
    (hdr : -r ≤ d_r ∧ d_r ≤ r) (heq : p * d_s = q * d_r) :
    (-(5 * r) ≤ 7 * d_s ∧ 7 * d_s ≤ 5 * r) ∧ (d_s ≤ 0 ∨ 7 * d_s ≤ 5 * d_r) := by
  have hup : 7 * d_s ≤ 5 * r := by
    have h1 : p * (7 * d_s) = 7 * (q * d_r) := by
      have : p * (7 * d_s) = 7 * (p * d_s) := by grind
      rw [this, heq]
    have h2 : p * (5 * r) - p * (7 * d_s) = (5 * p - 7 * q) * r + 7 * q * (r - d_r) := by
      rw [h1]; grind
    have hnn : 0 ≤ (5 * p - 7 * q) * r + 7 * q * (r - d_r) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hr_nn) (Int.mul_nonneg (by omega) (by omega))
    exact le_of_mul_pos_left_v3 p (7 * d_s) (5 * r) hp (by omega)
  have hlo : -(5 * r) ≤ 7 * d_s := by
    have h1 : p * (7 * d_s) = 7 * (q * d_r) := by
      have : p * (7 * d_s) = 7 * (p * d_s) := by grind
      rw [this, heq]
    have h2 : p * (7 * d_s) - p * (-(5 * r)) = (5 * p - 7 * q) * r + 7 * q * (r + d_r) := by
      rw [h1]; grind
    have hnn : 0 ≤ (5 * p - 7 * q) * r + 7 * q * (r + d_r) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hr_nn) (Int.mul_nonneg (by omega) (by omega))
    exact le_of_mul_pos_left_v3 p (-(5 * r)) (7 * d_s) hp (by omega)
  refine ⟨⟨hlo, hup⟩, ?_⟩
  rcases Int.le_total d_r 0 with hneg | hpos
  · left
    have hle0 : p * d_s ≤ p * 0 := by rw [heq, Int.mul_zero]; exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
    exact le_of_mul_pos_left_v3 p d_s 0 hp hle0
  · right
    have h1 : p * (7 * d_s) = 7 * (q * d_r) := by
      have : p * (7 * d_s) = 7 * (p * d_s) := by grind
      rw [this, heq]
    have h2 : p * (5 * d_r) - p * (7 * d_s) = (5 * p - 7 * q) * d_r := by
      rw [h1]; grind
    have hnn : 0 ≤ (5 * p - 7 * q) * d_r := Int.mul_nonneg (by omega) hpos
    exact le_of_mul_pos_left_v3 p (7 * d_s) (5 * d_r) hp (by omega)

private theorem prod_sq_gt_of_lt {A B C D : Int} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h1 : A < B) (h2 : C < D) :
    (A * C) < (B * D) := by
  have hb : 0 < B := by omega
  have h1m : A * C ≤ B * C := Int.mul_le_mul_of_nonneg_right (by omega) hC
  have h2m : B * C < B * D := Int.mul_lt_mul_of_pos_left h2 hb
  omega

theorem pythagorean_20_21_29_kappa_ge_7_5_bounds (p q : Int) (u v : Vec4Z) :
    ((0 < q ∧ 7 * q ≤ 5 * p) →
      14 * 14 * (p * p) > 11 * 11 * (p * p + q * q) ∧
      2 * 21 * 21 > 29 * 29 ∧
      400 * 11 * p > 841 * 7 * q) ∧
    (99 * 7 < 140 * 5 ∧ 7 * 5 ≤ 5 * 7) ∧
    z3Gen8Color u < 8 ∧
    z3Gen8Color (neg4 u) = z3Gen8Color u ∧
    ((0 < q ∧ 7 * q ≤ 5 * p ∧ 0 < dot4 u u ∧ 0 < dot4 v v ∧
      p * (u.x3 * u.x3 - u.x0 * u.x0) = q * (u.x1 * u.x1 - u.x2 * u.x2) ∧
      p * (v.x3 * v.x3 - v.x0 * v.x0) = q * (v.x1 * v.x1 - v.x2 * v.x2) ∧
      z3Gen8Color u = z3Gen8Color v) →
      dot4 u v ≠ 0) := by
  refine ⟨?_, ⟨by decide, by decide⟩, z3Gen8Color_lt_eight u, z3Gen8Color_neg u, ?_⟩
  · rintro ⟨hq, hpq⟩
    have hp_pos : 0 < p := by omega
    have h49q2 : 49 * (q * q) ≤ 25 * (p * p) := by
      have hm := Int.mul_le_mul hpq hpq (by omega) (by omega); grind
    have h_gap_p2 : 75 * (p * p) - 121 * (q * q) > 0 := by
      have h1 : 49 * (75 * (p * p) - 121 * (q * q)) =
          650 * (p * p) + 121 * (25 * (p * p) - 49 * (q * q)) := by grind
      have hp2 : 0 < p * p := Int.mul_pos hp_pos hp_pos
      have hpos : 49 * 0 < 49 * (75 * (p * p) - 121 * (q * q)) := by omega
      exact lt_of_mul_pos_left_v3 49 0 (75 * (p * p) - 121 * (q * q)) (by omega) hpos
    refine ⟨by grind, by decide, ?_⟩
    have : 5 * (400 * 11 * p - 841 * 7 * q) = 22000 * p - 29435 * q := by grind
    omega
  · rintro ⟨hq, hpq, hu_pos, hv_pos, hu_eq, hv_eq, hcol⟩ hdot0
    have hp_pos : 0 < p := by omega
    let tu := tilde1423 u
    let tv := tilde1423 v
    have htu_sq := tilde1423_sq_props u
    have htv_sq := tilde1423_sq_props v
    have hdot_t : dot4 tu tv = 0 := by
      have hsq := tilde1423_dot_sq u v
      rw [hdot0] at hsq
      have h00 : (0 : Int) * 0 = 0 := rfl; rw [h00] at hsq; exact sq_eq_zero_v3 (dot4 tu tv) hsq
    have htu_eq : p * (tu.x3 * tu.x3 - tu.x0 * tu.x0) = q * (tu.x1 * tu.x1 - tu.x2 * tu.x2) := by
      dsimp [tu]; rw [htu_sq.1, htu_sq.2.1, htu_sq.2.2.1, htu_sq.2.2.2.1]; exact hu_eq
    have htv_eq : p * (tv.x3 * tv.x3 - tv.x0 * tv.x0) = q * (tv.x1 * tv.x1 - tv.x2 * tv.x2) := by
      dsimp [tv]; rw [htv_sq.1, htv_sq.2.1, htv_sq.2.2.1, htv_sq.2.2.2.1]; exact hv_eq
    let su : Int := tu.x0 * tu.x0 + tu.x3 * tu.x3
    let ru : Int := tu.x1 * tu.x1 + tu.x2 * tu.x2
    let sv : Int := tv.x0 * tv.x0 + tv.x3 * tv.x3
    let rv : Int := tv.x1 * tv.x1 + tv.x2 * tv.x2
    have hsu_eq : su = u.x0 * u.x0 + u.x3 * u.x3 := by
      dsimp [su, tu]; rw [htu_sq.1, htu_sq.2.2.2.1]
    have hru_eq : ru = u.x1 * u.x1 + u.x2 * u.x2 := by
      dsimp [ru, tu]; rw [htu_sq.2.1, htu_sq.2.2.1]
    have hsv_eq : sv = v.x0 * v.x0 + v.x3 * v.x3 := by
      dsimp [sv, tv]; rw [htv_sq.1, htv_sq.2.2.2.1]
    have hrv_eq : rv = v.x1 * v.x1 + v.x2 * v.x2 := by
      dsimp [rv, tv]; rw [htv_sq.2.1, htv_sq.2.2.1]
    have hnu : dot4 u u = su + ru := by unfold dot4; rw [hsu_eq, hru_eq]; omega
    have hnv : dot4 v v = sv + rv := by unfold dot4; rw [hsv_eq, hrv_eq]; omega
    have hsu_nn : 0 ≤ su := by dsimp [su]; have := sq_nonneg_v3 tu.x0; have := sq_nonneg_v3 tu.x3; omega
    have hru_nn : 0 ≤ ru := by dsimp [ru]; have := sq_nonneg_v3 tu.x1; have := sq_nonneg_v3 tu.x2; omega
    have hsv_nn : 0 ≤ sv := by dsimp [sv]; have := sq_nonneg_v3 tv.x0; have := sq_nonneg_v3 tv.x3; omega
    have hrv_nn : 0 ≤ rv := by dsimp [rv]; have := sq_nonneg_v3 tv.x1; have := sq_nonneg_v3 tv.x2; omega
    have hdu := z_cone_7_5_bounds p q (tu.x3 * tu.x3 - tu.x0 * tu.x0) (tu.x1 * tu.x1 - tu.x2 * tu.x2) ru
      hp_pos hq hpq hru_nn (by dsimp [ru]; have := sq_nonneg_v3 tu.x1; have := sq_nonneg_v3 tu.x2; omega) htu_eq
    have hdv := z_cone_7_5_bounds p q (tv.x3 * tv.x3 - tv.x0 * tv.x0) (tv.x1 * tv.x1 - tv.x2 * tv.x2) rv
      hp_pos hq hpq hrv_nn (by dsimp [rv]; have := sq_nonneg_v3 tv.x1; have := sq_nonneg_v3 tv.x2; omega) htv_eq
    unfold z3Gen8Color at hcol
    dsimp only at hcol
    change (if 14 * dot4 u u < 25 * (u.x0 * u.x0 + u.x3 * u.x3) then
              if 0 ≤ tu.x3 then 6 else 7
            else if upperHalf2 tu.x1 tu.x2 then pythSector20_21 tu.x1 tu.x2
            else 3 + pythSector20_21 (-tu.x1) (-tu.x2)) =
           (if 14 * dot4 v v < 25 * (v.x0 * v.x0 + v.x3 * v.x3) then
              if 0 ≤ tv.x3 then 6 else 7
            else if upperHalf2 tv.x1 tv.x2 then pythSector20_21 tv.x1 tv.x2
            else 3 + pythSector20_21 (-tv.x1) (-tv.x2)) at hcol
    rw [← hsu_eq, ← hsv_eq] at hcol
    by_cases hucap : 14 * dot4 u u < 25 * su
    · have hvcap : 14 * dot4 v v < 25 * sv := by
        rw [ite_eq_left hucap] at hcol
        by_cases hnv_cap : 14 * dot4 v v < 25 * sv
        · exact hnv_cap
        · exfalso
          rw [ite_eq_right hnv_cap] at hcol
          have := pythSector20_21_lt_three tv.x1 tv.x2
          have := pythSector20_21_lt_three (-tv.x1) (-tv.x2)
          split at hcol <;> split at hcol <;> omega
      rw [ite_eq_left hucap, ite_eq_left hvcap] at hcol
      have hx3_same : (0 ≤ tu.x3 ∧ 0 ≤ tv.x3) ∨ (tu.x3 < 0 ∧ tv.x3 < 0) := by
        by_cases hu3 : 0 ≤ tu.x3 <;> by_cases hv3 : 0 ≤ tv.x3
        · exact Or.inl ⟨hu3, hv3⟩
        · rw [ite_eq_left hu3, ite_eq_right hv3] at hcol; omega
        · rw [ite_eq_right hu3, ite_eq_left hv3] at hcol; omega
        · exact Or.inr ⟨by omega, by omega⟩
      let au := tu.x0
      let bu := if 0 ≤ tu.x3 then tu.x3 else -tu.x3
      let cv := tv.x0
      let dv := if 0 ≤ tv.x3 then tv.x3 else -tv.x3
      have hau_nn : 0 ≤ au := tilde1423_x0_nn u
      have hcv_nn : 0 ≤ cv := tilde1423_x0_nn v
      have hbu_nn : 0 ≤ bu := by dsimp [bu]; split <;> omega
      have hdv_nn : 0 ≤ dv := by dsimp [dv]; split <;> omega
      have hs_dot_pos : tu.x0 * tv.x0 + tu.x3 * tv.x3 = au * cv + bu * dv := by
        dsimp [au, bu, cv, dv]
        rcases hx3_same with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right (by omega : ¬(0 ≤ tu.x3)), ite_eq_right (by omega : ¬(0 ≤ tv.x3))]
          grind
      have hpol_single : ∀ (a b d_s r_w s_w : Int),
          0 ≤ r_w → 14 * r_w < 11 * s_w →
          a * a + b * b = s_w → b * b - a * a = d_s →
          -(5 * r_w) ≤ 7 * d_s → 7 * d_s ≤ 5 * r_w →
          r_w * r_w < 4 * ((a * b) * (a * b)) := by
        intro a b d_s r_w s_w hrw hcap hsum hdiff hlo hup
        let e : Int := 11 * s_w - 14 * r_w
        have he_pos : 0 < e := by dsimp [e]; omega
        have hd_sq : 49 * (d_s * d_s) ≤ 25 * (r_w * r_w) := by
          let ad : Int := if 0 ≤ 7 * d_s then 7 * d_s else -(7 * d_s)
          have h1 : ad ≤ 5 * r_w := by dsimp [ad]; split <;> omega
          have h2 : ad * ad ≤ (5 * r_w) * (5 * r_w) :=
            Int.mul_le_mul h1 h1 (by dsimp [ad]; split <;> omega) (by omega)
          have h3 : ad * ad = 49 * (d_s * d_s) := by dsimp [ad]; split <;> grind
          grind
        have hid1 : 4 * ((a * b) * (a * b)) = s_w * s_w - d_s * d_s := by
          rw [← hsum, ← hdiff]; grind
        have hs121 : 121 * (s_w * s_w) = (14 * r_w + e) * (14 * r_w + e) := by
          have : 11 * s_w = 14 * r_w + e := by dsimp [e]; omega
          grind
        have hgap : 121 * 49 * (4 * ((a * b) * (a * b)) - r_w * r_w) ≥
            650 * (r_w * r_w) + 1372 * r_w * e + 49 * (e * e) := by
          have htmp : 121 * (49 * (s_w * s_w - d_s * d_s) - 49 * (r_w * r_w)) ≥
              49 * ((14 * r_w + e) * (14 * r_w + e)) - 121 * (25 * (r_w * r_w)) - 121 * 49 * (r_w * r_w) := by
            omega
          rw [← hid1, ← hs121] at htmp; grind
        have hp1 : 0 ≤ 650 * (r_w * r_w) := Int.mul_nonneg (by omega) (sq_nonneg_v3 r_w)
        have hp2 : 0 ≤ 1372 * r_w * e := Int.mul_nonneg (Int.mul_nonneg (by omega) hrw) (by omega)
        have hp3 : 0 < 49 * (e * e) := Int.mul_pos (by omega) (Int.mul_pos he_pos he_pos)
        have htot : 5929 * (r_w * r_w) < 5929 * (4 * ((a * b) * (a * b))) := by grind
        exact lt_of_mul_pos_left_v3 5929 (r_w * r_w) (4 * ((a * b) * (a * b))) (by omega) htot
      have hu_ab := hpol_single au bu (tu.x3 * tu.x3 - tu.x0 * tu.x0) ru su
        hru_nn (by omega) (by dsimp [au, bu, su]; split <;> grind) (by dsimp [au, bu]; split <;> grind)
        hdu.1.1 hdu.1.2
      have hv_cd := hpol_single cv dv (tv.x3 * tv.x3 - tv.x0 * tv.x0) rv sv
        hrv_nn (by omega) (by dsimp [cv, dv, sv]; split <;> grind) (by dsimp [cv, dv]; split <;> grind)
        hdv.1.1 hdv.1.2
      have hru2_nn : 0 ≤ ru * ru := sq_nonneg_v3 ru
      have hrv2_nn : 0 ≤ rv * rv := sq_nonneg_v3 rv
      have h16_gt : (ru * ru) * (rv * rv) < (4 * ((au * bu) * (au * bu))) * (4 * ((cv * dv) * (cv * dv))) :=
        prod_sq_gt_of_lt hru2_nn hrv2_nn hu_ab hv_cd
      have ham_gm : 4 * (au * bu * (cv * dv)) ≤ (au * cv + bu * dv) * (au * cv + bu * dv) := by
        have := sq_nonneg_v3 (au * cv - bu * dv); grind
      have h4_sq : (ru * rv) * (ru * rv) <
          (4 * (au * bu * (cv * dv))) * (4 * (au * bu * (cv * dv))) := by
        have : (ru * ru) * (rv * rv) = (ru * rv) * (ru * rv) := by grind
        have : (4 * ((au * bu) * (au * bu))) * (4 * ((cv * dv) * (cv * dv))) =
            (4 * (au * bu * (cv * dv))) * (4 * (au * bu * (cv * dv))) := by grind
        omega
      have h4_lt : ru * rv < 4 * (au * bu * (cv * dv)) :=
        sq_lt_imp_lt_v3 (ru * rv) (4 * (au * bu * (cv * dv))) (Int.mul_nonneg hru_nn hrv_nn)
          (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hau_nn hbu_nn) (Int.mul_nonneg hcv_nn hdv_nn)))
          h4_sq
      have hr_cs : (tu.x1 * tv.x1 + tu.x2 * tv.x2) * (tu.x1 * tv.x1 + tu.x2 * tv.x2) ≤ ru * rv := by
        have := sq_nonneg_v3 (tu.x1 * tv.x2 - tu.x2 * tv.x1)
        dsimp [ru, rv]; grind
      have hcontra : (tu.x1 * tv.x1 + tu.x2 * tv.x2) * (tu.x1 * tv.x1 + tu.x2 * tv.x2) <
          (tu.x0 * tv.x0 + tu.x3 * tv.x3) * (tu.x0 * tv.x0 + tu.x3 * tv.x3) := by
        rw [hs_dot_pos]; omega
      have hdot_split : tu.x1 * tv.x1 + tu.x2 * tv.x2 = -(tu.x0 * tv.x0 + tu.x3 * tv.x3) := by
        unfold dot4 at hdot_t; omega
      rw [hdot_split] at hcontra
      have heq_sq : (-(tu.x0 * tv.x0 + tu.x3 * tv.x3)) * (-(tu.x0 * tv.x0 + tu.x3 * tv.x3)) =
          (tu.x0 * tv.x0 + tu.x3 * tv.x3) * (tu.x0 * tv.x0 + tu.x3 * tv.x3) := by grind
      omega
    · have hv_ncap : ¬(14 * dot4 v v < 25 * sv) := by
        rw [ite_eq_right hucap] at hcol
        by_cases hvcap : 14 * dot4 v v < 25 * sv
        · exfalso
          rw [ite_eq_left hvcap] at hcol
          have := pythSector20_21_lt_three tu.x1 tu.x2
          have := pythSector20_21_lt_three (-tu.x1) (-tu.x2)
          split at hcol <;> split at hcol <;> omega
        · exact hvcap
      rw [ite_eq_right hucap, ite_eq_right hv_ncap] at hcol
      have hru_pos : 0 < ru := by
        apply Classical.byContradiction; intro h0
        have : ru = 0 := by omega
        rw [hnu, this] at hu_pos hucap; omega
      have hrv_pos : 0 < rv := by
        apply Classical.byContradiction; intro h0
        have : rv = 0 := by omega
        rw [hnv, this] at hv_pos hv_ncap; omega
      have hbelt_nz := belt_20_21_29_full 14 11 5 7 tu tv
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (tilde1423_x0_nn u) (tilde1423_x0_nn v) hru_pos hrv_pos
        (by change 11 * su ≤ 14 * ru; omega)
        (by change 11 * sv ≤ 14 * rv; omega)
        (hdu.2.elim (fun h => Or.inl (by omega)) Or.inr) (hdv.2.elim (fun h => Or.inl (by omega)) Or.inr) hcol
      exact hbelt_nz hdot_t

-- ===========================================================================
-- 4. Asymmetric (2,2,0) Subcase 3 Universal Closure (8 parts <= 9)
-- ===========================================================================

private theorem asym_cross_lt (a d q w0 z3 su_w ru_w sv_w rv_w : Int)
    (ha_pos : 0 < a) (hq : 0 < q) (had : a ≤ d) (h2qd : 2 * q ≤ d) (_hd2a : d * d ≤ 2 * (a * a))
    (hru_w : 0 ≤ ru_w) (hrv_w : 0 ≤ rv_w)
    (hc1 : 3 * ru_w < 2 * su_w) (hc2 : 3 * rv_w < 2 * sv_w)
    (hb1 : (a + d) * (w0 * w0) ≤ d * su_w + q * ru_w)
    (hb2 : (a + d) * (z3 * z3) ≤ a * sv_w + q * rv_w) :
    9 * ((w0 * z3) * (w0 * z3)) < 5 * (su_w * sv_w) := by
  have hsu_w_pos : 0 < su_w := by omega
  have hsv_w_pos : 0 < sv_w := by omega
  have hpoly_coeff : (3 * d + 2 * q) * (3 * a + 2 * q) < 5 * ((a + d) * (a + d)) := by
    have hid : 5 * ((a + d) * (a + d)) - (3 * d + 2 * q) * (3 * a + 2 * q) =
        4 * (a * a) + (a - d) * (a - d) + (d - 2 * q) * (3 * a + 10 * q + 4 * (d - 2 * q)) := by
      grind
    have h1 : 0 < 4 * (a * a) := Int.mul_pos (by omega) (Int.mul_pos ha_pos ha_pos)
    have h2 : 0 ≤ (a - d) * (a - d) := sq_nonneg_v3 (a - d)
    have h3 : 0 ≤ (d - 2 * q) * (3 * a + 10 * q + 4 * (d - 2 * q)) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  have hl1 : 3 * (a + d) * (w0 * w0) < (3 * d + 2 * q) * su_w := by
    have : 3 * ((a + d) * (w0 * w0)) ≤ 3 * d * su_w + q * (3 * ru_w) := by grind
    have : q * (3 * ru_w) < q * (2 * su_w) := Int.mul_lt_mul_of_pos_left hc1 hq
    grind
  have hl2 : 3 * (a + d) * (z3 * z3) < (3 * a + 2 * q) * sv_w := by
    have : 3 * ((a + d) * (z3 * z3)) ≤ 3 * a * sv_w + q * (3 * rv_w) := by grind
    have : q * (3 * rv_w) < q * (2 * sv_w) := Int.mul_lt_mul_of_pos_left hc2 hq
    grind
  have hl1_nn : 0 ≤ 3 * (a + d) * (w0 * w0) := Int.mul_nonneg (by omega) (sq_nonneg_v3 w0)
  have hl2_nn : 0 ≤ 3 * (a + d) * (z3 * z3) := Int.mul_nonneg (by omega) (sq_nonneg_v3 z3)
  have hmul := prod_sq_gt_of_lt hl1_nn hl2_nn hl1 hl2
  have hrhs_le : (3 * d + 2 * q) * su_w * ((3 * a + 2 * q) * sv_w) ≤
      5 * ((a + d) * (a + d)) * (su_w * sv_w) := by
    have heq : (3 * d + 2 * q) * su_w * ((3 * a + 2 * q) * sv_w) =
        (3 * d + 2 * q) * (3 * a + 2 * q) * (su_w * sv_w) := by grind
    rw [heq]
    exact Int.mul_le_mul_of_nonneg_right (by omega : (3 * d + 2 * q) * (3 * a + 2 * q) ≤ 5 * ((a + d) * (a + d)))
      (Int.mul_nonneg (by omega) (by omega))
  have hfin_ad : (a + d) * (a + d) * (9 * ((w0 * z3) * (w0 * z3))) <
      (a + d) * (a + d) * (5 * (su_w * sv_w)) := by
    have hL : (a + d) * (a + d) * (9 * ((w0 * z3) * (w0 * z3))) =
        (3 * (a + d) * (w0 * w0)) * (3 * (a + d) * (z3 * z3)) := by grind
    have hR : (a + d) * (a + d) * (5 * (su_w * sv_w)) = 5 * ((a + d) * (a + d)) * (su_w * sv_w) := by grind
    omega
  have had2 : 0 < (a + d) * (a + d) := Int.mul_pos (by omega) (by omega)
  exact lt_of_mul_pos_left_v3 ((a + d) * (a + d)) (9 * ((w0 * z3) * (w0 * z3))) (5 * (su_w * sv_w)) had2 hfin_ad

private theorem asym_du_step (a d q w0sq w1sq w2sq w3sq : Int)
    (_ha_pos : 0 < a) (hq : 0 < q) (had : a ≤ d) (hkeff : 17 * q < 5 * (a + d))
    (hw0nn : 0 ≤ w0sq) (hw3nn : 0 ≤ w3sq)
    (hw_eq : a * w0sq - d * w3sq = q * (w2sq - w1sq)) :
    w3sq ≤ w0sq ∨ 17 * (w3sq - w0sq) ≤ 10 * (w1sq - w2sq) := by
  have hid : (a + d) * (w3sq - w0sq) =
      (a - d) * (w0sq + w3sq) + 2 * q * (w1sq - w2sq) := by
    have hq' : q * (w1sq - w2sq) = d * w3sq - a * w0sq := by grind
    grind
  have had_le : (a - d) * (w0sq + w3sq) ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  rcases Int.le_total (w1sq - w2sq) 0 with hneg | hpos
  · left
    have : 2 * q * (w1sq - w2sq) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
    have h_le : (a + d) * w3sq ≤ (a + d) * w0sq := by
      have : (a + d) * (w3sq - w0sq) ≤ 0 := by omega
      grind
    exact le_of_mul_pos_left_v3 (a + d) _ _ (by omega) h_le
  · rcases Int.le_total w3sq w0sq with hle | hgt
    · exact Or.inl hle
    · right
      have h1 : 17 * q * (w3sq - w0sq) ≤ 5 * (a + d) * (w3sq - w0sq) :=
        Int.mul_le_mul_of_nonneg_right (by omega : 17 * q ≤ 5 * (a + d)) (by omega)
      have h2 : 5 * (a + d) * (w3sq - w0sq) ≤ 10 * q * (w1sq - w2sq) := by
        have hm := Int.mul_le_mul_of_nonneg_left
          (by omega : (a + d) * (w3sq - w0sq) ≤ 2 * q * (w1sq - w2sq)) (by omega : (0 : Int) ≤ 5)
        grind
      have hq_le : q * (17 * (w3sq - w0sq)) ≤ q * (10 * (w1sq - w2sq)) := by grind
      exact le_of_mul_pos_left_v3 q _ _ hq hq_le

theorem asymmetric_220_subcase3_universal_polar_and_belt (a d q : Int) (u v : Vec4Z) :
    asymSubcase3Color u < 8 ∧
    asymSubcase3Color (neg4 u) = asymSubcase3Color u ∧
    ((0 < q ∧ q ≤ a ∧ a ≤ d ∧ 2 * q ≤ d ∧ d * d ≤ 2 * (a * a) ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      a * (u.x0 * u.x0) - d * (u.x3 * u.x3) = q * (u.x2 * u.x2 - u.x1 * u.x1) ∧
      a * (v.x0 * v.x0) - d * (v.x3 * v.x3) = q * (v.x2 * v.x2 - v.x1 * v.x1) ∧
      asymSubcase3Color u = asymSubcase3Color v) →
      dot4 u v ≠ 0) := by
  refine ⟨asymSubcase3Color_lt_eight u, asymSubcase3Color_neg u, ?_⟩
  rintro ⟨hq, hqa, had, h2qd, hd2a, hu_pos, hv_pos, hu_eq, hv_eq, hcol⟩ hdot0
  have ha_pos : 0 < a := by omega
  have hd_pos : 0 < d := by omega
  let tu := tilde1423 u
  let tv := tilde1423 v
  have htu_sq := tilde1423_sq_props u
  have htv_sq := tilde1423_sq_props v
  have hdot_t : dot4 tu tv = 0 := by
    have hsq := tilde1423_dot_sq u v
    rw [hdot0] at hsq
    have h00 : (0 : Int) * 0 = 0 := rfl; rw [h00] at hsq; exact sq_eq_zero_v3 (dot4 tu tv) hsq
  have htu_eq : a * (tu.x0 * tu.x0) - d * (tu.x3 * tu.x3) = q * (tu.x2 * tu.x2 - tu.x1 * tu.x1) := by
    dsimp [tu]; rw [htu_sq.1, htu_sq.2.1, htu_sq.2.2.1, htu_sq.2.2.2.1]; exact hu_eq
  have htv_eq : a * (tv.x0 * tv.x0) - d * (tv.x3 * tv.x3) = q * (tv.x2 * tv.x2 - tv.x1 * tv.x1) := by
    dsimp [tv]; rw [htv_sq.1, htv_sq.2.1, htv_sq.2.2.1, htv_sq.2.2.2.1]; exact hv_eq
  let su : Int := tu.x0 * tu.x0 + tu.x3 * tu.x3
  let ru : Int := tu.x1 * tu.x1 + tu.x2 * tu.x2
  let sv : Int := tv.x0 * tv.x0 + tv.x3 * tv.x3
  let rv : Int := tv.x1 * tv.x1 + tv.x2 * tv.x2
  have hsu_eq : su = u.x0 * u.x0 + u.x3 * u.x3 := by dsimp [su, tu]; rw [htu_sq.1, htu_sq.2.2.2.1]
  have hru_eq : ru = u.x1 * u.x1 + u.x2 * u.x2 := by dsimp [ru, tu]; rw [htu_sq.2.1, htu_sq.2.2.1]
  have hsv_eq : sv = v.x0 * v.x0 + v.x3 * v.x3 := by dsimp [sv, tv]; rw [htv_sq.1, htv_sq.2.2.2.1]
  have hrv_eq : rv = v.x1 * v.x1 + v.x2 * v.x2 := by dsimp [rv, tv]; rw [htv_sq.2.1, htv_sq.2.2.1]
  have hnu : dot4 u u = su + ru := by unfold dot4; rw [hsu_eq, hru_eq]; omega
  have hnv : dot4 v v = sv + rv := by unfold dot4; rw [hsv_eq, hrv_eq]; omega
  have hsu_nn : 0 ≤ su := by dsimp [su]; have := sq_nonneg_v3 tu.x0; have := sq_nonneg_v3 tu.x3; omega
  have hru_nn : 0 ≤ ru := by dsimp [ru]; have := sq_nonneg_v3 tu.x1; have := sq_nonneg_v3 tu.x2; omega
  have hsv_nn : 0 ≤ sv := by dsimp [sv]; have := sq_nonneg_v3 tv.x0; have := sq_nonneg_v3 tv.x3; omega
  have hrv_nn : 0 ≤ rv := by dsimp [rv]; have := sq_nonneg_v3 tv.x1; have := sq_nonneg_v3 tv.x2; omega
  unfold asymSubcase3Color at hcol
  dsimp only at hcol
  change (if 3 * dot4 u u < 5 * (u.x0 * u.x0 + u.x3 * u.x3) then
            if 0 ≤ tu.x3 then 6 else 7
          else if upperHalf2 tu.x1 tu.x2 then pythSector20_21 tu.x1 tu.x2
          else 3 + pythSector20_21 (-tu.x1) (-tu.x2)) =
         (if 3 * dot4 v v < 5 * (v.x0 * v.x0 + v.x3 * v.x3) then
            if 0 ≤ tv.x3 then 6 else 7
          else if upperHalf2 tv.x1 tv.x2 then pythSector20_21 tv.x1 tv.x2
          else 3 + pythSector20_21 (-tv.x1) (-tv.x2)) at hcol
  rw [← hsu_eq, ← hsv_eq] at hcol
  by_cases hucap : 3 * dot4 u u < 5 * su
  · have hvcap : 3 * dot4 v v < 5 * sv := by
      rw [ite_eq_left hucap] at hcol
      by_cases hnv_cap : 3 * dot4 v v < 5 * sv
      · exact hnv_cap
      · exfalso
        rw [ite_eq_right hnv_cap] at hcol
        have := pythSector20_21_lt_three tv.x1 tv.x2
        have := pythSector20_21_lt_three (-tv.x1) (-tv.x2)
        split at hcol <;> split at hcol <;> omega
    rw [ite_eq_left hucap, ite_eq_left hvcap] at hcol
    have hx3_same : (0 ≤ tu.x3 ∧ 0 ≤ tv.x3) ∨ (tu.x3 < 0 ∧ tv.x3 < 0) := by
      by_cases hu3 : 0 ≤ tu.x3 <;> by_cases hv3 : 0 ≤ tv.x3
      · exact Or.inl ⟨hu3, hv3⟩
      · rw [ite_eq_left hu3, ite_eq_right hv3] at hcol; omega
      · rw [ite_eq_right hu3, ite_eq_left hv3] at hcol; omega
      · exact Or.inr ⟨by omega, by omega⟩
    let x0 := tu.x0
    let x3 := if 0 ≤ tu.x3 then tu.x3 else -tu.x3
    let y0 := tv.x0
    let y3 := if 0 ≤ tv.x3 then tv.x3 else -tv.x3
    have hx0_nn : 0 ≤ x0 := tilde1423_x0_nn u
    have hy0_nn : 0 ≤ y0 := tilde1423_x0_nn v
    have hx3_nn : 0 ≤ x3 := by dsimp [x3]; split <;> omega
    have hy3_nn : 0 ≤ y3 := by dsimp [y3]; split <;> omega
    have hdot_s_eq : tu.x0 * tv.x0 + tu.x3 * tv.x3 = x0 * y0 + x3 * y3 := by
      dsimp [x0, x3, y0, y3]
      rcases hx3_same with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right (by omega : ¬(0 ≤ tu.x3)), ite_eq_right (by omega : ¬(0 ≤ tv.x3))]
        grind
    have hx3_sq : x3 * x3 = tu.x3 * tu.x3 := by dsimp [x3]; split <;> grind
    have hy3_sq : y3 * y3 = tv.x3 * tv.x3 := by dsimp [y3]; split <;> grind
    have hqu_pos : q * (tu.x2 * tu.x2 - tu.x1 * tu.x1) ≤ q * ru :=
      Int.mul_le_mul_of_nonneg_left (by dsimp [ru]; have := sq_nonneg_v3 tu.x1; omega) (by omega)
    have hqu_neg : -(q * (tu.x2 * tu.x2 - tu.x1 * tu.x1)) ≤ q * ru := by
      rw [show -(q * (tu.x2 * tu.x2 - tu.x1 * tu.x1)) = q * (tu.x1 * tu.x1 - tu.x2 * tu.x2) by grind]
      exact Int.mul_le_mul_of_nonneg_left (by dsimp [ru]; have := sq_nonneg_v3 tu.x2; omega) (by omega)
    have hqv_pos : q * (tv.x2 * tv.x2 - tv.x1 * tv.x1) ≤ q * rv :=
      Int.mul_le_mul_of_nonneg_left (by dsimp [rv]; have := sq_nonneg_v3 tv.x1; omega) (by omega)
    have hqv_neg : -(q * (tv.x2 * tv.x2 - tv.x1 * tv.x1)) ≤ q * rv := by
      rw [show -(q * (tv.x2 * tv.x2 - tv.x1 * tv.x1)) = q * (tv.x1 * tv.x1 - tv.x2 * tv.x2) by grind]
      exact Int.mul_le_mul_of_nonneg_left (by dsimp [rv]; have := sq_nonneg_v3 tv.x2; omega) (by omega)
    have hu_w0 : (a + d) * (x0 * x0) ≤ d * su + q * ru := by
      have h1 : (a + d) * (tu.x0 * tu.x0) = a * (tu.x0 * tu.x0) + d * (tu.x0 * tu.x0) := by grind
      have h2 : d * su = d * (tu.x0 * tu.x0) + d * (tu.x3 * tu.x3) := by dsimp [su]; grind
      change (a + d) * (tu.x0 * tu.x0) ≤ d * su + q * ru; omega
    have hv_w3 : (a + d) * (y3 * y3) ≤ a * sv + q * rv := by
      have h1 : (a + d) * (tv.x3 * tv.x3) = a * (tv.x3 * tv.x3) + d * (tv.x3 * tv.x3) := by grind
      have h2 : a * sv = a * (tv.x0 * tv.x0) + a * (tv.x3 * tv.x3) := by dsimp [sv]; grind
      rw [hy3_sq]; omega
    have hv_w0 : (a + d) * (y0 * y0) ≤ d * sv + q * rv := by
      have h1 : (a + d) * (tv.x0 * tv.x0) = a * (tv.x0 * tv.x0) + d * (tv.x0 * tv.x0) := by grind
      have h2 : d * sv = d * (tv.x0 * tv.x0) + d * (tv.x3 * tv.x3) := by dsimp [sv]; grind
      change (a + d) * (tv.x0 * tv.x0) ≤ d * sv + q * rv; omega
    have hu_w3 : (a + d) * (x3 * x3) ≤ a * su + q * ru := by
      have h1 : (a + d) * (tu.x3 * tu.x3) = a * (tu.x3 * tu.x3) + d * (tu.x3 * tu.x3) := by grind
      have h2 : a * su = a * (tu.x0 * tu.x0) + a * (tu.x3 * tu.x3) := by dsimp [su]; grind
      rw [hx3_sq]; omega
    have hc1 := asym_cross_lt a d q x0 y3 su ru sv rv ha_pos hq had h2qd hd2a
      hru_nn hrv_nn (by omega) (by omega) hu_w0 hv_w3
    have hc2 := asym_cross_lt a d q y0 x3 sv rv su ru ha_pos hq had h2qd hd2a
      hrv_nn hru_nn (by omega) (by omega) hv_w0 hu_w3
    have hc2' : 9 * ((x3 * y0) * (x3 * y0)) < 5 * (su * sv) := by grind
    have hdiff_lt : 9 * ((x0 * y3 - x3 * y0) * (x0 * y3 - x3 * y0)) < 5 * (su * sv) := by
      have hm := abs_sub_sq_le_max_v3 (3 * (x0 * y3)) (3 * (x3 * y0)) (5 * (su * sv))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg hx0_nn hy3_nn))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg hx3_nn hy0_nn))
        (by grind) (by grind)
      have heq : (3 * (x0 * y3) - 3 * (x3 * y0)) * (3 * (x0 * y3) - 3 * (x3 * y0)) =
          9 * ((x0 * y3 - x3 * y0) * (x0 * y3 - x3 * y0)) := by grind
      rw [heq] at hm; exact hm
    have hlag : (x0 * y0 + x3 * y3) * (x0 * y0 + x3 * y3) + (x0 * y3 - x3 * y0) * (x0 * y3 - x3 * y0) =
        su * sv := by
      have hs1 : su = x0 * x0 + x3 * x3 := by dsimp [su, x0]; rw [hx3_sq]
      have hs2 : sv = y0 * y0 + y3 * y3 := by dsimp [sv, y0]; rw [hy3_sq]
      rw [hs1, hs2]; grind
    have hs_gt : 4 * (su * sv) < 9 * ((x0 * y0 + x3 * y3) * (x0 * y0 + x3 * y3)) := by omega
    have hr_lt : 9 * (ru * rv) < 4 * (su * sv) := by
      have h1 : 3 * ru < 2 * su := by omega
      have h2 : 3 * rv < 2 * sv := by omega
      have hm := prod_sq_gt_of_lt (by omega) (by omega) h1 h2
      grind
    have hr_cs : (tu.x1 * tv.x1 + tu.x2 * tv.x2) * (tu.x1 * tv.x1 + tu.x2 * tv.x2) ≤ ru * rv := by
      have := sq_nonneg_v3 (tu.x1 * tv.x2 - tu.x2 * tv.x1)
      dsimp [ru, rv]; grind
    have hcontra : (tu.x1 * tv.x1 + tu.x2 * tv.x2) * (tu.x1 * tv.x1 + tu.x2 * tv.x2) <
        (tu.x0 * tv.x0 + tu.x3 * tv.x3) * (tu.x0 * tv.x0 + tu.x3 * tv.x3) := by
      rw [hdot_s_eq]; omega
    have hdot_split : tu.x1 * tv.x1 + tu.x2 * tv.x2 = -(tu.x0 * tv.x0 + tu.x3 * tv.x3) := by
      unfold dot4 at hdot_t; omega
    rw [hdot_split] at hcontra
    have : (-(tu.x0 * tv.x0 + tu.x3 * tv.x3)) * (-(tu.x0 * tv.x0 + tu.x3 * tv.x3)) =
        (tu.x0 * tv.x0 + tu.x3 * tv.x3) * (tu.x0 * tv.x0 + tu.x3 * tv.x3) := by grind
    omega
  · have hv_ncap : ¬(3 * dot4 v v < 5 * sv) := by
      rw [ite_eq_right hucap] at hcol
      by_cases hvcap : 3 * dot4 v v < 5 * sv
      · exfalso
        rw [ite_eq_left hvcap] at hcol
        have := pythSector20_21_lt_three tu.x1 tu.x2
        have := pythSector20_21_lt_three (-tu.x1) (-tu.x2)
        split at hcol <;> split at hcol <;> omega
      · exact hvcap
    rw [ite_eq_right hucap, ite_eq_right hv_ncap] at hcol
    have hru_pos : 0 < ru := by
      apply Classical.byContradiction; intro h0
      have : ru = 0 := by omega
      rw [hnu, this] at hu_pos hucap; omega
    have hrv_pos : 0 < rv := by
      apply Classical.byContradiction; intro h0
      have : rv = 0 := by omega
      rw [hnv, this] at hv_pos hv_ncap; omega
    have hkeff_17 : 17 * q < 5 * (a + d) := by
      have h4q : 4 * (q * q) ≤ d * d := by
        have hm := Int.mul_le_mul h2qd h2qd (by omega) (by omega); grind
      have h2q : 2 * (q * q) ≤ a * a := le_of_mul_pos_left_v3 2 _ _ (by omega) (by omega)
      have h49 : 49 * (q * q) < 25 * (a * a) := by
        have hqp : 0 < q * q := Int.mul_pos hq hq; omega
      have h75 : 7 * q < 5 * a := sq_lt_imp_lt_v3 (7 * q) (5 * a) (by omega) (by omega) (by grind)
      omega
    have hasym_du : ∀ w : Vec4Z,
        a * (w.x0 * w.x0) - d * (w.x3 * w.x3) = q * (w.x2 * w.x2 - w.x1 * w.x1) →
        w.x3 * w.x3 ≤ w.x0 * w.x0 ∨ 17 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ 10 * (w.x1 * w.x1 - w.x2 * w.x2) :=
      fun w hw_eq => asym_du_step a d q (w.x0 * w.x0) (w.x1 * w.x1) (w.x2 * w.x2) (w.x3 * w.x3)
        ha_pos hq had hkeff_17 (sq_nonneg_v3 w.x0) (sq_nonneg_v3 w.x3) hw_eq
    have hbelt_nz := belt_20_21_29_full 3 2 10 17 tu tv
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (tilde1423_x0_nn u) (tilde1423_x0_nn v) hru_pos hrv_pos
      (by change 2 * su ≤ 3 * ru; omega)
      (by change 2 * sv ≤ 3 * rv; omega)
      (hasym_du tu htu_eq) (hasym_du tv htv_eq) hcol
    exact hbelt_nz hdot_t

-- ===========================================================================
-- 5. Noncentral K_4 Obstruction & Exact 3-/4-Part Projective Sectors on Y_{D1,c}
-- ===========================================================================

structure QuadExt23 where
  a : Int -- 1
  b : Int -- sqrt(2)
  c : Int -- sqrt(3)
  d : Int -- sqrt(6)
  deriving DecidableEq, Repr, Inhabited

def add23 (x y : QuadExt23) : QuadExt23 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def mul23 (x y : QuadExt23) : QuadExt23 :=
  ⟨x.a * y.a + 2 * (x.b * y.b) + 3 * (x.c * y.c) + 6 * (x.d * y.d),
   x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c),
   x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

structure Vec4_23 where
  x0 : QuadExt23
  x1 : QuadExt23
  x2 : QuadExt23
  x3 : QuadExt23
  deriving DecidableEq, Repr, Inhabited

def dot4_23 (u v : Vec4_23) : QuadExt23 :=
  add23 (add23 (mul23 u.x0 v.x0) (mul23 u.x1 v.x1))
        (add23 (mul23 u.x2 v.x2) (mul23 u.x3 v.x3))

def k3Witness_c1_3 : List Vec4_23 :=
  let s2 : QuadExt23 := ⟨0, 1, 0, 0⟩
  let s3 : QuadExt23 := ⟨0, 0, 1, 0⟩
  let z0 : QuadExt23 := ⟨0, 0, 0, 0⟩
  let c2 : QuadExt23 := ⟨2, 0, 0, 0⟩
  let cm1 : QuadExt23 := ⟨-1, 0, 0, 0⟩
  let ms3 : QuadExt23 := ⟨0, 0, -1, 0⟩
  [⟨z0, c2, s2, z0⟩, ⟨s3, cm1, s2, z0⟩, ⟨ms3, cm1, s2, z0⟩]

def orient01 (x y : Int) : Vec2Z :=
  if upperHalf2 x y then ⟨x, y⟩ else ⟨-x, -y⟩

private theorem orient01_neg (x y : Int) : orient01 (-x) (-y) = orient01 x y := by
  unfold orient01
  by_cases hnz : x = 0 ∧ y = 0
  · rcases hnz with ⟨rfl, rfl⟩; decide
  · have hnz' : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx : x = 0
      · exact Or.inr (fun hy => hnz ⟨hx, hy⟩)
      · exact Or.inl hx
    by_cases hu : upperHalf2 x y
    · have hf : upperHalf2 (-x) (-y) = false := by
        cases hb : upperHalf2 (-x) (-y)
        · rfl
        · exfalso
          unfold upperHalf2 at hu hb
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu hb
          omega
      rw [ite_eq_left hu, ite_eq_right (bool_ne_true_of_eq_false hf)]
      congr 1 <;> omega
    · have huf : upperHalf2 x y = false := by
        cases hb : upperHalf2 x y; rfl; rw [hb] at hu; exact absurd rfl hu
      have ht := upperHalf2_opposite_neg x y hnz' huf
      rw [ite_eq_right hu, ite_eq_left ht]

private theorem orient01_upper (x y : Int) (hnz : x ≠ 0 ∨ y ≠ 0) :
    upperHalf2 (orient01 x y).x (orient01 x y).y = true := by
  unfold orient01
  by_cases hu : upperHalf2 x y
  · rw [ite_eq_left hu]; exact hu
  · have huf : upperHalf2 x y = false := by
      cases hb : upperHalf2 x y; rfl; rw [hb] at hu; exact absurd rfl hu
    rw [ite_eq_right hu]; exact upperHalf2_opposite_neg x y hnz huf

private theorem orient01_dot_sq (u0 u1 v0 v1 : Int) :
    let ou := orient01 u0 u1
    let ov := orient01 v0 v1
    ou.x * ou.x + ou.y * ou.y = u0 * u0 + u1 * u1 ∧
    ov.x * ov.x + ov.y * ov.y = v0 * v0 + v1 * v1 ∧
    (ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y) =
      (u0 * v0 + u1 * v1) * (u0 * v0 + u1 * v1) := by
  unfold orient01
  dsimp only
  split <;> split <;> grind

def yd1Proj3Color (u : Vec4Z) : Nat :=
  let o := orient01 u.x0 u.x1
  if 0 < o.x && o.y * o.y < 3 * (o.x * o.x) then 0
  else if o.x < 0 && o.y * o.y < 3 * (o.x * o.x) then 2
  else 1

theorem yd1Proj3Color_lt_three (u : Vec4Z) : yd1Proj3Color u < 3 := by
  unfold yd1Proj3Color; dsimp only; split
  · omega
  · split <;> omega

theorem yd1Proj3Color_neg (u : Vec4Z) : yd1Proj3Color (neg4 u) = yd1Proj3Color u := by
  unfold yd1Proj3Color neg4; dsimp only; rw [orient01_neg u.x0 u.x1]

def yd1Proj4Color (u : Vec4Z) : Nat :=
  octant8 (orient01 u.x0 u.x1) % 4

theorem yd1Proj4Color_lt_four (u : Vec4Z) : yd1Proj4Color u < 4 := by
  unfold yd1Proj4Color; exact Nat.mod_lt _ (by omega)

theorem yd1Proj4Color_neg (u : Vec4Z) : yd1Proj4Color (neg4 u) = yd1Proj4Color u := by
  unfold yd1Proj4Color neg4; dsimp only; rw [orient01_neg u.x0 u.x1]

private theorem sector60_pos_bound (a b c d : Int)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b * b < 3 * (a * a))
    (hc : 0 < c) (hd : 0 ≤ d) (hdc : d * d < 3 * (c * c)) :
    (a * a + b * b) * (c * c + d * d) ≤ 4 * ((a * c + b * d) * (a * c + b * d)) := by
  have h1 : 0 ≤ (3 * (a * a) - b * b) * (3 * (c * c) - d * d) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 8 * ((b * d) * (b * d)) := Int.mul_nonneg (by omega) (sq_nonneg_v3 (b * d))
  have h3 : 0 ≤ 24 * (a * b) * (c * d) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hb))
      (Int.mul_nonneg (by omega) hd)
  have hid : 3 * (4 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d)) =
      (3 * (a * a) - b * b) * (3 * (c * c) - d * d) +
      8 * ((b * d) * (b * d)) + 24 * (a * b) * (c * d) := by grind
  have hnn : 0 ≤ 3 * (4 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d)) := by
    rw [hid]; omega
  apply Classical.byContradiction; intro hbad
  have := mul_pos_of_pos_of_neg_v3 (by omega : (0 : Int) < 3)
    (by omega : 4 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d) < 0)
  omega

private theorem sector60_mid_bound (a b c d : Int)
    (hb : 0 < b) (hab : 3 * (a * a) ≤ b * b)
    (hd : 0 < d) (hcd : 3 * (c * c) ≤ d * d) :
    (a * a + b * b) * (c * c + d * d) ≤ 4 * ((a * c + b * d) * (a * c + b * d)) := by
  let x : Int := if 0 ≤ a then a else -a
  let y : Int := if 0 ≤ c then c else -c
  have hx : 0 ≤ x := by dsimp [x]; split <;> omega
  have hy : 0 ≤ y := by dsimp [y]; split <;> omega
  have hx2 : x * x = a * a := by dsimp [x]; split <;> grind
  have hy2 : y * y = c * c := by dsimp [y]; split <;> grind
  have h3xy_sq : (3 * (x * y)) * (3 * (x * y)) ≤ (b * d) * (b * d) := by
    have hm := Int.mul_le_mul (by omega : 3 * (x * x) ≤ b * b) (by omega : 3 * (y * y) ≤ d * d)
      (Int.mul_nonneg (by omega) (sq_nonneg_v3 y)) (sq_nonneg_v3 b)
    grind
  have h3xy : 3 * (x * y) ≤ b * d :=
    sq_le_imp_le_v3 (3 * (x * y)) (b * d) (Int.mul_nonneg (by omega) (Int.mul_nonneg hx hy))
      (Int.mul_nonneg (by omega) (by omega)) h3xy_sq
  have hxy_nn : 0 ≤ x * y := Int.mul_nonneg hx hy
  have hbd_ac : b * d - x * y ≤ a * c + b * d := by
    dsimp [x, y]; by_cases ha : 0 ≤ a <;> by_cases hc : 0 ≤ c
    · rw [ite_eq_left ha, ite_eq_left hc]; have := Int.mul_nonneg ha hc; omega
    · rw [ite_eq_left ha, ite_eq_right hc]; grind
    · rw [ite_eq_right ha, ite_eq_left hc]; grind
    · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : a ≤ 0) (by omega : c ≤ 0)
      rw [ite_eq_right ha, ite_eq_right hc]; grind
  have hsq_ac : (b * d - x * y) * (b * d - x * y) ≤ (a * c + b * d) * (a * c + b * d) :=
    Int.mul_le_mul hbd_ac hbd_ac (by omega) (by omega)
  have h1 : 0 ≤ (b * b - 3 * (x * x)) * (d * d - 3 * (y * y)) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 8 * (b * d) * (b * d - 3 * (x * y)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
  have hid : 3 * (4 * ((b * d - x * y) * (b * d - x * y)) - (x * x + b * b) * (y * y + d * d)) =
      (b * b - 3 * (x * x)) * (d * d - 3 * (y * y)) + 8 * (b * d) * (b * d - 3 * (x * y)) := by
    grind
  have hnn : 0 ≤ 3 * (4 * ((b * d - x * y) * (b * d - x * y)) - (x * x + b * b) * (y * y + d * d)) := by
    rw [hid]; omega
  have hbd_le : (x * x + b * b) * (y * y + d * d) ≤ 4 * ((b * d - x * y) * (b * d - x * y)) := by
    apply Classical.byContradiction; intro hbad
    have := mul_pos_of_pos_of_neg_v3 (by omega : (0 : Int) < 3)
      (by omega : 4 * ((b * d - x * y) * (b * d - x * y)) - (x * x + b * b) * (y * y + d * d) < 0)
    omega
  rw [hx2, hy2] at hbd_le
  omega

private theorem sector45_quad_bound (a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hdc : d ≤ c) :
    (a * a + b * b) * (c * c + d * d) ≤ 2 * ((a * c + b * d) * (a * c + b * d)) := by
  have h1 : 0 ≤ (a * a - b * b) * (c * c - d * d) := by
    have := Int.mul_le_mul hba hba hb ha
    have := Int.mul_le_mul hdc hdc hd hc
    exact Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 4 * (a * b) * (c * d) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg ha hb)) (Int.mul_nonneg hc hd)
  have hid : 2 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d) =
      (a * a - b * b) * (c * c - d * d) + 4 * (a * b) * (c * d) := by grind
  omega

private theorem yd1_nonneg_ua_pos (p q : Int) (u : Vec4Z)
    (hq : 0 < q) (hp0 : 0 ≤ p) (_hpq : p ≤ q) (hu : 0 < dot4 u u)
    (hbal : (q - p) * (u.x0 * u.x0 + u.x1 * u.x1) = (q + p) * (u.x2 * u.x2 + u.x3 * u.x3)) :
    0 < u.x0 * u.x0 + u.x1 * u.x1 ∧ (u.x0 ≠ 0 ∨ u.x1 ≠ 0) := by
  have hua_pos : 0 < u.x0 * u.x0 + u.x1 * u.x1 := by
    by_cases hz : u.x0 * u.x0 + u.x1 * u.x1 = 0
    · rw [hz] at hbal
      have h0 : (q + p) * (u.x2 * u.x2 + u.x3 * u.x3) = 0 := by omega
      have : u.x2 * u.x2 + u.x3 * u.x3 = 0 := by
        by_cases hgt : 0 < u.x2 * u.x2 + u.x3 * u.x3
        · have := Int.mul_pos (by omega : 0 < q + p) hgt; omega
        · have := sq_nonneg_v3 u.x2; have := sq_nonneg_v3 u.x3; omega
      unfold dot4 at hu; omega
    · have := sq_nonneg_v3 u.x0; have := sq_nonneg_v3 u.x1; omega
  have hnz : u.x0 ≠ 0 ∨ u.x1 ≠ 0 := by
    by_cases h0 : u.x0 = 0
    · right; intro h1; rw [h0, h1] at hua_pos; omega
    · exact Or.inl h0
  exact ⟨hua_pos, hnz⟩

private theorem yd1_ub_vs_ua_excl (p q : Int) (u v : Vec4Z) (K : Int)
    (hq : 0 < q) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hK : 0 < K)
    (hthresh : K * ((q - p) * (q - p)) < (q + p) * (q + p))
    (hu : 0 < dot4 u u) (hv : 0 < dot4 v v)
    (hu_bal : (q - p) * (u.x0 * u.x0 + u.x1 * u.x1) = (q + p) * (u.x2 * u.x2 + u.x3 * u.x3))
    (hv_bal : (q - p) * (v.x0 * v.x0 + v.x1 * v.x1) = (q + p) * (v.x2 * v.x2 + v.x3 * v.x3))
    (hcos : (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) ≤
        K * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1))) :
    dot4 u v ≠ 0 := by
  let ua := u.x0 * u.x0 + u.x1 * u.x1
  let va := v.x0 * v.x0 + v.x1 * v.x1
  let ub := u.x2 * u.x2 + u.x3 * u.x3
  let vb := v.x2 * v.x2 + v.x3 * v.x3
  have hua_p := (yd1_nonneg_ua_pos p q u hq hp0 hpq hu hu_bal).1
  have hva_p := (yd1_nonneg_ua_pos p q v hq hp0 hpq hv hv_bal).1
  have h1 : (q + p) * (q + p) * (ub * vb) = (q - p) * (q - p) * (ua * va) := by
    have : ((q + p) * ub) * ((q + p) * vb) = ((q - p) * ua) * ((q - p) * va) := by
      rw [hu_bal, hv_bal]
    grind
  have hb_cs : (u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3) ≤ ub * vb := by
    have := sq_nonneg_v3 (u.x2 * v.x3 - u.x3 * v.x2); dsimp [ub, vb]; grind
  let da2 : Int := (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)
  have hKda : 0 < K * da2 := by
    have : 0 < ua * va := Int.mul_pos hua_p hva_p
    dsimp [da2, ua, va] at *; omega
  have ha_pos_dot : 0 < da2 := by
    have hk0 : K * 0 < K * da2 := by rw [Int.mul_zero]; exact hKda
    exact lt_of_mul_pos_left_v3 K 0 da2 hK hk0
  have hlt_main : (q + p) * (q + p) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) <
      (q + p) * (q + p) * da2 := by
    have hm1 := Int.mul_le_mul_of_nonneg_left hb_cs (sq_nonneg_v3 (q + p))
    have hm2 := Int.mul_le_mul_of_nonneg_left hcos (sq_nonneg_v3 (q - p))
    have hm3 := Int.mul_lt_mul_of_pos_right hthresh ha_pos_dot
    have hL : (q + p) * (q + p) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) ≤
        (q + p) * (q + p) * (ub * vb) := hm1
    have hM1 : (q + p) * (q + p) * (ub * vb) = (q - p) * (q - p) * (ua * va) := h1
    have hM2 : (q - p) * (q - p) * (ua * va) ≤ (q - p) * (q - p) * (K * da2) := by
      dsimp [ua, va]; exact hm2
    have hR : (q - p) * (q - p) * (K * da2) = K * ((q - p) * (q - p)) * da2 := by grind
    omega
  have hqp2 : 0 < (q + p) * (q + p) := Int.mul_pos (by omega) (by omega)
  have h_sq_gt : (u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3) < da2 :=
    lt_of_mul_pos_left_v3 ((q + p) * (q + p)) _ da2 hqp2 hlt_main
  intro hdot0
  have hsp : u.x2 * v.x2 + u.x3 * v.x3 = -(u.x0 * v.x0 + u.x1 * v.x1) := by
    unfold dot4 at hdot0; omega
  rw [hsp] at h_sq_gt
  have : (-(u.x0 * v.x0 + u.x1 * v.x1)) * (-(u.x0 * v.x0 + u.x1 * v.x1)) =
      (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1) := by grind
  omega

theorem noncentral_k4_obstruction_and_yd1_c_3_4_part
    (h1 h2 h3 h4 c R : Int) (p q : Int) (u v : Vec4Z) :
    (0 < R → h1 + h2 + h3 + h4 = 0 →
      ∀ s0 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 y0 y1 y2 y3 : Int,
        s0 + t0 + x0 + y0 = R → s1 + t1 + x1 + y1 = R →
        s2 + t2 + x2 + y2 = R → s3 + t3 + x3 + y3 = R →
        h1 * s0 + h2 * s1 + h3 * s2 + h4 * s3 = c * R →
        h1 * t0 + h2 * t1 + h3 * t2 + h4 * t3 = c * R →
        h1 * x0 + h2 * x1 + h3 * x2 + h4 * x3 = c * R →
        h1 * y0 + h2 * y1 + h3 * y2 + h4 * y3 = c * R →
        c = 0) ∧
    ((∀ z0 z1 z2 z3 s0 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 : Int,
        0 < R →
        0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → z0 + z1 + z2 + z3 = R →
        s0 + t0 + x0 + z0 = R → s1 + t1 + x1 + z1 = R →
        s2 + t2 + x2 + z2 = R → s3 + t3 + x3 + z3 = R →
        q > 0 →
        q * (s0 + s1 - s2 - s3) = p * R →
        q * (t0 + t1 - t2 - t3) = p * R →
        q * (x0 + x1 - x2 - x3) = p * R →
        (-q ≤ 3 * p ∧ 3 * p ≤ q)) ∧
      (dot4_23 (k3Witness_c1_3[0]!) (k3Witness_c1_3[0]!) = ⟨6, 0, 0, 0⟩ ∧
       dot4_23 (k3Witness_c1_3[1]!) (k3Witness_c1_3[1]!) = ⟨6, 0, 0, 0⟩ ∧
       dot4_23 (k3Witness_c1_3[2]!) (k3Witness_c1_3[2]!) = ⟨6, 0, 0, 0⟩ ∧
       dot4_23 (k3Witness_c1_3[0]!) (k3Witness_c1_3[1]!) = ⟨0, 0, 0, 0⟩ ∧
       dot4_23 (k3Witness_c1_3[0]!) (k3Witness_c1_3[2]!) = ⟨0, 0, 0, 0⟩ ∧
       dot4_23 (k3Witness_c1_3[1]!) (k3Witness_c1_3[2]!) = ⟨0, 0, 0, 0⟩)) ∧
    yd1Proj3Color u < 3 ∧ yd1Proj3Color (neg4 u) = yd1Proj3Color u ∧
    ((0 < q ∧ 0 ≤ p ∧ p ≤ q ∧ q < 3 * p ∧ 0 < dot4 u u ∧ 0 < dot4 v v ∧
      (q - p) * (u.x0 * u.x0 + u.x1 * u.x1) = (q + p) * (u.x2 * u.x2 + u.x3 * u.x3) ∧
      (q - p) * (v.x0 * v.x0 + v.x1 * v.x1) = (q + p) * (v.x2 * v.x2 + v.x3 * v.x3) ∧
      yd1Proj3Color u = yd1Proj3Color v) →
      dot4 u v ≠ 0) ∧
    yd1Proj4Color u < 4 ∧ yd1Proj4Color (neg4 u) = yd1Proj4Color u ∧
    ((17 + 3) * (17 + 3) > 2 * (17 - 3) * (17 - 3)) ∧
    ((0 < q ∧ 0 ≤ p ∧ p ≤ q ∧ 2 * (q - p) * (q - p) < (q + p) * (q + p) ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      (q - p) * (u.x0 * u.x0 + u.x1 * u.x1) = (q + p) * (u.x2 * u.x2 + u.x3 * u.x3) ∧
      (q - p) * (v.x0 * v.x0 + v.x1 * v.x1) = (q + p) * (v.x2 * v.x2 + v.x3 * v.x3) ∧
      yd1Proj4Color u = yd1Proj4Color v) →
      dot4 u v ≠ 0) := by
  refine ⟨?_, ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩,
    yd1Proj3Color_lt_three u, yd1Proj3Color_neg u, ?_,
    yd1Proj4Color_lt_four u, yd1Proj4Color_neg u, by decide, ?_⟩
  · intro hR htr s0 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 y0 y1 y2 y3
      hs0 hs1 hs2 hs3 hr1 hr2 hr3 hr4
    have h4cR : 4 * (c * R) = (h1 + h2 + h3 + h4) * R := by
      calc 4 * (c * R)
          = (h1 * s0 + h2 * s1 + h3 * s2 + h4 * s3) +
            (h1 * t0 + h2 * t1 + h3 * t2 + h4 * t3) +
            (h1 * x0 + h2 * x1 + h3 * x2 + h4 * x3) +
            (h1 * y0 + h2 * y1 + h3 * y2 + h4 * y3) := by rw [hr1, hr2, hr3, hr4]; grind
        _ = h1 * (s0 + t0 + x0 + y0) + h2 * (s1 + t1 + x1 + y1) +
            h3 * (s2 + t2 + x2 + y2) + h4 * (s3 + t3 + x3 + y3) := by grind
        _ = h1 * R + h2 * R + h3 * R + h4 * R := by rw [hs0, hs1, hs2, hs3]
        _ = (h1 + h2 + h3 + h4) * R := by grind
    rw [htr] at h4cR
    have h0r : (0 : Int) * R = 0 := Int.zero_mul R
    rw [h0r] at h4cR
    have hcR : c * R = 0 := by omega
    apply Classical.byContradiction; intro hc0
    by_cases hgt : 0 < c
    · have := Int.mul_pos hgt hR; omega
    · have := Int.mul_neg_of_neg_of_pos (by omega : c < 0) hR; omega
  · intro z0 z1 z2 z3 s0 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3
      hR hz0 hz1 hz2 hz3 hzsum hc0 hc1 hc2 hc3 hq hk1 hk2 hk3
    have hq_sum : q * (z0 + z1 - z2 - z3) + 3 * (p * R) = 0 := by
      calc q * (z0 + z1 - z2 - z3) + 3 * (p * R)
          = q * (z0 + z1 - z2 - z3) + (q * (s0 + s1 - s2 - s3) + q * (t0 + t1 - t2 - t3) + q * (x0 + x1 - x2 - x3)) := by
              rw [hk1, hk2, hk3]; grind
        _ = q * ((s0 + t0 + x0 + z0) + (s1 + t1 + x1 + z1) - (s2 + t2 + x2 + z2) - (s3 + t3 + x3 + z3)) := by grind
        _ = q * (R + R - R - R) := by rw [hc0, hc1, hc2, hc3]
        _ = 0 := by grind
    have hlo : -(q * R) ≤ q * (z0 + z1 - z2 - z3) := by
      rw [show -(q * R) = q * (-R) by grind]
      exact Int.mul_le_mul_of_nonneg_left (by omega : -R ≤ z0 + z1 - z2 - z3) (by omega)
    have hup : q * (z0 + z1 - z2 - z3) ≤ q * R :=
      Int.mul_le_mul_of_nonneg_left (by omega : z0 + z1 - z2 - z3 ≤ R) (by omega)
    have h3pr : -(q * R) ≤ 3 * (p * R) ∧ 3 * (p * R) ≤ q * R := by omega
    have hqlo : R * (-(3 * p)) ≤ R * q := by
      have : R * (-(3 * p)) = -(3 * (p * R)) := by grind
      have : R * q = q * R := by grind
      omega
    have hqup : R * (3 * p) ≤ R * q := by
      have : R * (3 * p) = 3 * (p * R) := by grind
      have : R * q = q * R := by grind
      omega
    have hlo' : R * (-q) ≤ R * (3 * p) := by
      have : R * (-q) = -(R * q) := by grind
      have : R * (-(3 * p)) = -(R * (3 * p)) := by grind
      omega
    exact ⟨by have : -q ≤ 3 * p := le_of_mul_pos_left_v3 R (-q) (3 * p) hR hlo'; omega,
           le_of_mul_pos_left_v3 R (3 * p) q hR hqup⟩
  · rintro ⟨hq, hp0, hpq, h3pq, hu, hv, hu_bal, hv_bal, hcol⟩
    have hqu := yd1_nonneg_ua_pos p q u hq hp0 hpq hu hu_bal
    have hqv := yd1_nonneg_ua_pos p q v hq hp0 hpq hv hv_bal
    let ou := orient01 u.x0 u.x1
    let ov := orient01 v.x0 v.x1
    have houU : upperHalf2 ou.x ou.y = true := orient01_upper u.x0 u.x1 hqu.2
    have hovU : upperHalf2 ov.x ov.y = true := orient01_upper v.x0 v.x1 hqv.2
    have hou_y : 0 ≤ ou.y := by
      unfold upperHalf2 at houU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houU; omega
    have hov_y : 0 ≤ ov.y := by
      unfold upperHalf2 at hovU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hovU; omega
    have hcos4 : (ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y) ≤
        4 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
      unfold yd1Proj3Color at hcol
      dsimp only at hcol
      change (if 0 < ou.x && ou.y * ou.y < 3 * (ou.x * ou.x) then 0
              else if ou.x < 0 && ou.y * ou.y < 3 * (ou.x * ou.x) then 2 else 1) =
             (if 0 < ov.x && ov.y * ov.y < 3 * (ov.x * ov.x) then 0
              else if ov.x < 0 && ov.y * ov.y < 3 * (ov.x * ov.x) then 2 else 1) at hcol
      by_cases hp0b : 0 < ou.x ∧ ou.y * ou.y < 3 * (ou.x * ou.x)
      · have hbt : (decide (0 < ou.x) && decide (ou.y * ou.y < 3 * (ou.x * ou.x))) = true := by
          rw [decide_eq_true hp0b.1, decide_eq_true hp0b.2]; rfl
        by_cases hq0b : 0 < ov.x ∧ ov.y * ov.y < 3 * (ov.x * ov.x)
        · exact sector60_pos_bound ou.x ou.y ov.x ov.y hp0b.1 hou_y hp0b.2 hq0b.1 hov_y hq0b.2
        · have hqb : (decide (0 < ov.x) && decide (ov.y * ov.y < 3 * (ov.x * ov.x))) = false := by
            by_cases h : 0 < ov.x
            · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h]; rfl
          rw [ite_eq_left hbt, ite_eq_right (bool_ne_true_of_eq_false hqb)] at hcol
          split at hcol <;> omega
      · have hbf : (decide (0 < ou.x) && decide (ou.y * ou.y < 3 * (ou.x * ou.x))) = false := by
          by_cases h : 0 < ou.x
          · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false h]; rfl
        by_cases hq0b : 0 < ov.x ∧ ov.y * ov.y < 3 * (ov.x * ov.x)
        · have hqt : (decide (0 < ov.x) && decide (ov.y * ov.y < 3 * (ov.x * ov.x))) = true := by
            rw [decide_eq_true hq0b.1, decide_eq_true hq0b.2]; rfl
          rw [ite_eq_right (bool_ne_true_of_eq_false hbf), ite_eq_left hqt] at hcol
          split at hcol <;> omega
        · have hqf : (decide (0 < ov.x) && decide (ov.y * ov.y < 3 * (ov.x * ov.x))) = false := by
            by_cases h : 0 < ov.x
            · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h]; rfl
          rw [ite_eq_right (bool_ne_true_of_eq_false hbf),
              ite_eq_right (bool_ne_true_of_eq_false hqf)] at hcol
          by_cases hp2b : ou.x < 0 ∧ ou.y * ou.y < 3 * (ou.x * ou.x)
          · have hb2t : (decide (ou.x < 0) && decide (ou.y * ou.y < 3 * (ou.x * ou.x))) = true := by
              rw [decide_eq_true hp2b.1, decide_eq_true hp2b.2]; rfl
            by_cases hq2b : ov.x < 0 ∧ ov.y * ov.y < 3 * (ov.x * ov.x)
            · have h2 := sector60_pos_bound (-ou.x) ou.y (-ov.x) ov.y
                (by omega) hou_y (by grind) (by omega) hov_y (by grind)
              have hs1 : (-ou.x) * (-ou.x) + ou.y * ou.y = ou.x * ou.x + ou.y * ou.y := by grind
              have hs2 : (-ov.x) * (-ov.x) + ov.y * ov.y = ov.x * ov.x + ov.y * ov.y := by grind
              have hs3 : (-ou.x) * (-ov.x) + ou.y * ov.y = ou.x * ov.x + ou.y * ov.y := by grind
              rw [hs1, hs2, hs3] at h2; exact h2
            · have hq2f : (decide (ov.x < 0) && decide (ov.y * ov.y < 3 * (ov.x * ov.x))) = false := by
                by_cases h : ov.x < 0
                · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
                · rw [decide_eq_false h]; rfl
              rw [ite_eq_left hb2t, ite_eq_right (bool_ne_true_of_eq_false hq2f)] at hcol; omega
          · have hb2f : (decide (ou.x < 0) && decide (ou.y * ou.y < 3 * (ou.x * ou.x))) = false := by
              by_cases h : ou.x < 0
              · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
              · rw [decide_eq_false h]; rfl
            by_cases hq2b : ov.x < 0 ∧ ov.y * ov.y < 3 * (ov.x * ov.x)
            · have hq2t : (decide (ov.x < 0) && decide (ov.y * ov.y < 3 * (ov.x * ov.x))) = true := by
                rw [decide_eq_true hq2b.1, decide_eq_true hq2b.2]; rfl
              rw [ite_eq_right (bool_ne_true_of_eq_false hb2f), ite_eq_left hq2t] at hcol; omega
            · have hu_m : 3 * (ou.x * ou.x) ≤ ou.y * ou.y := by
                by_cases h1 : 0 < ou.x
                · omega
                · by_cases h2 : ou.x < 0
                  · omega
                  · have hx0 : ou.x = 0 := by omega
                    rw [hx0]; exact sq_nonneg_v3 ou.y
              have hv_m : 3 * (ov.x * ov.x) ≤ ov.y * ov.y := by
                by_cases h1 : 0 < ov.x
                · omega
                · by_cases h2 : ov.x < 0
                  · omega
                  · have hx0 : ov.x = 0 := by omega
                    rw [hx0]; exact sq_nonneg_v3 ov.y
              have hu_yp : 0 < ou.y := by
                rcases Int.lt_or_eq_of_le hou_y with h | h0
                · exact h
                · rw [← h0] at hu_m
                  have : ou.x = 0 := by
                    by_cases hx : ou.x = 0; exact hx
                    exfalso
                    by_cases hp : 0 < ou.x
                    · have := Int.mul_pos hp hp; omega
                    · have := Int.mul_pos_of_neg_of_neg (by omega : ou.x < 0) (by omega : ou.x < 0); omega
                  unfold upperHalf2 at houU; rw [this, ← h0] at houU; cases houU
              have hv_yp : 0 < ov.y := by
                rcases Int.lt_or_eq_of_le hov_y with h | h0
                · exact h
                · rw [← h0] at hv_m
                  have : ov.x = 0 := by
                    by_cases hx : ov.x = 0; exact hx
                    exfalso
                    by_cases hp : 0 < ov.x
                    · have := Int.mul_pos hp hp; omega
                    · have := Int.mul_pos_of_neg_of_neg (by omega : ov.x < 0) (by omega : ov.x < 0); omega
                  unfold upperHalf2 at hovU; rw [this, ← h0] at hovU; cases hovU
              exact sector60_mid_bound ou.x ou.y ov.x ov.y hu_yp hu_m hv_yp hv_m
    have hdp := orient01_dot_sq u.x0 u.x1 v.x0 v.x1
    dsimp only at hdp
    have hcos_uv : (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) ≤
        4 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) := by
      have hm1 : (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) =
          (ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y) := by
        rw [hdp.1, hdp.2.1]
      have hm2 : 4 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) =
          4 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
        rw [hdp.2.2]
      rw [hm1, hm2]; exact hcos4
    exact yd1_ub_vs_ua_excl p q u v 4 hq hp0 hpq (by omega)
      (by
        have hm := Int.mul_lt_mul' (by omega : 2 * (q - p) ≤ q + p) (by omega : 2 * (q - p) < q + p)
          (by omega : 0 ≤ 2 * (q - p)) (by omega : 0 < q + p)
        have : (2 * (q - p)) * (2 * (q - p)) = 4 * ((q - p) * (q - p)) := by grind
        omega)
      hu hv hu_bal hv_bal hcos_uv
  · rintro ⟨hq, hp0, hpq, hthresh4, hu, hv, hu_bal, hv_bal, hcol⟩
    have hqu := yd1_nonneg_ua_pos p q u hq hp0 hpq hu hu_bal
    have hqv := yd1_nonneg_ua_pos p q v hq hp0 hpq hv hv_bal
    let ou := orient01 u.x0 u.x1
    let ov := orient01 v.x0 v.x1
    have houU : upperHalf2 ou.x ou.y = true := orient01_upper u.x0 u.x1 hqu.2
    have hovU : upperHalf2 ov.x ov.y = true := orient01_upper v.x0 v.x1 hqv.2
    have hou_oct : octant8 ou < 4 ∧
        ((octant8 ou = 0 ∧ 0 < ou.x ∧ 0 ≤ ou.y ∧ ou.y < ou.x) ∨
         (octant8 ou = 1 ∧ 0 < ou.x ∧ 0 ≤ ou.y ∧ ou.x ≤ ou.y) ∨
         (octant8 ou = 2 ∧ ou.x ≤ 0 ∧ 0 < ou.y ∧ -ou.x < ou.y) ∨
         (octant8 ou = 3 ∧ ou.x ≤ 0 ∧ 0 < ou.y ∧ ou.y ≤ -ou.x)) := by
      unfold upperHalf2 at houU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houU
      unfold octant8
      split
      · next h =>
        split
        · exact ⟨by omega, Or.inl ⟨rfl, h.1, h.2, by assumption⟩⟩
        · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, h.1, h.2, by omega⟩)⟩
      · split
        · next h =>
          split
          · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2, by assumption⟩))⟩
          · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨rfl, h.1, h.2, by omega⟩))⟩
        · omega
    have hov_oct : octant8 ov < 4 ∧
        ((octant8 ov = 0 ∧ 0 < ov.x ∧ 0 ≤ ov.y ∧ ov.y < ov.x) ∨
         (octant8 ov = 1 ∧ 0 < ov.x ∧ 0 ≤ ov.y ∧ ov.x ≤ ov.y) ∨
         (octant8 ov = 2 ∧ ov.x ≤ 0 ∧ 0 < ov.y ∧ -ov.x < ov.y) ∨
         (octant8 ov = 3 ∧ ov.x ≤ 0 ∧ 0 < ov.y ∧ ov.y ≤ -ov.x)) := by
      unfold upperHalf2 at hovU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hovU
      unfold octant8
      split
      · next h =>
        split
        · exact ⟨by omega, Or.inl ⟨rfl, h.1, h.2, by assumption⟩⟩
        · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, h.1, h.2, by omega⟩)⟩
      · split
        · next h =>
          split
          · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2, by assumption⟩))⟩
          · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨rfl, h.1, h.2, by omega⟩))⟩
        · omega
    have hoct_eq : octant8 ou = octant8 ov := by
      unfold yd1Proj4Color at hcol
      change octant8 ou % 4 = octant8 ov % 4 at hcol
      omega
    have hcos2 : (ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y) ≤
        2 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
      rcases hou_oct.2 with ⟨h0, hx1, hy1, hlt1⟩ | ⟨h1, hx1, hy1, hle1⟩ |
          ⟨h2, hx1, hy1, hlt1⟩ | ⟨h3, hx1, hy1, hle1⟩ <;>
      rcases hov_oct.2 with ⟨g0, gx1, gy1, glt1⟩ | ⟨g1, gx1, gy1, gle1⟩ |
          ⟨g2, gx1, gy1, glt1⟩ | ⟨g3, gx1, gy1, gle1⟩ <;>
      try omega
      · exact sector45_quad_bound ou.x ou.y ov.x ov.y (by omega) hy1 (by omega) (by omega) gy1 (by omega)
      · have h := sector45_quad_bound ou.y ou.x ov.y ov.x hy1 (by omega) hle1 gy1 (by omega) gle1; grind
      · have h := sector45_quad_bound ou.y (-ou.x) ov.y (-ov.x) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega); grind
      · have h := sector45_quad_bound (-ou.x) ou.y (-ov.x) ov.y (by omega) (by omega) hle1
          (by omega) (by omega) gle1; grind
    have hdp := orient01_dot_sq u.x0 u.x1 v.x0 v.x1
    dsimp only at hdp
    have hcos_uv : (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) ≤
        2 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) := by
      have hm1 : (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) =
          (ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y) := by
        rw [hdp.1, hdp.2.1]
      have hm2 : 2 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) =
          2 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
        rw [hdp.2.2]
      rw [hm1, hm2]; exact hcos2
    exact yd1_ub_vs_ua_excl p q u v 2 hq hp0 hpq (by omega) (by grind) hu hv hu_bal hv_bal hcos_uv

-- ===========================================================================
-- 6. Y_{D1,c} 6-/5-Part Bounds, Great Circle RP^1, and Ky Fan Single-Piece Bound
-- ===========================================================================

def sector30_1 (a b : Int) : Nat :=
  if 3 * (b * b) ≤ a * a then 0
  else if 3 * (a * a) ≤ b * b then 2
  else 1

def yd1Proj6Color (u : Vec4Z) : Nat :=
  let o := orient01 u.x0 u.x1
  if 0 < o.x then sector30_1 o.x o.y
  else 3 + sector30_1 o.y (-o.x)

theorem yd1Proj6Color_lt_six (u : Vec4Z) : yd1Proj6Color u < 6 := by
  unfold yd1Proj6Color sector30_1
  dsimp only
  split
  · split
    · omega
    · split <;> omega
  · split
    · omega
    · split <;> omega

theorem yd1Proj6Color_neg (u : Vec4Z) : yd1Proj6Color (neg4 u) = yd1Proj6Color u := by
  unfold yd1Proj6Color neg4; dsimp only; rw [orient01_neg u.x0 u.x1]

private theorem sector30_quad_bound (a b c d : Int)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (hsec : sector30_1 a b = sector30_1 c d) :
    3 * ((a * a + b * b) * (c * c + d * d)) ≤ 4 * ((a * c + b * d) * (a * c + b * d)) := by
  unfold sector30_1 at hsec
  by_cases ha0 : 3 * (b * b) ≤ a * a
  · by_cases hc0 : 3 * (d * d) ≤ c * c
    · have hba : b ≤ a := sq_le_imp_le_v3 b a hb (by omega) (by have := sq_nonneg_v3 b; omega)
      have hdc : d ≤ c := sq_le_imp_le_v3 d c hd (by omega) (by have := sq_nonneg_v3 d; omega)
      have hac : b * d ≤ a * c := Int.mul_le_mul hba hdc hd (by omega)
      have h1 : 0 ≤ (a * a - 3 * (b * b)) * (c * c - 3 * (d * d)) :=
        (Int.mul_nonneg (by omega) (by omega))
      have h2 : 0 ≤ 8 * (b * d) * (a * c - b * d) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hb hd)) (by omega)
      have hid : 4 * ((a * c + b * d) * (a * c + b * d)) - 3 * ((a * a + b * b) * (c * c + d * d)) =
          (a * a - 3 * (b * b)) * (c * c - 3 * (d * d)) + 8 * (b * d) * (a * c - b * d) := by grind
      omega
    · rw [ite_eq_left ha0, ite_eq_right hc0] at hsec
      split at hsec <;> omega
  · by_cases hc0 : 3 * (d * d) ≤ c * c
    · rw [ite_eq_right ha0, ite_eq_left hc0] at hsec
      split at hsec <;> omega
    · rw [ite_eq_right ha0, ite_eq_right hc0] at hsec
      by_cases ha2 : 3 * (a * a) ≤ b * b
      · by_cases hc2 : 3 * (c * c) ≤ d * d
        · have hba : a ≤ b := sq_le_imp_le_v3 a b (by omega) hb (by have := sq_nonneg_v3 a; omega)
          have hdc : c ≤ d := sq_le_imp_le_v3 c d (by omega) hd (by have := sq_nonneg_v3 c; omega)
          have hac : a * c ≤ b * d := Int.mul_le_mul hba hdc (by omega) hb
          have h1 : 0 ≤ (b * b - 3 * (a * a)) * (d * d - 3 * (c * c)) :=
            Int.mul_nonneg (by omega) (by omega)
          have h2 : 0 ≤ 8 * (a * c) * (b * d - a * c) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
          have hid : 4 * ((a * c + b * d) * (a * c + b * d)) - 3 * ((a * a + b * b) * (c * c + d * d)) =
              (b * b - 3 * (a * a)) * (d * d - 3 * (c * c)) + 8 * (a * c) * (b * d - a * c) := by grind
          omega
        · rw [ite_eq_left ha2, ite_eq_right hc2] at hsec; omega
      · by_cases hc2 : 3 * (c * c) ≤ d * d
        · rw [ite_eq_right ha2, ite_eq_left hc2] at hsec; omega
        · have had_sq : (a * d) * (a * d) ≤ (3 * (b * c)) * (3 * (b * c)) := by
            have hm := Int.mul_le_mul (by omega : a * a ≤ 3 * (b * b)) (by omega : d * d ≤ 3 * (c * c))
              (sq_nonneg_v3 d) (Int.mul_nonneg (by omega) (sq_nonneg_v3 b))
            grind
          have hbc_sq : (b * c) * (b * c) ≤ (3 * (a * d)) * (3 * (a * d)) := by
            have hm := Int.mul_le_mul (by omega : b * b ≤ 3 * (a * a)) (by omega : c * c ≤ 3 * (d * d))
              (sq_nonneg_v3 c) (Int.mul_nonneg (by omega) (sq_nonneg_v3 a))
            grind
          have had_le : a * d ≤ 3 * (b * c) :=
            sq_le_imp_le_v3 (a * d) (3 * (b * c)) (Int.mul_nonneg (by omega) hd)
              (Int.mul_nonneg (by omega) (Int.mul_nonneg hb (by omega))) had_sq
          have hbc_le : b * c ≤ 3 * (a * d) :=
            sq_le_imp_le_v3 (b * c) (3 * (a * d)) (Int.mul_nonneg hb (by omega))
              (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hd)) hbc_sq
          have h1 : 0 ≤ (a * c - b * d) * (a * c - b * d) := sq_nonneg_v3 _
          have h2 : 0 ≤ (3 * (b * c) - a * d) * (3 * (a * d) - b * c) :=
            Int.mul_nonneg (by omega) (by omega)
          have hid : 4 * ((a * c + b * d) * (a * c + b * d)) - 3 * ((a * a + b * b) * (c * c + d * d)) =
              (a * c - b * d) * (a * c - b * d) + (3 * (b * c) - a * d) * (3 * (a * d) - b * c) := by
            grind
          omega

theorem yd1_c_5_6_part_bounds_and_great_circle_norm (c_num c_den : Int) (u v : Vec4Z) :
    (∀ r2 s2 : Int, 2 * r2 = c_den + c_num → 2 * s2 = c_den - c_num →
      2 * (r2 + s2) = 2 * c_den ∧ 2 * (r2 - s2) = 2 * c_num) ∧
    yd1Proj6Color u < 6 ∧ yd1Proj6Color (neg4 u) = yd1Proj6Color u ∧
    ((3 * (13 + 1) * (13 + 1) > 4 * (13 - 1) * (13 - 1)) ∧
     (5 * (9 + 1) * (9 + 1) > (3 * 9 - 5 * 1) * (3 * 9 - 5 * 1)) ∧
     (ZPhi.mul ZPhi.phi ZPhi.phi = ZPhi.add ZPhi.one ZPhi.phi)) ∧
    ((0 < c_den ∧ 0 ≤ c_num ∧ c_num ≤ c_den ∧
      4 * (c_den - c_num) * (c_den - c_num) < 3 * (c_den + c_num) * (c_den + c_num) ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      (c_den - c_num) * (u.x0 * u.x0 + u.x1 * u.x1) = (c_den + c_num) * (u.x2 * u.x2 + u.x3 * u.x3) ∧
      (c_den - c_num) * (v.x0 * v.x0 + v.x1 * v.x1) = (c_den + c_num) * (v.x2 * v.x2 + v.x3 * v.x3) ∧
      yd1Proj6Color u = yd1Proj6Color v) →
      dot4 u v ≠ 0) ∧
    ((0 < c_den ∧ c_den ≤ 9 * c_num ∧ c_num ≤ c_den) →
      5 * (c_den + c_num) * (c_den + c_num) >
        (3 * c_den - 5 * c_num) * (3 * c_den - 5 * c_num)) ∧
    (∀ h1 h2 h3 h4 R a1 a2 a3 a4 : Int,
      0 < R → h4 ≤ h3 → h3 ≤ h2 → h2 ≤ h1 →
      0 ≤ a1 → a1 ≤ R → 0 ≤ a2 → a2 ≤ R → 0 ≤ a3 → a3 ≤ R → 0 ≤ a4 → a4 ≤ R →
      a1 + a2 + a3 + a4 = 2 * R →
      h1 * a1 + h2 * a2 + h3 * a3 + h4 * a4 ≤ (h1 + h2) * R) := by
  refine ⟨?_, yd1Proj6Color_lt_six u, yd1Proj6Color_neg u, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro r2 s2 hr hs; omega
  · rintro ⟨hq, hp0, hpq, hthresh6, hu, hv, hu_bal, hv_bal, hcol⟩
    have hqu := yd1_nonneg_ua_pos c_num c_den u hq hp0 hpq hu hu_bal
    have hqv := yd1_nonneg_ua_pos c_num c_den v hq hp0 hpq hv hv_bal
    let ou := orient01 u.x0 u.x1
    let ov := orient01 v.x0 v.x1
    have houU : upperHalf2 ou.x ou.y = true := orient01_upper u.x0 u.x1 hqu.2
    have hovU : upperHalf2 ov.x ov.y = true := orient01_upper v.x0 v.x1 hqv.2
    have hou_y : 0 ≤ ou.y := by
      unfold upperHalf2 at houU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houU; omega
    have hov_y : 0 ≤ ov.y := by
      unfold upperHalf2 at hovU
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hovU; omega
    have hs30_lt : ∀ a b : Int, sector30_1 a b < 3 := by
      intro a b; unfold sector30_1; split
      · omega
      · split <;> omega
    have hcos_ratio : 3 * ((ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y)) ≤
        4 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
      unfold yd1Proj6Color at hcol
      dsimp only at hcol
      change (if 0 < ou.x then sector30_1 ou.x ou.y else 3 + sector30_1 ou.y (-ou.x)) =
             (if 0 < ov.x then sector30_1 ov.x ov.y else 3 + sector30_1 ov.y (-ov.x)) at hcol
      by_cases hx1 : 0 < ou.x <;> by_cases hx2 : 0 < ov.x
      · rw [ite_eq_left hx1, ite_eq_left hx2] at hcol
        exact sector30_quad_bound ou.x ou.y ov.x ov.y hx1 hou_y hx2 hov_y hcol
      · rw [ite_eq_left hx1, ite_eq_right hx2] at hcol
        have := hs30_lt ou.x ou.y; omega
      · rw [ite_eq_right hx1, ite_eq_left hx2] at hcol
        have := hs30_lt ov.x ov.y; omega
      · rw [ite_eq_right hx1, ite_eq_right hx2] at hcol
        have huy_p : 0 < ou.y := by
          rcases Int.lt_or_eq_of_le hou_y with h | h0; exact h
          unfold upperHalf2 at houU
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houU
          omega
        have hvy_p : 0 < ov.y := by
          rcases Int.lt_or_eq_of_le hov_y with h | h0; exact h
          unfold upperHalf2 at hovU
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hovU
          omega
        have h := sector30_quad_bound ou.y (-ou.x) ov.y (-ov.x) huy_p (by omega) hvy_p (by omega) (by omega)
        have hs1 : ou.y * ou.y + (-ou.x) * (-ou.x) = ou.x * ou.x + ou.y * ou.y := by grind
        have hs2 : ov.y * ov.y + (-ov.x) * (-ov.x) = ov.x * ov.x + ov.y * ov.y := by grind
        have hs3 : ou.y * ov.y + (-ou.x) * (-ov.x) = ou.x * ov.x + ou.y * ov.y := by grind
        rw [hs1, hs2, hs3] at h; exact h
    have hdp := orient01_dot_sq u.x0 u.x1 v.x0 v.x1
    dsimp only at hdp
    have hcos_uv : 3 * ((u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1)) ≤
        4 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) := by
      have hm1 : 3 * ((u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1)) =
          3 * ((ou.x * ou.x + ou.y * ou.y) * (ov.x * ov.x + ov.y * ov.y)) := by
        rw [hdp.1, hdp.2.1]
      have hm2 : 4 * ((u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)) =
          4 * ((ou.x * ov.x + ou.y * ov.y) * (ou.x * ov.x + ou.y * ov.y)) := by
        rw [hdp.2.2]
      rw [hm1, hm2]; exact hcos_ratio
    let ua := u.x0 * u.x0 + u.x1 * u.x1
    let va := v.x0 * v.x0 + v.x1 * v.x1
    let ub := u.x2 * u.x2 + u.x3 * u.x3
    let vb := v.x2 * v.x2 + v.x3 * v.x3
    have h1 : (c_den + c_num) * (c_den + c_num) * (ub * vb) =
        (c_den - c_num) * (c_den - c_num) * (ua * va) := by
      have hbal : ((c_den + c_num) * ub) * ((c_den + c_num) * vb) =
          ((c_den - c_num) * ua) * ((c_den - c_num) * va) := by rw [hu_bal, hv_bal]
      rw [← mul_pair_assoc_v3 (c_den + c_num) ub vb, hbal, mul_pair_assoc_v3 (c_den - c_num) ua va]
    have hb_cs : (u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3) ≤ ub * vb := by
      have := sq_nonneg_v3 (u.x2 * v.x3 - u.x3 * v.x2); dsimp [ub, vb]; grind
    let da2 : Int := (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1)
    have h4da : 0 < 4 * da2 := by
      have : 0 < 3 * (ua * va) := Int.mul_pos (by omega) (Int.mul_pos hqu.1 hqv.1)
      dsimp [da2, ua, va] at *; omega
    have ha_pos_dot : 0 < da2 := by
      have h40 : 4 * 0 < 4 * da2 := by rw [Int.mul_zero]; exact h4da
      exact lt_of_mul_pos_left_v3 4 0 da2 (by omega) h40
    have hlt_main :
        3 * (c_den + c_num) * (c_den + c_num) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) <
        3 * (c_den + c_num) * (c_den + c_num) * da2 := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hb_cs (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (sq_nonneg_v3 (c_den + c_num)))
      have hm2 := Int.mul_le_mul_of_nonneg_left hcos_uv (sq_nonneg_v3 (c_den - c_num))
      have hm3 := Int.mul_lt_mul_of_pos_right hthresh6 ha_pos_dot
      have hL : 3 * (c_den + c_num) * (c_den + c_num) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) ≤
          3 * (c_den + c_num) * (c_den + c_num) * (ub * vb) := by
        have h3a : 3 * (c_den + c_num) * (c_den + c_num) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) =
            3 * ((c_den + c_num) * (c_den + c_num)) * ((u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3)) := by grind
        have h3b : 3 * (c_den + c_num) * (c_den + c_num) * (ub * vb) =
            3 * ((c_den + c_num) * (c_den + c_num)) * (ub * vb) := by grind
        rw [h3a, h3b]; exact hm1
      have hM1 : 3 * (c_den + c_num) * (c_den + c_num) * (ub * vb) =
          (c_den - c_num) * (c_den - c_num) * (3 * (ua * va)) := by
        have : 3 * (c_den + c_num) * (c_den + c_num) * (ub * vb) =
            3 * ((c_den + c_num) * (c_den + c_num) * (ub * vb)) := by grind
        rw [this, h1]; grind
      have hM2 : (c_den - c_num) * (c_den - c_num) * (3 * (ua * va)) ≤
          (c_den - c_num) * (c_den - c_num) * (4 * da2) := by
        dsimp [ua, va, da2]; exact hm2
      have hR : (c_den - c_num) * (c_den - c_num) * (4 * da2) =
          4 * (c_den - c_num) * (c_den - c_num) * da2 := by grind
      omega
    have hqp2 : 0 < 3 * (c_den + c_num) * (c_den + c_num) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    have h_sq_gt : (u.x2 * v.x2 + u.x3 * v.x3) * (u.x2 * v.x2 + u.x3 * v.x3) < da2 :=
      lt_of_mul_pos_left_v3 (3 * (c_den + c_num) * (c_den + c_num)) _ da2 hqp2 hlt_main
    intro hdot0
    have hsp : u.x2 * v.x2 + u.x3 * v.x3 = -(u.x0 * v.x0 + u.x1 * v.x1) := by
      unfold dot4 at hdot0; omega
    rw [hsp] at h_sq_gt
    have : (-(u.x0 * v.x0 + u.x1 * v.x1)) * (-(u.x0 * v.x0 + u.x1 * v.x1)) =
        (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1) := by grind
    omega
  · rintro ⟨hden, h9, hle⟩
    have hnum_pos : 0 < c_num := by omega
    have hid : 5 * (c_den + c_num) * (c_den + c_num) -
        (3 * c_den - 5 * c_num) * (3 * c_den - 5 * c_num) =
        4 * ((c_den - c_num) * (9 * c_num - c_den) + 4 * (c_num * c_num)) := by grind
    have h1 : 0 ≤ (c_den - c_num) * (9 * c_num - c_den) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 < c_num * c_num := Int.mul_pos hnum_pos hnum_pos
    omega
  · intro h1 h2 h3 h4 R a1 a2 a3 a4 hR h43 h32 h21 ha10 ha1R ha20 ha2R ha30 ha3R ha40 ha4R hsum
    have hid : (h1 + h2) * R - (h1 * a1 + h2 * a2 + h3 * a3 + h4 * a4) =
        (h1 - h2) * (R - a1) + (h2 - h3) * a3 + (h2 - h4) * a4 := by
      have : R - a2 = (a3 + a4) - (R - a1) := by omega
      grind
    have t1 : 0 ≤ (h1 - h2) * (R - a1) := (Int.mul_nonneg (by omega) (by omega))
    have t2 : 0 ≤ (h2 - h3) * a3 := Int.mul_nonneg (by omega) ha30
    have t3 : 0 ≤ (h2 - h4) * a4 := Int.mul_nonneg (by omega) ha40
    omega

#print axioms a2_hex7_voronoi_vertices_and_width
#print axioms octant8_brick_universal_kappa_lt_sqrt2
#print axioms octant8_brick_universal_swap
#print axioms pythagorean_20_21_29_kappa_ge_7_5_bounds
#print axioms asymmetric_220_subcase3_universal_polar_and_belt
#print axioms noncentral_k4_obstruction_and_yd1_c_3_4_part
#print axioms yd1_c_5_6_part_bounds_and_great_circle_norm
