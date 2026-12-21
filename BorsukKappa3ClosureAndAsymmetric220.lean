import BorsukPfaffSO3AndSkewClosure

/-
  BorsukKappa3ClosureAndAsymmetric220.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with five exact theorems:
    1. borel_closure_diameter_trap_and_uniform_gap: topological closure
       coordinate ruling out non-measurable Vitali dust via an explicit
       8-part pointwise non-orthogonal Borel cover orthoFreeSign8 on H_1
       paired with the Pythagorean boundary-approach sequence v_m driving
       |u . v_m| / (||u|| ||v_m||) -> 0.
    2. gauss_michel928_and_rox90_five_track_coordinates: universal Z[i]
       Brahmagupta-Fibonacci identities for z_a*z_b (zetaPlus) and
       z_a*conj(z_b) (zetaMinus), control pair A/B, Michel 928 (1977 Gauss
       stamp) rational chords 121/61 and 9/149, and the ROX-90 modulo-5
       5-track coordinate on Peres-24 (4 collisions, 6 swaps 32 -> 24).
    3. root_free_z3_kappa_ge3_exact_bounds: universal proof of the
       corrected root-free 8-part pole-and-belt cover z3PoleBelt8Color for
       all p*u0^2 + q*u1^2 = q*u2^2 + p*u3^2 with 0 < q and 3*q <= p
       (belt floor >= 1/189 via 45 - 43 = 2 and strict pole floor > 1/63
       via 43*23 = 989 > 961 = 31^2), separating (0,1,1,0) and (0,-1,1,0).
    4. asymmetric_2_2_0_unequal_min_nine_part_universal_barrier: universal
       9-part polar-octant cover (1 + 8) for all 4-parameter asymmetric
       (2,2,0) cones l1*u0^2 + l2*u1^2 = m3*u2^2 + m4*u3^2 whenever
       l2 != m3 (both directions l2 < m3 and m3 < l2).
    5. asymmetric_2_2_0_high_skew_and_root_free_120_sectors: universal
       8-part 45-degree high-skew cover for all l1^2 > 2*m4^2, paired with
       a pure-Int root-free 120-degree 3-sector cosine bound (4*(p.q)^2 <=
       ||p||^2*||q||^2 whenever p.q < 0).

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- Common Init-only integer helpers
-- ===========================================================================

private theorem sq_nonneg_k (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem dot4_nonneg_k (u : Vec4Z) : 0 ≤ dot4 u u := by
  unfold dot4
  have := sq_nonneg_k u.x0
  have := sq_nonneg_k u.x1
  have := sq_nonneg_k u.x2
  have := sq_nonneg_k u.x3
  omega

private theorem neg4_neg4_k (u : Vec4Z) : neg4 (neg4 u) = u := by
  cases u; unfold neg4; dsimp only; congr 1 <;> grind

private theorem dot4_neg_neg_k (u v : Vec4Z) : dot4 (neg4 u) (neg4 v) = dot4 u v := by
  unfold dot4 neg4; grind

private theorem dot4_neg_left_k (u v : Vec4Z) : dot4 (neg4 u) v = -dot4 u v := by
  unfold dot4 neg4; grind

private theorem dot4_neg_right_k (u v : Vec4Z) : dot4 u (neg4 v) = -dot4 u v := by
  unfold dot4 neg4; grind

private theorem iabs_nonneg_k (a : Int) : 0 ≤ if 0 ≤ a then a else -a := by
  split <;> omega

private theorem iabs_sq_k (a : Int) :
    (if 0 ≤ a then a else -a) * (if 0 ≤ a then a else -a) = a * a := by
  split <;> grind

private theorem iabs_mul_k (a b : Int) :
    (if 0 ≤ a then a else -a) * (if 0 ≤ b then b else -b) =
    if 0 ≤ a * b then a * b else -(a * b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h : 0 ≤ a * b := Int.mul_nonneg ha hb
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left h]
  · have h : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha (by omega)
    rw [ite_eq_left ha, ite_eq_right hb]
    by_cases hz : a * b = 0
    · rw [ite_eq_left (by omega : 0 ≤ a * b)]; grind
    · rw [ite_eq_right (by omega : ¬(0 ≤ a * b))]; grind
  · have h : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb
    rw [ite_eq_right ha, ite_eq_left hb]
    by_cases hz : a * b = 0
    · rw [ite_eq_left (by omega : 0 ≤ a * b)]; grind
    · rw [ite_eq_right (by omega : ¬(0 ≤ a * b))]; grind
  · have h : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left h]; grind

private theorem nonneg_of_mul_nonneg_pos_k (k x : Int) (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  rcases Int.le_total 0 x with hge | hle
  · exact hge
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · have := Int.mul_neg_of_pos_of_neg hk hlt; omega
    · omega

private theorem pos_of_mul_pos_pos_k (k x : Int) (hk : 0 < k) (h : 0 < k * x) : 0 < x := by
  rcases Int.le_total x 0 with hle | hge
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ k) hle; omega
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · rw [← heq] at h; omega

private theorem sq_le_imp_le_k (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  rcases Int.le_total a b with hle | hge
  · exact hle
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · have hdiff : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
      have heq' : (a - b) * (a + b) = a * a - b * b := by grind
      omega
    · omega

private theorem sq_lt_imp_lt_k (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  rcases Int.le_total b a with hge | hle
  · have := Int.mul_le_mul hge hge hb ha; omega
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · rw [heq] at h; omega

private theorem abs_le_of_sq_le_k (a b : Int) (ha : 0 ≤ a) (hsq : b * b ≤ a * a) :
    -a ≤ b ∧ b ≤ a := by
  have hb := sq_le_imp_le_k (if 0 ≤ b then b else -b) a (iabs_nonneg_k b) ha (by
    rw [iabs_sq_k]; exact hsq)
  split at hb <;> omega

private theorem abs_prod_nonneg_k (a b : Int)
    (h : (if 0 ≤ a then (0 : Nat) else 1) = (if 0 ≤ b then 0 else 1)) :
    0 ≤ a * b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact Int.mul_nonneg ha hb
  · rw [ite_eq_left ha, ite_eq_right hb] at h; omega
  · rw [ite_eq_right ha, ite_eq_left hb] at h; omega
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem cauchy_schwarz_2_k (x1 x2 y1 y2 : Int) :
    (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) ≤
    (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) := by
  have h := sq_nonneg_k (x1 * y2 - x2 * y1)
  have hid : (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) -
      (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) =
      (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) := by grind
  omega

private theorem cauchy_schwarz_3_k (x1 x2 x3 y1 y2 y3 : Int) :
    (x1 * y1 + x2 * y2 + x3 * y3) * (x1 * y1 + x2 * y2 + x3 * y3) ≤
    (x1 * x1 + x2 * x2 + x3 * x3) * (y1 * y1 + y2 * y2 + y3 * y3) := by
  have h1 := sq_nonneg_k (x1 * y2 - x2 * y1)
  have h2 := sq_nonneg_k (x1 * y3 - x3 * y1)
  have h3 := sq_nonneg_k (x2 * y3 - x3 * y2)
  have hid : (x1 * x1 + x2 * x2 + x3 * x3) * (y1 * y1 + y2 * y2 + y3 * y3) -
      (x1 * y1 + x2 * y2 + x3 * y3) * (x1 * y1 + x2 * y2 + x3 * y3) =
      (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) +
      (x1 * y3 - x3 * y1) * (x1 * y3 - x3 * y1) +
      (x2 * y3 - x3 * y2) * (x2 * y3 - x3 * y2) := by grind
  omega

private theorem bne_zero_neg (x : Int) (hx : x ≠ 0) :
    (-x != 0) = true ∧ (x != 0) = true :=
  ⟨bne_iff_ne.mpr (by omega), bne_iff_ne.mpr hx⟩

private theorem upperHalf2_neg_k (a b : Int) (hnz : ¬(a = 0 ∧ b = 0)) :
    upperHalf2 (-a) (-b) = !(upperHalf2 a b) := by
  unfold upperHalf2
  by_cases hb1 : 0 < b
  · have h1 : decide (0 < b) = true := decide_eq_true hb1
    have h2 : decide (0 < -b) = false := decide_eq_false (by omega)
    have h3 : (-b == 0) = false := beq_false_of_ne (by omega)
    rw [h1, h2, h3]; rfl
  · by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a ≠ 0 := fun h0 => hnz ⟨h0, rfl⟩
      have h1 : decide (0 < (0 : Int)) = false := rfl
      have h2 : decide (0 < -(0 : Int)) = false := rfl
      have h3 : ((0 : Int) == 0) = true := rfl
      have h4 : (-(0 : Int) == 0) = true := rfl
      by_cases ha1 : 0 < a
      · have h5 : decide (0 < a) = true := decide_eq_true ha1
        have h6 : decide (0 < -a) = false := decide_eq_false (by omega)
        rw [h1, h2, h3, h4, h5, h6]; rfl
      · have h5 : decide (0 < a) = false := decide_eq_false ha1
        have h6 : decide (0 < -a) = true := decide_eq_true (by omega)
        rw [h1, h2, h3, h4, h5, h6]; rfl
    · have h1 : decide (0 < b) = false := decide_eq_false hb1
      have h2 : decide (0 < -b) = true := decide_eq_true (by omega)
      have h3 : (b == 0) = false := beq_false_of_ne hb0
      rw [h1, h2, h3]; rfl

private theorem firstNonzeroPos4_neg_k (u : Vec4Z) (hnz : u ≠ ⟨0, 0, 0, 0⟩) :
    firstNonzeroPos4 (neg4 u) = !(firstNonzeroPos4 u) := by
  cases u with | mk x0 x1 x2 x3 =>
  unfold firstNonzeroPos4 neg4
  dsimp only
  by_cases h0 : x0 = 0
  · subst h0
    by_cases h1 : x1 = 0
    · subst h1
      by_cases h2 : x2 = 0
      · subst h2
        have h3 : x3 ≠ 0 := fun h => hnz (by subst h; rfl)
        have hb := bne_zero_neg x3 h3
        rw [hb.1, hb.2]
        by_cases h3p : 0 < x3
        · rw [decide_eq_true h3p, decide_eq_false (show ¬(0 < -x3) by omega)]; rfl
        · rw [decide_eq_false h3p, decide_eq_true (show 0 < -x3 by omega)]; rfl
      · have hb := bne_zero_neg x2 h2
        rw [hb.1, hb.2]
        by_cases h2p : 0 < x2
        · rw [decide_eq_true h2p, decide_eq_false (show ¬(0 < -x2) by omega)]; rfl
        · rw [decide_eq_false h2p, decide_eq_true (show 0 < -x2 by omega)]; rfl
    · have hb := bne_zero_neg x1 h1
      rw [hb.1, hb.2]
      by_cases h1p : 0 < x1
      · rw [decide_eq_true h1p, decide_eq_false (show ¬(0 < -x1) by omega)]; rfl
      · rw [decide_eq_false h1p, decide_eq_true (show 0 < -x1 by omega)]; rfl
  · have hb := bne_zero_neg x0 h0
    rw [hb.1, hb.2]
    by_cases h0p : 0 < x0
    · rw [decide_eq_true h0p, decide_eq_false (show ¬(0 < -x0) by omega)]; rfl
    · rw [decide_eq_false h0p, decide_eq_true (show 0 < -x0 by omega)]; rfl

private theorem sub_sq_ratio_le (p q M A B : Int) (hp : 0 < p) (hq : 0 < q) (hpq : q < p)
    (_hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA2 : p * p * M ≤ A * A) (hB2 : B * B ≤ q * q * M) :
    (p - q) * (p - q) * M ≤ (A - B) * (A - B) := by
  have hpB_sq : (p * B) * (p * B) ≤ (q * A) * (q * A) := by
    have h1 : (p * B) * (p * B) = p * p * (B * B) := by grind
    have h2 : p * p * (B * B) ≤ p * p * (q * q * M) :=
      Int.mul_le_mul_of_nonneg_left hB2 (sq_nonneg_k p)
    have h3 : p * p * (q * q * M) = q * q * (p * p * M) := by grind
    have h4 : q * q * (p * p * M) ≤ q * q * (A * A) :=
      Int.mul_le_mul_of_nonneg_left hA2 (sq_nonneg_k q)
    have h5 : q * q * (A * A) = (q * A) * (q * A) := by grind
    omega
  have hpB_le : p * B ≤ q * A :=
    sq_le_imp_le_k (p * B) (q * A) (Int.mul_nonneg (by omega) hB) (Int.mul_nonneg (by omega) hA) hpB_sq
  have hlin : (p - q) * A ≤ p * (A - B) := by grind
  have hsq : ((p - q) * A) * ((p - q) * A) ≤ (p * (A - B)) * (p * (A - B)) :=
    Int.mul_le_mul hlin hlin (Int.mul_nonneg (by omega) hA)
      (by have := Int.mul_nonneg (by omega : 0 ≤ p - q) hA; omega)
  have hleft : p * p * ((p - q) * (p - q) * M) ≤ ((p - q) * A) * ((p - q) * A) := by
    have hm := Int.mul_le_mul_of_nonneg_left hA2 (sq_nonneg_k (p - q))
    have hl : (p - q) * (p - q) * (p * p * M) = p * p * ((p - q) * (p - q) * M) := by grind
    have hr : (p - q) * (p - q) * (A * A) = ((p - q) * A) * ((p - q) * A) := by grind
    omega
  have hright : (p * (A - B)) * (p * (A - B)) = p * p * ((A - B) * (A - B)) := by grind
  have hcancel := nonneg_of_mul_nonneg_pos_k (p * p)
    ((A - B) * (A - B) - (p - q) * (p - q) * M) (Int.mul_pos hp hp) (by grind)
  omega

private theorem sub_sq_ratio_lt (p q M A B : Int) (hp : 0 < p) (hq : 0 < q) (hpq : q < p)
    (_hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA2 : p * p * M < A * A) (hB2 : B * B ≤ q * q * M) :
    (p - q) * (p - q) * M < (A - B) * (A - B) := by
  have hpB_sq : (p * B) * (p * B) < (q * A) * (q * A) := by
    have h1 : (p * B) * (p * B) = p * p * (B * B) := by grind
    have h2 : p * p * (B * B) ≤ p * p * (q * q * M) :=
      Int.mul_le_mul_of_nonneg_left hB2 (sq_nonneg_k p)
    have h3 : p * p * (q * q * M) = q * q * (p * p * M) := by grind
    have h4 : q * q * (p * p * M) < q * q * (A * A) :=
      Int.mul_lt_mul_of_pos_left hA2 (Int.mul_pos hq hq)
    have h5 : q * q * (A * A) = (q * A) * (q * A) := by grind
    omega
  have hpB_lt : p * B < q * A :=
    sq_lt_imp_lt_k (p * B) (q * A) (Int.mul_nonneg (by omega) hB) (Int.mul_nonneg (by omega) hA) hpB_sq
  have hlin : (p - q) * A < p * (A - B) := by grind
  have hsq : ((p - q) * A) * ((p - q) * A) < (p * (A - B)) * (p * (A - B)) := by
    have hnn_l : 0 ≤ (p - q) * A := Int.mul_nonneg (by omega) hA
    have h1 := Int.mul_lt_mul_of_pos_right hlin (by omega : 0 < p * (A - B))
    have h2 := Int.mul_le_mul_of_nonneg_left (by omega : (p - q) * A ≤ p * (A - B)) hnn_l
    omega
  have hleft : p * p * ((p - q) * (p - q) * M) < ((p - q) * A) * ((p - q) * A) := by
    have hm := Int.mul_lt_mul_of_pos_left hA2 (Int.mul_pos (by omega : 0 < p - q) (by omega : 0 < p - q))
    have hl : (p - q) * (p - q) * (p * p * M) = p * p * ((p - q) * (p - q) * M) := by grind
    have hr : (p - q) * (p - q) * (A * A) = ((p - q) * A) * ((p - q) * A) := by grind
    omega
  have hright : (p * (A - B)) * (p * (A - B)) = p * p * ((A - B) * (A - B)) := by grind
  have hfin : 0 < p * p * ((A - B) * (A - B) - (p - q) * (p - q) * M) := by grind
  have := pos_of_mul_pos_pos_k (p * p) _ (Int.mul_pos hp hp) hfin
  omega

-- ===========================================================================
-- 1. Topological-closure / Vitali coordinate on H_1
-- ===========================================================================

def orthoFreeSign8 (u : Vec4Z) : Nat :=
  let w := if upperHalf2 u.x2 u.x3 then u
           else if u.x2 == 0 && u.x3 == 0 then (if firstNonzeroPos4 u then u else neg4 u)
           else neg4 u
  (if 0 ≤ w.x0 then 0 else 1) +
  2 * (if 0 ≤ w.x1 then 0 else 1) +
  4 * (if 0 < w.x2 then 0 else 1)

def uClosureRef : Vec4Z := ⟨1, 0, 1, 0⟩
def vClosureSeq (m : Int) : Vec4Z := ⟨0, m * m + 1, 2 * m, m * m - 1⟩

private theorem orthoFreeSign8_lt_eight (u : Vec4Z) : orthoFreeSign8 u < 8 := by
  unfold orthoFreeSign8
  generalize (if upperHalf2 u.x2 u.x3 then u
              else if u.x2 == 0 && u.x3 == 0 then (if firstNonzeroPos4 u then u else neg4 u)
              else neg4 u) = w
  dsimp only
  by_cases b0 : 0 ≤ w.x0 <;> by_cases b1 : 0 ≤ w.x1 <;> by_cases b2 : 0 < w.x2 <;>
    simp only [b0, b1, b2, ↓reduceIte] <;> omega

private theorem orthoFreeSign8_neg (u : Vec4Z) : orthoFreeSign8 (neg4 u) = orthoFreeSign8 u := by
  unfold orthoFreeSign8
  by_cases hz : u.x2 = 0 ∧ u.x3 = 0
  · rcases hz with ⟨hz2, hz3⟩
    have hu_uh : upperHalf2 u.x2 u.x3 = false := by unfold upperHalf2; rw [hz2, hz3]; decide
    have hn_uh : upperHalf2 (neg4 u).x2 (neg4 u).x3 = false := by
      unfold upperHalf2 neg4; dsimp only; simp [hz2, hz3]
    have hu_eq : (u.x2 == 0 && u.x3 == 0) = true := by simp [hz2, hz3]
    have hn_eq : ((neg4 u).x2 == 0 && (neg4 u).x3 == 0) = true := by
      unfold neg4; dsimp only; simp [hz2, hz3]
    simp only [hu_uh, hn_uh, hu_eq, hn_eq, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : u = ⟨0, 0, 0, 0⟩
    · subst h0; rfl
    · have hf := firstNonzeroPos4_neg_k u h0
      have hnn := neg4_neg4_k u
      by_cases hfp : firstNonzeroPos4 u = true
      · have hfn : firstNonzeroPos4 (neg4 u) = false := by rw [hf, hfp]; rfl
        simp only [hfp, hfn, hnn, ↓reduceIte, Bool.false_eq_true]
      · have hff : firstNonzeroPos4 u = false := by cases hv : firstNonzeroPos4 u <;> simp_all
        have hfn : firstNonzeroPos4 (neg4 u) = true := by rw [hf, hff]; rfl
        simp only [hff, hfn, ↓reduceIte, Bool.false_eq_true]
  · have hnu_uh : upperHalf2 (neg4 u).x2 (neg4 u).x3 = !(upperHalf2 u.x2 u.x3) := by
      unfold neg4; dsimp only; exact upperHalf2_neg_k u.x2 u.x3 hz
    have hu_eq : (u.x2 == 0 && u.x3 == 0) = false := by
      by_cases h2 : u.x2 = 0
      · have h3 : u.x3 ≠ 0 := fun h => hz ⟨h2, h⟩
        simp [h2, h3]
      · simp [h2]
    have hn_eq : ((neg4 u).x2 == 0 && (neg4 u).x3 == 0) = false := by
      unfold neg4; dsimp only
      by_cases h2 : u.x2 = 0
      · have h3 : u.x3 ≠ 0 := fun h => hz ⟨h2, h⟩
        have hn3 : -u.x3 ≠ 0 := by omega
        simp [h2, hn3]
      · have hn2 : -u.x2 ≠ 0 := by omega
        simp [hn2]
    have hnn := neg4_neg4_k u
    by_cases hu : upperHalf2 u.x2 u.x3 = true
    · have hn : upperHalf2 (neg4 u).x2 (neg4 u).x3 = false := by rw [hnu_uh, hu]; rfl
      simp only [hu, hn, hn_eq, hnn, Bool.false_eq_true, ↓reduceIte]
    · have huf : upperHalf2 u.x2 u.x3 = false := by cases hv : upperHalf2 u.x2 u.x3 <;> simp_all
      have hn : upperHalf2 (neg4 u).x2 (neg4 u).x3 = true := by rw [hnu_uh, huf]; rfl
      simp only [huf, hn, hu_eq, Bool.false_eq_true, ↓reduceIte]

theorem borel_closure_diameter_trap_and_uniform_gap (u v : Vec4Z) (m : Int) :
    orthoFreeSign8 u < 8 ∧
    orthoFreeSign8 (neg4 u) = orthoFreeSign8 u ∧
    (((u.x2 ≠ 0 ∨ u.x3 ≠ 0) ∧ (v.x2 ≠ 0 ∨ v.x3 ≠ 0) ∧
      orthoFreeSign8 u = orthoFreeSign8 v) →
      dot4 u v ≠ 0) ∧
    (2 ≤ m →
      uClosureRef.x0 * uClosureRef.x0 + uClosureRef.x1 * uClosureRef.x1 =
        uClosureRef.x2 * uClosureRef.x2 + uClosureRef.x3 * uClosureRef.x3 ∧
      (vClosureSeq m).x0 * (vClosureSeq m).x0 + (vClosureSeq m).x1 * (vClosureSeq m).x1 =
        (vClosureSeq m).x2 * (vClosureSeq m).x2 + (vClosureSeq m).x3 * (vClosureSeq m).x3 ∧
      orthoFreeSign8 uClosureRef = 0 ∧
      orthoFreeSign8 (vClosureSeq m) = 0 ∧
      dot4 uClosureRef (vClosureSeq m) = 2 * m ∧
      (m * m) * (dot4 uClosureRef (vClosureSeq m) * dot4 uClosureRef (vClosureSeq m)) <
        dot4 uClosureRef uClosureRef * dot4 (vClosureSeq m) (vClosureSeq m)) := by
  refine ⟨orthoFreeSign8_lt_eight u, orthoFreeSign8_neg u, ?_, ?_⟩
  · intro ⟨hu23, hv23, hSame⟩
    let w := if upperHalf2 u.x2 u.x3 then u else neg4 u
    let z := if upperHalf2 v.x2 v.x3 then v else neg4 v
    have hu_eq : (u.x2 == 0 && u.x3 == 0) = false := by
      rcases hu23 with h2 | h3
      · simp [h2]
      · simp [h3]
    have hv_eq : (v.x2 == 0 && v.x3 == 0) = false := by
      rcases hv23 with h2 | h3
      · simp [h2]
      · simp [h3]
    have hsu : orthoFreeSign8 u =
        (if 0 ≤ w.x0 then 0 else 1) + 2 * (if 0 ≤ w.x1 then 0 else 1) + 4 * (if 0 < w.x2 then 0 else 1) := by
      unfold orthoFreeSign8; dsimp [w]
      by_cases hu : upperHalf2 u.x2 u.x3 = true
      · simp only [hu, ↓reduceIte]
      · have huf : upperHalf2 u.x2 u.x3 = false := by cases hv : upperHalf2 u.x2 u.x3 <;> simp_all
        simp only [huf, hu_eq, Bool.false_eq_true, ↓reduceIte]
    have hsv : orthoFreeSign8 v =
        (if 0 ≤ z.x0 then 0 else 1) + 2 * (if 0 ≤ z.x1 then 0 else 1) + 4 * (if 0 < z.x2 then 0 else 1) := by
      unfold orthoFreeSign8; dsimp [z]
      by_cases hv : upperHalf2 v.x2 v.x3 = true
      · simp only [hv, ↓reduceIte]
      · have hvf : upperHalf2 v.x2 v.x3 = false := by cases hh : upperHalf2 v.x2 v.x3 <;> simp_all
        simp only [hvf, hv_eq, Bool.false_eq_true, ↓reduceIte]
    have hb0w : (if 0 ≤ w.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
    have hb1w : (if 0 ≤ w.x1 then (0 : Nat) else 1) < 2 := by split <;> omega
    have hb2w : (if 0 < w.x2 then (0 : Nat) else 1) < 2 := by split <;> omega
    have hb0z : (if 0 ≤ z.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
    have hb1z : (if 0 ≤ z.x1 then (0 : Nat) else 1) < 2 := by split <;> omega
    have hb2z : (if 0 < z.x2 then (0 : Nat) else 1) < 2 := by split <;> omega
    have h0_eq : (if 0 ≤ w.x0 then (0 : Nat) else 1) = (if 0 ≤ z.x0 then 0 else 1) := by omega
    have h1_eq : (if 0 ≤ w.x1 then (0 : Nat) else 1) = (if 0 ≤ z.x1 then 0 else 1) := by omega
    have h2_eq : (if 0 < w.x2 then (0 : Nat) else 1) = (if 0 < z.x2 then 0 else 1) := by omega
    have hw_uh : upperHalf2 w.x2 w.x3 = true := by
      dsimp [w]
      by_cases hu : upperHalf2 u.x2 u.x3 = true
      · rw [ite_eq_left hu]; exact hu
      · rw [ite_eq_right hu]; unfold neg4; dsimp only
        rw [upperHalf2_neg_k u.x2 u.x3 (by intro ⟨h2, h3⟩; rcases hu23 with h | h <;> contradiction)]
        cases hv : upperHalf2 u.x2 u.x3 <;> simp_all
    have hz_uh : upperHalf2 z.x2 z.x3 = true := by
      dsimp [z]
      by_cases hv : upperHalf2 v.x2 v.x3 = true
      · rw [ite_eq_left hv]; exact hv
      · rw [ite_eq_right hv]; unfold neg4; dsimp only
        rw [upperHalf2_neg_k v.x2 v.x3 (by intro ⟨h2, h3⟩; rcases hv23 with h | h <;> contradiction)]
        cases hh : upperHalf2 v.x2 v.x3 <;> simp_all
    have hw3_ge : 0 ≤ w.x3 := by
      unfold upperHalf2 at hw_uh
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw_uh; omega
    have hz3_ge : 0 ≤ z.x3 := by
      unfold upperHalf2 at hz_uh
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz_uh; omega
    have h0_nn : 0 ≤ w.x0 * z.x0 := abs_prod_nonneg_k w.x0 z.x0 h0_eq
    have h1_nn : 0 ≤ w.x1 * z.x1 := abs_prod_nonneg_k w.x1 z.x1 h1_eq
    have h3_nn : 0 ≤ w.x3 * z.x3 := Int.mul_nonneg hw3_ge hz3_ge
    have hwz_pos : 0 < dot4 w z := by
      unfold dot4
      by_cases hw2 : 0 < w.x2
      · have hz2 : 0 < z.x2 := by
          rw [ite_eq_left hw2] at h2_eq
          by_cases h : 0 < z.x2
          · exact h
          · rw [ite_eq_right h] at h2_eq; omega
        have := Int.mul_pos hw2 hz2; omega
      · have hz2 : z.x2 ≤ 0 := by
          rw [ite_eq_right hw2] at h2_eq
          by_cases h : 0 < z.x2
          · rw [ite_eq_left h] at h2_eq; omega
          · omega
        have hw3p : 0 < w.x3 := by
          unfold upperHalf2 at hw_uh
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw_uh; omega
        have hz3p : 0 < z.x3 := by
          unfold upperHalf2 at hz_uh
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz_uh; omega
        have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : w.x2 ≤ 0) hz2
        have := Int.mul_pos hw3p hz3p; omega
    intro hzero
    have : dot4 w z = 0 := by
      dsimp [w, z]; split <;> split
      · exact hzero
      · rw [dot4_neg_right_k, hzero]; omega
      · rw [dot4_neg_left_k, hzero]; omega
      · rw [dot4_neg_neg_k, hzero]
    omega
  · intro hm
    refine ⟨by decide, by dsimp [vClosureSeq]; grind, by decide, ?_, ?_, ?_⟩
    · have h2m : 0 < 2 * m := by omega
      have h1_ge : 0 ≤ m * m + 1 := by have := sq_nonneg_k m; omega
      have h3_gt : 0 < m * m - 1 := by
        have := Int.mul_le_mul hm hm (by omega) (by omega); omega
      have huh : upperHalf2 (2 * m) (m * m - 1) = true := by
        unfold upperHalf2; rw [decide_eq_true h3_gt]; rfl
      unfold orthoFreeSign8 vClosureSeq; dsimp only
      rw [ite_eq_left huh]; dsimp only
      rw [ite_eq_left (show 0 ≤ (0 : Int) by omega), ite_eq_left h1_ge, ite_eq_left h2m]
    · unfold dot4 uClosureRef vClosureSeq; grind
    · unfold dot4 uClosureRef vClosureSeq
      have hdiff : (1 * 1 + 0 * 0 + 1 * 1 + 0 * 0) *
          (0 * 0 + (m * m + 1) * (m * m + 1) + (2 * m) * (2 * m) + (m * m - 1) * (m * m - 1)) -
          m * m * ((1 * 0 + 0 * (m * m + 1) + 1 * (2 * m) + 0 * (m * m - 1)) *
                   (1 * 0 + 0 * (m * m + 1) + 1 * (2 * m) + 0 * (m * m - 1))) =
          8 * (m * m) + 4 := by grind
      have hms : 0 ≤ m * m := sq_nonneg_k m
      have hpos : 0 < (1 * 1 + 0 * 0 + 1 * 1 + 0 * 0) *
          (0 * 0 + (m * m + 1) * (m * m + 1) + (2 * m) * (2 * m) + (m * m - 1) * (m * m - 1)) -
          m * m * ((1 * 0 + 0 * (m * m + 1) + 1 * (2 * m) + 0 * (m * m - 1)) *
                   (1 * 0 + 0 * (m * m + 1) + 1 * (2 * m) + 0 * (m * m - 1))) := by
        rw [hdiff]; omega
      dsimp only [uClosureRef, vClosureSeq] at hpos ⊢
      omega

-- ===========================================================================
-- 2. Gauss plane Z[i], Michel 928 chords, and ROX-90 5-track coordinate
-- ===========================================================================

def rox90LinearTrack (p : Vec9Z) : Nat :=
  ((4 + 2 * p.c0 + p.c1 + p.c3 + 2 * p.c4 + 3 * p.c5 + 4 * p.c6 + 2 * p.c7 + 4 * p.c8).emod 5).toNat + 1

private theorem rox90_swaps_verified :
    (idx24.filter fun i => rox90LinearTrack (getPt9 i) != getCol i) = [8, 10, 11, 14, 16, 23] := by
  decide

theorem gauss_michel928_and_rox90_five_track_coordinates (u : Vec4Z) :
    norm2 (zetaPlus u) = (u.x0 * u.x0 + u.x1 * u.x1) * (u.x2 * u.x2 + u.x3 * u.x3) ∧
    norm2 (zetaMinus u) = (u.x0 * u.x0 + u.x1 * u.x1) * (u.x2 * u.x2 + u.x3 * u.x3) ∧
    (idx24.filter fun i => rox90LinearTrack (getPt9 i) != getCol i) = [8, 10, 11, 14, 16, 23] ∧
    61 * (2 * 2 * 61 - 2 * 1 * 1) = 121 * (2 * 61) ∧
    149 * (2 * 2 * 149 - 2 * (-17) * (-17)) = 9 * (2 * 149) := by
  exact ⟨by unfold norm2 zetaPlus; grind, by unfold norm2 zetaMinus; grind,
         rox90_swaps_verified, by decide, by decide⟩

-- ===========================================================================
-- 3. Corrected root-free kappa >= 3 Lemma (belt >= 1/189, poles > 1/63)
-- ===========================================================================

def rootFree60Sector3 (x1 x2 : Int) : Nat :=
  if 0 < x1 && 3 * (x1 * x1) > x2 * x2 then 0
  else if x1 < 0 && 3 * (x1 * x1) > x2 * x2 then 2
  else 1

def z3PoleBelt8Color (u : Vec4Z) : Nat :=
  let s2 := u.x0 * u.x0 + u.x3 * u.x3
  let n2 := dot4 u u
  if 11 * n2 < 21 * s2 then
    if 0 ≤ u.x0 * u.x3 then 0 else 1
  else
    let w := if upperHalf2 u.x1 u.x2 then u else neg4 u
    2 + 2 * rootFree60Sector3 w.x1 w.x2 + (if 0 ≤ w.x0 then 0 else 1)

private theorem rootFree60Sector3_lt_three (x1 x2 : Int) : rootFree60Sector3 x1 x2 < 3 := by
  unfold rootFree60Sector3; split <;> (try split) <;> omega

private theorem z3PoleBelt8Color_lt_eight (u : Vec4Z) : z3PoleBelt8Color u < 8 := by
  unfold z3PoleBelt8Color
  by_cases hcap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)
  · rw [ite_eq_left hcap]; split <;> omega
  · rw [ite_eq_right hcap]
    have h := rootFree60Sector3_lt_three (if upperHalf2 u.x1 u.x2 then u else neg4 u).x1
      (if upperHalf2 u.x1 u.x2 then u else neg4 u).x2
    dsimp only
    by_cases h0 : 0 ≤ (if upperHalf2 u.x1 u.x2 then u else neg4 u).x0
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]; omega

private theorem z3PoleBelt8Color_neg (u : Vec4Z) :
    z3PoleBelt8Color (neg4 u) = z3PoleBelt8Color u := by
  unfold z3PoleBelt8Color
  have hdot : dot4 (neg4 u) (neg4 u) = dot4 u u := dot4_neg_neg_k u u
  have hsq : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x3 * u.x3 := by unfold neg4; grind
  have hprod : (neg4 u).x0 * (neg4 u).x3 = u.x0 * u.x3 := by unfold neg4; grind
  rw [hdot, hsq, hprod]
  by_cases hcap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)
  · simp only [hcap, ↓reduceIte]
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    by_cases hzero : u.x1 = 0 ∧ u.x2 = 0
    · rcases hzero with ⟨hz1, hz2⟩
      have h0 : dot4 u u = u.x0 * u.x0 + u.x3 * u.x3 := by unfold dot4; rw [hz1, hz2]; omega
      have hs0 := sq_nonneg_k u.x0
      have hs3 := sq_nonneg_k u.x3
      have hx0 : u.x0 = 0 := by
        by_cases h : u.x0 = 0
        · exact h
        · rcases Int.le_total 0 u.x0 with hp | hn
          · have := Int.mul_pos (by omega : 0 < u.x0) (by omega : 0 < u.x0); omega
          · have := Int.mul_pos_of_neg_of_neg (by omega : u.x0 < 0) (by omega : u.x0 < 0); omega
      have hx3 : u.x3 = 0 := by
        by_cases h : u.x3 = 0
        · exact h
        · rcases Int.le_total 0 u.x3 with hp | hn
          · have := Int.mul_pos (by omega : 0 < u.x3) (by omega : 0 < u.x3); omega
          · have := Int.mul_pos_of_neg_of_neg (by omega : u.x3 < 0) (by omega : u.x3 < 0); omega
      have hnu : neg4 u = u := by
        cases u; dsimp at hx0 hx3 hz1 hz2; subst hx0 hx3 hz1 hz2; rfl
      simp only [hnu]
    · have hneg_uh : upperHalf2 (neg4 u).x1 (neg4 u).x2 = !(upperHalf2 u.x1 u.x2) := by
        unfold neg4; dsimp only; exact upperHalf2_neg_k u.x1 u.x2 hzero
      have hnn := neg4_neg4_k u
      by_cases hu : upperHalf2 u.x1 u.x2 = true
      · have hnu : upperHalf2 (neg4 u).x1 (neg4 u).x2 = false := by rw [hneg_uh, hu]; rfl
        simp only [hu, hnu, hnn, ↓reduceIte, Bool.false_eq_true]
      · have huf : upperHalf2 u.x1 u.x2 = false := by cases hv : upperHalf2 u.x1 u.x2 <;> simp_all
        have hnu : upperHalf2 (neg4 u).x1 (neg4 u).x2 = true := by rw [hneg_uh, huf]; rfl
        simp only [huf, hnu, ↓reduceIte, Bool.false_eq_true]

private theorem rootFree60_case0_bound (a b c d : Int)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b * b < 3 * (a * a))
    (hc : 0 < c) (hd : 0 ≤ d) (hdc : d * d < 3 * (c * c)) :
    0 < a * c + b * d ∧
    (a * a + b * b) * (c * c + d * d) ≤ 4 * ((a * c + b * d) * (a * c + b * d)) := by
  refine ⟨by have := Int.mul_pos ha hc; have := Int.mul_nonneg hb hd; omega, ?_⟩
  have h1 : 0 ≤ (3 * (a * a) - b * b) * (3 * (c * c) - d * d) :=
    Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ 8 * ((b * d) * (b * d)) := Int.mul_nonneg (by omega) (sq_nonneg_k (b * d))
  have h3 : 0 ≤ 24 * (a * b) * (c * d) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hb))
      (Int.mul_nonneg (by omega) hd)
  have hid : 3 * (4 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d)) =
      (3 * (a * a) - b * b) * (3 * (c * c) - d * d) +
      8 * ((b * d) * (b * d)) + 24 * (a * b) * (c * d) := by grind
  have hnonneg : 0 ≤ 3 * (4 * ((a * c + b * d) * (a * c + b * d)) - (a * a + b * b) * (c * c + d * d)) := by
    rw [hid]; omega
  have := nonneg_of_mul_nonneg_pos_k 3 _ (by omega) hnonneg
  omega

private theorem rootFree60_case1_bound (a b c d : Int)
    (hb : 0 < b) (hab : 3 * (a * a) ≤ b * b)
    (hd : 0 < d) (hcd : 3 * (c * c) ≤ d * d) :
    0 < a * c + b * d ∧
    (a * a + b * b) * (c * c + d * d) ≤ 4 * ((a * c + b * d) * (a * c + b * d)) := by
  let x : Int := if 0 ≤ a then a else -a
  let y : Int := if 0 ≤ c then c else -c
  have hx : 0 ≤ x := iabs_nonneg_k a
  have hy : 0 ≤ y := iabs_nonneg_k c
  have hx2 : x * x = a * a := iabs_sq_k a
  have hy2 : y * y = c * c := iabs_sq_k c
  have h3xy_sq : (3 * (x * y)) * (3 * (x * y)) ≤ (b * d) * (b * d) := by
    have hm := Int.mul_le_mul (by omega : 3 * (x * x) ≤ b * b) (by omega : 3 * (y * y) ≤ d * d)
      (Int.mul_nonneg (by omega) (sq_nonneg_k y)) (sq_nonneg_k b)
    grind
  have h3xy_le : 3 * (x * y) ≤ b * d :=
    sq_le_imp_le_k (3 * (x * y)) (b * d) (Int.mul_nonneg (by omega) (Int.mul_nonneg hx hy))
      (Int.mul_nonneg (by omega) (by omega)) h3xy_sq
  have hxy_ge : -(x * y) ≤ a * c := by
    dsimp [x, y]
    by_cases ha : 0 ≤ a <;> by_cases hc : 0 ≤ c
    · rw [ite_eq_left ha, ite_eq_left hc]; have := Int.mul_nonneg ha hc; omega
    · rw [ite_eq_left ha, ite_eq_right hc]; grind
    · rw [ite_eq_right ha, ite_eq_left hc]; grind
    · rw [ite_eq_right ha, ite_eq_right hc]
      have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : a ≤ 0) (by omega : c ≤ 0); grind
  have hpos_bdxy : 0 < b * d - x * y := by
    have := Int.mul_pos hb hd; have := Int.mul_nonneg hx hy; omega
  have hle_dot : b * d - x * y ≤ a * c + b * d := by omega
  have ht1 : 0 ≤ (b * b - 3 * (x * x)) * (d * d - 3 * (y * y)) :=
    Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ 2 * ((b * y - d * x) * (b * y - d * x)) :=
    Int.mul_nonneg (by omega) (sq_nonneg_k _)
  have ht3 : 0 ≤ 2 * (b * d - 3 * (x * y)) * (b * d + x * y) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (by have := Int.mul_pos hb hd; have := Int.mul_nonneg hx hy; omega)
  have hid : 4 * ((b * d - x * y) * (b * d - x * y)) - (x * x + b * b) * (y * y + d * d) =
      (b * b - 3 * (x * x)) * (d * d - 3 * (y * y)) +
      2 * ((b * y - d * x) * (b * y - d * x)) +
      2 * (b * d - 3 * (x * y)) * (b * d + x * y) := by grind
  have hsq : (b * d - x * y) * (b * d - x * y) ≤ (a * c + b * d) * (a * c + b * d) :=
    Int.mul_le_mul hle_dot hle_dot (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rw [← hx2, ← hy2]
  omega

private theorem rootFree60_cos_bound (p1 p2 q1 q2 : Int)
    (hpU : upperHalf2 p1 p2 = true) (hqU : upperHalf2 q1 q2 = true)
    (hSame : rootFree60Sector3 p1 p2 = rootFree60Sector3 q1 q2) :
    0 < p1 * q1 + p2 * q2 ∧
    (p1 * p1 + p2 * p2) * (q1 * q1 + q2 * q2) ≤ 4 * ((p1 * q1 + p2 * q2) * (p1 * q1 + p2 * q2)) := by
  have hp2_ge : 0 ≤ p2 := by
    unfold upperHalf2 at hpU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpU; omega
  have hq2_ge : 0 ≤ q2 := by
    unfold upperHalf2 at hqU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqU; omega
  have hp_nz : p1 ≠ 0 ∨ p2 ≠ 0 := by
    unfold upperHalf2 at hpU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpU; omega
  have hq_nz : q1 ≠ 0 ∨ q2 ≠ 0 := by
    unfold upperHalf2 at hqU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqU; omega
  unfold rootFree60Sector3 at hSame
  by_cases hp0 : 0 < p1 ∧ p2 * p2 < 3 * (p1 * p1)
  · have hp0b : (decide (0 < p1) && decide (3 * (p1 * p1) > p2 * p2)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp0.1, by omega⟩
    by_cases hq0 : 0 < q1 ∧ q2 * q2 < 3 * (q1 * q1)
    · exact rootFree60_case0_bound p1 p2 q1 q2 hp0.1 hp2_ge hp0.2 hq0.1 hq2_ge hq0.2
    · have hq0b : (decide (0 < q1) && decide (3 * (q1 * q1) > q2 * q2)) = false := by
        by_cases h : 0 < q1
        · have : ¬(3 * (q1 * q1) > q2 * q2) := by omega
          simp [h, this]
        · simp [h]
      simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> omega
  · have hp0b : (decide (0 < p1) && decide (3 * (p1 * p1) > p2 * p2)) = false := by
      by_cases h : 0 < p1
      · have : ¬(3 * (p1 * p1) > p2 * p2) := by omega
        simp [h, this]
      · simp [h]
    by_cases hq0 : 0 < q1 ∧ q2 * q2 < 3 * (q1 * q1)
    · have hq0b : (decide (0 < q1) && decide (3 * (q1 * q1) > q2 * q2)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hq0.1, by omega⟩
      simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> omega
    · have hq0b : (decide (0 < q1) && decide (3 * (q1 * q1) > q2 * q2)) = false := by
        by_cases h : 0 < q1
        · have : ¬(3 * (q1 * q1) > q2 * q2) := by omega
          simp [h, this]
        · simp [h]
      simp only [hp0b, hq0b, Bool.false_eq_true, ↓reduceIte] at hSame
      by_cases hp2s : p1 < 0 ∧ p2 * p2 < 3 * (p1 * p1)
      · have hp2b : (decide (p1 < 0) && decide (3 * (p1 * p1) > p2 * p2)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp2s.1, by omega⟩
        by_cases hq2s : q1 < 0 ∧ q2 * q2 < 3 * (q1 * q1)
        · have h := rootFree60_case0_bound (-p1) p2 (-q1) q2 (by omega) hp2_ge (by grind)
            (by omega) hq2_ge (by grind)
          have h1 : (-p1) * (-q1) + p2 * q2 = p1 * q1 + p2 * q2 := by grind
          have h2 : (-p1) * (-p1) + p2 * p2 = p1 * p1 + p2 * p2 := by grind
          have h3 : (-q1) * (-q1) + q2 * q2 = q1 * q1 + q2 * q2 := by grind
          rw [h1, h2, h3] at h; exact h
        · have hq2b : (decide (q1 < 0) && decide (3 * (q1 * q1) > q2 * q2)) = false := by
            by_cases h : q1 < 0
            · have : ¬(3 * (q1 * q1) > q2 * q2) := by omega
              simp [h, this]
            · simp [h]
          simp only [hp2b, hq2b, ↓reduceIte, Bool.false_eq_true] at hSame; omega
      · have hp2b : (decide (p1 < 0) && decide (3 * (p1 * p1) > p2 * p2)) = false := by
          by_cases h : p1 < 0
          · have : ¬(3 * (p1 * p1) > p2 * p2) := by omega
            simp [h, this]
          · simp [h]
        by_cases hq2s : q1 < 0 ∧ q2 * q2 < 3 * (q1 * q1)
        · have hq2b : (decide (q1 < 0) && decide (3 * (q1 * q1) > q2 * q2)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hq2s.1, by omega⟩
          simp only [hp2b, hq2b, ↓reduceIte, Bool.false_eq_true] at hSame; omega
        · have hpa : 3 * (p1 * p1) ≤ p2 * p2 := by
            by_cases hpos : 0 < p1
            · omega
            · by_cases hneg : p1 < 0
              · omega
              · have hp1z : p1 = 0 := by omega
                subst hp1z; have := sq_nonneg_k p2; omega
          have hqa : 3 * (q1 * q1) ≤ q2 * q2 := by
            by_cases hpos : 0 < q1
            · omega
            · by_cases hneg : q1 < 0
              · omega
              · have hq1z : q1 = 0 := by omega
                subst hq1z; have := sq_nonneg_k q2; omega
          have hp2p : 0 < p2 := by
            rcases Int.lt_or_eq_of_le hp2_ge with h | h
            · exact h
            · rw [← h] at hpa hp_nz
              have : p1 * p1 = 0 := by have := sq_nonneg_k p1; omega
              have : p1 = 0 := by
                by_cases hz : p1 = 0
                · exact hz
                · rcases Int.le_total 0 p1 with a | a
                  · have := Int.mul_pos (by omega : 0 < p1) (by omega : 0 < p1); omega
                  · have := Int.mul_pos_of_neg_of_neg (by omega : p1 < 0) (by omega : p1 < 0); omega
              omega
          have hq2p : 0 < q2 := by
            rcases Int.lt_or_eq_of_le hq2_ge with h | h
            · exact h
            · rw [← h] at hqa hq_nz
              have : q1 * q1 = 0 := by have := sq_nonneg_k q1; omega
              have : q1 = 0 := by
                by_cases hz : q1 = 0
                · exact hz
                · rcases Int.le_total 0 q1 with a | a
                  · have := Int.mul_pos (by omega : 0 < q1) (by omega : 0 < q1); omega
                  · have := Int.mul_pos_of_neg_of_neg (by omega : q1 < 0) (by omega : q1 < 0); omega
              omega
          exact rootFree60_case1_bound p1 p2 q1 q2 hp2p hpa hq2p hqa

private theorem z3_pole_single_bound (p q : Int) (hq : 0 < q) (hpq : 3 * q ≤ p) (u : Vec4Z)
    (hu_eq : p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3))
    (hu_pos : 0 < dot4 u u)
    (hu_cap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)) :
    31 * dot4 u u < 126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) := by
  let nu := dot4 u u
  let su := u.x0 * u.x0 + u.x3 * u.x3
  let ru := u.x1 * u.x1 + u.x2 * u.x2
  let du := u.x0 * u.x0 - u.x3 * u.x3
  have hnu_eq : nu = su + ru := by dsimp [nu, su, ru]; unfold dot4; omega
  have hru_nn : 0 ≤ ru := by have := sq_nonneg_k u.x1; have := sq_nonneg_k u.x2; dsimp [ru]; omega
  have hdu_bd : -ru ≤ 3 * du ∧ 3 * du ≤ ru := by
    have hp_pos : 0 < p := by omega
    have h1 : p * (ru - 3 * du) = (p - 3 * q) * ru + 6 * q * (u.x1 * u.x1) := by dsimp [ru, du]; grind
    have h2 : p * (ru + 3 * du) = (p - 3 * q) * ru + 6 * q * (u.x2 * u.x2) := by dsimp [ru, du]; grind
    have h1_nn : 0 ≤ (p - 3 * q) * ru + 6 * q * (u.x1 * u.x1) :=
      Int.add_nonneg (Int.mul_nonneg (show 0 ≤ p - 3 * q by omega) hru_nn)
        (Int.mul_nonneg (show 0 ≤ 6 * q by omega) (sq_nonneg_k u.x1))
    have h2_nn : 0 ≤ (p - 3 * q) * ru + 6 * q * (u.x2 * u.x2) :=
      Int.add_nonneg (Int.mul_nonneg (show 0 ≤ p - 3 * q by omega) hru_nn)
        (Int.mul_nonneg (show 0 ≤ 6 * q by omega) (sq_nonneg_k u.x2))
    have ha := nonneg_of_mul_nonneg_pos_k p (ru - 3 * du) hp_pos (by rw [h1]; exact h1_nn)
    have hb := nonneg_of_mul_nonneg_pos_k p (ru + 3 * du) hp_pos (by rw [h2]; exact h2_nn)
    omega
  have hdu_sq : 9 * (du * du) ≤ ru * ru := by
    by_cases h0 : 0 ≤ 3 * du
    · have := Int.mul_le_mul hdu_bd.2 hdu_bd.2 h0 hru_nn; grind
    · have := Int.mul_le_mul (by omega : -(3 * du) ≤ ru) (by omega : -(3 * du) ≤ ru) (by omega) hru_nn; grind
  have h4u03 : 9 * (su * su) - ru * ru ≤ 36 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by
    have hid : 4 * ((u.x0 * u.x3) * (u.x0 * u.x3)) = su * su - du * du := by dsimp [su, du]; grind
    omega
  let e : Int := 21 * su - 11 * nu
  have he_pos : 0 < e := by dsimp [e]; omega
  have hpoly : 441 * (9 * (su * su) - ru * ru) =
      989 * (nu * nu) + 218 * nu * e + 8 * (e * e) := by
    have hsu_r : 21 * su = 11 * nu + e := by dsimp [e]; omega
    have hru_r : 21 * ru = 10 * nu - e := by dsimp [e]; omega
    have h1 : 441 * (9 * (su * su) - ru * ru) = 8 * ((21 * su) * (21 * su)) + 2 * (21 * nu) * (21 * su) - (21 * nu) * (21 * nu) := by
      have : ru = nu - su := by omega
      rw [this]; grind
    rw [h1, hsu_r]; grind
  have hsq_strict : (31 * nu) * (31 * nu) <
      (126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
      (126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h4u03 (by omega : (0 : Int) ≤ 441)
    have hr : (126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
        (126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) =
        441 * (36 * ((u.x0 * u.x3) * (u.x0 * u.x3))) := by
      calc _ = 15876 * ((if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
                        (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) := by grind
        _ = 15876 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by rw [iabs_sq_k]
        _ = 441 * (36 * ((u.x0 * u.x3) * (u.x0 * u.x3))) := by grind
    have h_pos1 : 0 < 218 * nu * e := Int.mul_pos (Int.mul_pos (by omega) hu_pos) he_pos
    have h_nn2 : 0 ≤ 8 * (e * e) := Int.mul_nonneg (by omega) (sq_nonneg_k e)
    have h_nn3 : 0 ≤ 28 * (nu * nu) := Int.mul_nonneg (by omega) (sq_nonneg_k nu)
    have hl : (31 * nu) * (31 * nu) = 961 * (nu * nu) := by grind
    omega
  exact sq_lt_imp_lt_k (31 * nu) _ (Int.mul_nonneg (by omega) (by omega))
    (Int.mul_nonneg (by omega) (iabs_nonneg_k _)) hsq_strict

private theorem z3_belt_key_lemma (Ku Kv a b c d : Int)
    (hKu : 0 < Ku) (hKv : 0 < Kv)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hBA : 3 * (b * b - a * a) ≤ Ku) (hDC : 3 * (d * d - c * c) ≤ Kv)
    (hBbd : 60 * (b * b) ≤ 43 * Ku) (hDbd : 60 * (d * d) ≤ 43 * Kv)
    (hpos : a * c ≤ b * d) :
    180 * ((b * d - a * c) * (b * d - a * c)) ≤ 43 * (Ku * Kv) := by
  let M : Int := Ku * Kv
  have hM_pos : 0 < M := Int.mul_pos hKu hKv
  by_cases hBsmall : 3 * (b * b) ≤ Ku
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd); grind
    have hm := Int.mul_le_mul hBsmall hDbd (Int.mul_nonneg (by omega) (sq_nonneg_k d)) (by omega)
    have : 180 * ((b * b) * (d * d)) = (3 * (b * b)) * (60 * (d * d)) := by grind
    have : Ku * (43 * Kv) = 43 * M := by dsimp [M]; grind
    omega
  by_cases hDsmall : 3 * (d * d) ≤ Kv
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd); grind
    have hm := Int.mul_le_mul hBbd hDsmall (Int.mul_nonneg (by omega) (sq_nonneg_k d)) (by omega)
    have : 180 * ((b * b) * (d * d)) = (60 * (b * b)) * (3 * (d * d)) := by grind
    have : (43 * Ku) * Kv = 43 * M := by dsimp [M]; grind
    omega
  let tu : Int := 60 * (b * b) - 20 * Ku
  let tv : Int := 60 * (d * d) - 20 * Kv
  let A0 : Int := Ku * tv
  let B0 : Int := Kv * tu
  let W : Int := tu * tv
  let qs : Int := 3600 * ((b * b) * (d * d))
  let ps : Int := 3600 * ((a * a) * (c * c))
  have htu_bds : 0 ≤ tu ∧ tu ≤ 23 * Ku := by dsimp [tu]; omega
  have htv_bds : 0 ≤ tv ∧ tv ≤ 23 * Kv := by dsimp [tv]; omega
  have hA0_bds : 0 ≤ A0 ∧ A0 ≤ 23 * M := by
    refine ⟨Int.mul_nonneg (by omega) htv_bds.1, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left htv_bds.2 (by omega : 0 ≤ Ku); dsimp [A0, M]; grind
  have hB0_bds : 0 ≤ B0 ∧ B0 ≤ 23 * M := by
    refine ⟨Int.mul_nonneg (by omega) htu_bds.1, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left htu_bds.2 (by omega : 0 ≤ Kv); dsimp [B0, M]; grind
  have hW_nn : 0 ≤ W := Int.mul_nonneg htu_bds.1 htv_bds.1
  have hW_le_ps : W ≤ ps := by
    have h1 : tu ≤ 60 * (a * a) := by dsimp [tu]; omega
    have h2 : tv ≤ 60 * (c * c) := by dsimp [tv]; omega
    have := Int.mul_le_mul h1 h2 htv_bds.1 (Int.mul_nonneg (by omega) (sq_nonneg_k a))
    dsimp [W, ps]; grind
  have hps_le_qs : ps ≤ qs := by
    have hsq : (a * c) * (a * c) ≤ (b * d) * (b * d) :=
      Int.mul_le_mul hpos hpos (Int.mul_nonneg ha hc) (Int.mul_nonneg hb hd)
    dsimp [ps, qs]; grind
  have hqs_eq : qs = 400 * M + 20 * (A0 + B0) + W := by
    dsimp [qs, M, A0, B0, W, tu, tv]; grind
  have hMW_eq : M * W = A0 * B0 := by dsimp [M, W, A0, B0]; grind
  have hgoal_iff : qs + ps - 860 * M ≤ 7200 * (a * b * c * d) →
      180 * ((b * d - a * c) * (b * d - a * c)) ≤ 43 * M := by
    intro h
    have h20 : 20 * (43 * M - 180 * ((b * d - a * c) * (b * d - a * c))) =
        7200 * (a * b * c * d) - (qs + ps - 860 * M) := by dsimp [qs, ps]; grind
    have := nonneg_of_mul_nonneg_pos_k 20 _ (by omega) (by rw [h20]; omega)
    omega
  by_cases hX : qs + ps - 860 * M ≤ 0
  · exact hgoal_iff (by
      have := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd; omega)
  · let Fbig (x : Int) : Int := 4 * qs * x - (qs + x - 860 * M) * (qs + x - 860 * M)
    have hF_qs : 0 ≤ Fbig qs := by
      have hid : Fbig qs = 860 * M * (4 * qs - 860 * M) := by dsimp [Fbig]; grind
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
    let x0 : Int := if 860 * M ≤ qs + W then W else 860 * M - qs
    have hx0_le_ps : x0 ≤ ps := by dsimp [x0]; split <;> omega
    have hF_x0 : 0 ≤ Fbig x0 := by
      dsimp [x0]
      by_cases hsum : 860 * M ≤ qs + W
      · rw [ite_eq_left hsum]
        have hF_W_eq : Fbig W =
            40 * (10 * A0 * (23 * M - A0) + 10 * B0 * (23 * M - B0) +
                  43 * M * W + 23 * M * (10 * (A0 + B0) + W - 230 * M)) := by
          dsimp [Fbig]
          rw [hqs_eq]
          have : A0 * B0 = M * W := hMW_eq.symm
          grind
        rw [hF_W_eq]
        have t1 : 0 ≤ 10 * A0 * (23 * M - A0) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hA0_bds.1) (by omega)
        have t2 : 0 ≤ 10 * B0 * (23 * M - B0) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hB0_bds.1) (by omega)
        have t3 : 0 ≤ 43 * M * W :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hW_nn
        have t4 : 0 ≤ 23 * M * (10 * (A0 + B0) + W - 230 * M) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        omega
      · rw [ite_eq_right hsum]
        have hid : Fbig (860 * M - qs) = 4 * qs * (860 * M - qs) := by dsimp [Fbig]; grind
        rw [hid]
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hF_ps : 0 ≤ Fbig ps := by
      have hconv : (qs - x0) * Fbig ps =
          (qs - ps) * Fbig x0 + (ps - x0) * Fbig qs + (qs - ps) * (ps - x0) * (qs - x0) := by
        dsimp [Fbig]; grind
      by_cases hqx : qs = x0
      · have : ps = qs := by omega
        rw [this]; exact hF_qs
      · have hrhs : 0 ≤ (qs - ps) * Fbig x0 + (ps - x0) * Fbig qs + (qs - ps) * (ps - x0) * (qs - x0) :=
          Int.add_nonneg
            (Int.add_nonneg (Int.mul_nonneg (by omega) hF_x0) (Int.mul_nonneg (by omega) hF_qs))
            (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        exact nonneg_of_mul_nonneg_pos_k (qs - x0) (Fbig ps) (by omega) (by omega)
    have h4qp : (qs + ps - 860 * M) * (qs + ps - 860 * M) ≤
        (7200 * (a * b * c * d)) * (7200 * (a * b * c * d)) := by
      have hqp_eq : (7200 * (a * b * c * d)) * (7200 * (a * b * c * d)) = 4 * qs * ps := by
        dsimp [qs, ps]; grind
      dsimp [Fbig] at hF_ps; omega
    have hle := sq_le_imp_le_k (qs + ps - 860 * M) (7200 * (a * b * c * d)) (by omega)
      (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd)) h4qp
    exact hgoal_iff (by omega)

private theorem z3_belt_side_bounds (p q : Int) (hq : 0 < q) (hpq : 3 * q ≤ p) (w : Vec4Z)
    (hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3))
    (hw_belt : 21 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w)
    (_hw2 : w.x2 * w.x2 < 3 * (w.x1 * w.x1)) :
    3 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ w.x1 * w.x1 + w.x2 * w.x2 ∧
    60 * (w.x3 * w.x3) ≤ 43 * (w.x1 * w.x1 + w.x2 * w.x2) := by
  let ru := w.x1 * w.x1 + w.x2 * w.x2
  have hru_nn : 0 ≤ ru := by have := sq_nonneg_k w.x1; have := sq_nonneg_k w.x2; dsimp [ru]; omega
  have hsu_bd : 10 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * ru := by
    unfold dot4 at hw_belt; dsimp [ru]; omega
  have hp_pos : 0 < p := by omega
  have hdiff_ru : 3 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ ru := by
    have h1 : p * (ru - 3 * (w.x3 * w.x3 - w.x0 * w.x0)) =
        (p - 3 * q) * ru + 6 * q * (w.x2 * w.x2) := by dsimp [ru]; grind
    have h1_nn : 0 ≤ (p - 3 * q) * ru + 6 * q * (w.x2 * w.x2) :=
      Int.add_nonneg (Int.mul_nonneg (show 0 ≤ p - 3 * q by omega) hru_nn)
        (Int.mul_nonneg (show 0 ≤ 6 * q by omega) (sq_nonneg_k w.x2))
    have ha := nonneg_of_mul_nonneg_pos_k p _ hp_pos (by rw [h1]; exact h1_nn)
    omega
  have h60 : 60 * (w.x3 * w.x3) ≤ 43 * ru := by omega
  exact ⟨hdiff_ru, h60⟩

private theorem z3_belt_mid_neg_bound (p q : Int) (hq : 0 < q) (hpq : 3 * q ≤ p) (w : Vec4Z)
    (hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3))
    (hw_mid : 3 * (w.x1 * w.x1) ≤ w.x2 * w.x2) :
    w.x3 * w.x3 ≤ w.x0 * w.x0 := by
  have hsub : p * (w.x0 * w.x0 - w.x3 * w.x3) = q * (w.x2 * w.x2 - w.x1 * w.x1) := by grind
  have h12 : w.x1 * w.x1 ≤ w.x2 * w.x2 := by have := sq_nonneg_k w.x1; omega
  have := nonneg_of_mul_nonneg_pos_k p (w.x0 * w.x0 - w.x3 * w.x3) (by omega)
    (by rw [hsub]; exact Int.mul_nonneg (by omega) (by omega))
  omega

private theorem iabs_sub_le_add (a b : Int) :
    (if 0 ≤ a then a else -a) - (if 0 ≤ b then b else -b) ≤
    if 0 ≤ a + b then a + b else -(a + b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hab : 0 ≤ a + b <;>
    simp only [ha, hb, hab, ↓reduceIte] <;> omega

theorem root_free_z3_kappa_ge3_exact_bounds (p q : Int) (u v : Vec4Z) :
    z3PoleBelt8Color u < 8 ∧
    z3PoleBelt8Color (neg4 u) = z3PoleBelt8Color u ∧
    z3PoleBelt8Color ⟨0, 1, 1, 0⟩ = 2 ∧
    z3PoleBelt8Color ⟨0, -1, 1, 0⟩ = 6 ∧
    ((0 < q ∧ 3 * q ≤ p ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3) ∧
      p * (v.x0 * v.x0) + q * (v.x1 * v.x1) = q * (v.x2 * v.x2) + p * (v.x3 * v.x3) ∧
      z3PoleBelt8Color u = z3PoleBelt8Color v) →
      if 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3) then
        dot4 u u * dot4 v v < 3969 * (dot4 u v * dot4 u v)
      else
        dot4 u u * dot4 v v ≤ 35721 * (dot4 u v * dot4 u v)) := by
  refine ⟨z3PoleBelt8Color_lt_eight u, z3PoleBelt8Color_neg u, by decide, by decide, ?_⟩
  intro ⟨hq, hpq, hu_pos, hv_pos, hu_eq, hv_eq, hSame⟩
  by_cases hu_cap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)
  · rw [ite_eq_left hu_cap]
    have hv_cap : 11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3) := by
      by_cases hvc : 11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3)
      · exact hvc
      · unfold z3PoleBelt8Color at hSame
        rw [ite_eq_left hu_cap, ite_eq_right hvc] at hSame
        dsimp only at hSame
        have : (if 0 ≤ u.x0 * u.x3 then (0 : Nat) else 1) < 2 := by split <;> omega
        omega
    have hsgn : (if 0 ≤ u.x0 * u.x3 then (0 : Nat) else 1) =
        (if 0 ≤ v.x0 * v.x3 then 0 else 1) := by
      unfold z3PoleBelt8Color at hSame
      rw [ite_eq_left hu_cap, ite_eq_left hv_cap] at hSame; exact hSame
    have hu_b := z3_pole_single_bound p q hq hpq u hu_eq hu_pos hu_cap
    have hv_b := z3_pole_single_bound p q hq hpq v hv_eq hv_pos hv_cap
    let A : Int := 63 * (if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3))
    let B : Int := 63 * (if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2))
    have hcross_nn : 0 ≤ (u.x0 * v.x0) * (u.x3 * v.x3) := by
      have : (u.x0 * v.x0) * (u.x3 * v.x3) = (u.x0 * u.x3) * (v.x0 * v.x3) := by grind
      rw [this]; exact abs_prod_nonneg_k _ _ hsgn
    have hA2 : 961 * (dot4 u u * dot4 v v) < A * A := by
      have hm_u : 0 < (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) :=
        pos_of_mul_pos_pos_k 126 _ (show (0 : Int) < 126 by omega)
          (by have := Int.mul_pos (show (0 : Int) < 31 by omega) hu_pos; omega)
      have hm_v : 0 < (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3)) :=
        pos_of_mul_pos_pos_k 126 _ (show (0 : Int) < 126 by omega)
          (by have := Int.mul_pos (show (0 : Int) < 31 by omega) hv_pos; omega)
      have hm1 := Int.mul_lt_mul_of_pos_left hv_b (Int.mul_pos (show (0 : Int) < 31 by omega) hu_pos)
      have hm2 := Int.mul_lt_mul_of_pos_right hu_b (Int.mul_pos (show (0 : Int) < 126 by omega) hm_v)
      have h1 : 961 * (dot4 u u * dot4 v v) <
          (126 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
          (126 * (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3))) := by grind
      have hprod_eq : (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
          (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3)) =
          (u.x0 * v.x0) * (u.x3 * v.x3) := by
        rw [iabs_mul_k]
        have hnn : 0 ≤ (u.x0 * u.x3) * (v.x0 * v.x3) := by
          have : (u.x0 * u.x3) * (v.x0 * v.x3) = (u.x0 * v.x0) * (u.x3 * v.x3) := by grind
          omega
        rw [ite_eq_left hnn]; grind
      have hamgm : 4 * ((u.x0 * v.x0) * (u.x3 * v.x3)) ≤
          (u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3) := by
        have := sq_nonneg_k (u.x0 * v.x0 - u.x3 * v.x3); grind
      have hAA : A * A = 3969 * ((u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3)) := by
        dsimp [A]
        calc _ = 3969 * ((if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3)) *
                         (if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3))) := by grind
          _ = 3969 * ((u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3)) := by rw [iabs_sq_k]
      grind
    have hB2 : B * B ≤ 900 * (dot4 u u * dot4 v v) := by
      have hru : 21 * (u.x1 * u.x1 + u.x2 * u.x2) ≤ 10 * dot4 u u := by unfold dot4 at hu_cap ⊢; omega
      have hrv : 21 * (v.x1 * v.x1 + v.x2 * v.x2) ≤ 10 * dot4 v v := by unfold dot4 at hv_cap ⊢; omega
      have hcs := cauchy_schwarz_2_k u.x1 u.x2 v.x1 v.x2
      have hm := Int.mul_le_mul hru hrv
        (Int.mul_nonneg (by omega) (by have := sq_nonneg_k v.x1; have := sq_nonneg_k v.x2; omega))
        (Int.mul_nonneg (by omega) (by omega))
      have hBB : B * B = 3969 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) := by
        dsimp [B]
        calc _ = 3969 * ((if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2)) *
                         (if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2))) := by grind
          _ = 3969 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) := by rw [iabs_sq_k]
      have h9 := Int.mul_le_mul_of_nonneg_left hcs (by omega : (0 : Int) ≤ 441)
      have h10 : 441 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) ≤
          100 * (dot4 u u * dot4 v v) := by grind
      have h11 := Int.mul_le_mul_of_nonneg_left h10 (by omega : (0 : Int) ≤ 9)
      grind
    have hsub := sub_sq_ratio_lt 31 30 (dot4 u u * dot4 v v) A B
      (by omega) (by omega) (by omega) (Int.mul_pos hu_pos hv_pos)
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _)) hA2 hB2
    have htri : A - B ≤ 63 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) := by
      have hd : dot4 u v = (u.x0 * v.x0 + u.x3 * v.x3) + (u.x1 * v.x1 + u.x2 * v.x2) := by
        unfold dot4; omega
      dsimp [A, B]; split <;> split <;> split <;> omega
    have hAB_nn : 0 ≤ A - B := by
      have hpB_sq : (31 * B) * (31 * B) < (30 * A) * (30 * A) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hB2 (by omega : (0 : Int) ≤ 961)
        have h2 := Int.mul_lt_mul_of_pos_left hA2 (by omega : (0 : Int) < 900)
        grind
      have hlt := sq_lt_imp_lt_k (31 * B) (30 * A)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _)))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _))) hpB_sq
      have hA_nn : 0 ≤ A := Int.mul_nonneg (by omega) (iabs_nonneg_k _)
      omega
    have hsq_fin := Int.mul_le_mul htri htri hAB_nn
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
    have hd_sq : (63 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) *
        (63 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) =
        3969 * (dot4 u v * dot4 u v) := by
      calc _ = 3969 * ((if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) *
                       (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) := by grind
        _ = 3969 * (dot4 u v * dot4 u v) := by rw [iabs_sq_k]
    rw [hd_sq] at hsq_fin; grind
  · rw [ite_eq_right hu_cap]
    have hv_cap : ¬(11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3)) := by
      intro hvc
      unfold z3PoleBelt8Color at hSame
      rw [ite_eq_right hu_cap, ite_eq_left hvc] at hSame
      dsimp only at hSame
      have : (if 0 ≤ v.x0 * v.x3 then (0 : Nat) else 1) < 2 := by split <;> omega
      omega
    have hu_belt : 21 * (u.x0 * u.x0 + u.x3 * u.x3) ≤ 11 * dot4 u u := by omega
    have hv_belt : 21 * (v.x0 * v.x0 + v.x3 * v.x3) ≤ 11 * dot4 v v := by omega
    have hu_r : 10 * dot4 u u ≤ 21 * (u.x1 * u.x1 + u.x2 * u.x2) := by unfold dot4 at hu_belt ⊢; omega
    have hv_r : 10 * dot4 v v ≤ 21 * (v.x1 * v.x1 + v.x2 * v.x2) := by unfold dot4 at hv_belt ⊢; omega
    have hu_nz12 : ¬(u.x1 = 0 ∧ u.x2 = 0) := by
      intro ⟨h1, h2⟩; rw [h1, h2] at hu_r; omega
    have hv_nz12 : ¬(v.x1 = 0 ∧ v.x2 = 0) := by
      intro ⟨h1, h2⟩; rw [h1, h2] at hv_r; omega
    let w := if upperHalf2 u.x1 u.x2 then u else neg4 u
    let z := if upperHalf2 v.x1 v.x2 then v else neg4 v
    have hw_u : upperHalf2 w.x1 w.x2 = true := by
      dsimp [w]
      by_cases hu : upperHalf2 u.x1 u.x2 = true
      · rw [ite_eq_left hu]; exact hu
      · rw [ite_eq_right hu]; unfold neg4; dsimp only
        rw [upperHalf2_neg_k u.x1 u.x2 hu_nz12]
        cases hh : upperHalf2 u.x1 u.x2 <;> simp_all
    have hz_u : upperHalf2 z.x1 z.x2 = true := by
      dsimp [z]
      by_cases hv : upperHalf2 v.x1 v.x2 = true
      · rw [ite_eq_left hv]; exact hv
      · rw [ite_eq_right hv]; unfold neg4; dsimp only
        rw [upperHalf2_neg_k v.x1 v.x2 hv_nz12]
        cases hh : upperHalf2 v.x1 v.x2 <;> simp_all
    have hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3) := by
      dsimp [w]; by_cases hu : upperHalf2 u.x1 u.x2 = true
      · rw [ite_eq_left hu]; exact hu_eq
      · rw [ite_eq_right hu]; unfold neg4; grind
    have hz_eq : p * (z.x0 * z.x0) + q * (z.x1 * z.x1) = q * (z.x2 * z.x2) + p * (z.x3 * z.x3) := by
      dsimp [z]; by_cases hv : upperHalf2 v.x1 v.x2 = true
      · rw [ite_eq_left hv]; exact hv_eq
      · rw [ite_eq_right hv]; unfold neg4; grind
    have hnw : dot4 w w = dot4 u u := by
      dsimp [w]; split
      · rfl
      · exact dot4_neg_neg_k u u
    have hnz : dot4 z z = dot4 v v := by
      dsimp [z]; split
      · rfl
      · exact dot4_neg_neg_k v v
    have hdsq_eq : dot4 w z * dot4 w z = dot4 u v * dot4 u v := by
      dsimp [w, z]; split <;> split
      · rfl
      · rw [dot4_neg_right_k]; grind
      · rw [dot4_neg_left_k]; grind
      · rw [dot4_neg_neg_k]
    have hw_belt' : 21 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w := by
      rw [hnw]; dsimp [w]; split
      · exact hu_belt
      · unfold neg4; grind
    have hz_belt' : 21 * (z.x0 * z.x0 + z.x3 * z.x3) ≤ 11 * dot4 z z := by
      rw [hnz]; dsimp [z]; split
      · exact hv_belt
      · unfold neg4; grind
    have hsec_eq : rootFree60Sector3 w.x1 w.x2 = rootFree60Sector3 z.x1 z.x2 ∧
        (if 0 ≤ w.x0 then (0 : Nat) else 1) = (if 0 ≤ z.x0 then 0 else 1) := by
      unfold z3PoleBelt8Color at hSame
      rw [ite_eq_right hu_cap, ite_eq_right hv_cap] at hSame
      dsimp only at hSame
      change 2 + 2 * rootFree60Sector3 w.x1 w.x2 + (if 0 ≤ w.x0 then 0 else 1) =
             2 + 2 * rootFree60Sector3 z.x1 z.x2 + (if 0 ≤ z.x0 then 0 else 1) at hSame
      have b1 : (if 0 ≤ w.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      have b2 : (if 0 ≤ z.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      constructor <;> omega
    have h0_nn : 0 ≤ w.x0 * z.x0 := abs_prod_nonneg_k w.x0 z.x0 hsec_eq.2
    have hcos := rootFree60_cos_bound w.x1 w.x2 z.x1 z.x2 hw_u hz_u hsec_eq.1
    let rw_n := w.x1 * w.x1 + w.x2 * w.x2
    let rz_n := z.x1 * z.x1 + z.x2 * z.x2
    have hrw_pos : 0 < rw_n := by
      have : 0 < dot4 w w := by rw [hnw]; exact hu_pos
      have : 10 * dot4 w w ≤ 21 * rw_n := by unfold dot4 at hw_belt' ⊢; dsimp [rw_n]; omega
      omega
    have hrz_pos : 0 < rz_n := by
      have : 0 < dot4 z z := by rw [hnz]; exact hv_pos
      have : 10 * dot4 z z ≤ 21 * rz_n := by unfold dot4 at hz_belt' ⊢; dsimp [rz_n]; omega
      omega
    have hMr_le : rw_n * rz_n ≤ 8100 * (dot4 w z * dot4 w z) := by
      let d12 := w.x1 * z.x1 + w.x2 * z.x2
      let d03 := w.x0 * z.x0 + w.x3 * z.x3
      have hdot_split : dot4 w z = d12 + d03 := by unfold dot4; dsimp [d12, d03]; omega
      by_cases hd03_nn : 0 ≤ d03
      · have hge : d12 ≤ dot4 w z := by omega
        have hdsq := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : rw_n * rz_n ≤ 4 * (d12 * d12) := hcos.2
        have := sq_nonneg_k (dot4 w z)
        omega
      · have hd03_neg : d03 < 0 := by omega
        have hw3z3_neg : w.x3 * z.x3 < 0 := by dsimp [d03] at hd03_neg; omega
        have h180 : 180 * (d03 * d03) ≤ 43 * (rw_n * rz_n) := by
          have hs_ne1 : ¬(3 * (w.x1 * w.x1) ≤ w.x2 * w.x2 ∧ 3 * (z.x1 * z.x1) ≤ z.x2 * z.x2) := by
            intro ⟨h1, h2⟩
            have hw3 := z3_belt_mid_neg_bound p q hq hpq w hw_eq h1
            have hz3 := z3_belt_mid_neg_bound p q hq hpq z hz_eq h2
            have hm := Int.mul_le_mul hw3 hz3 (sq_nonneg_k z.x3) (sq_nonneg_k w.x0)
            have hsq : (w.x3 * z.x3) * (w.x3 * z.x3) ≤ (w.x0 * z.x0) * (w.x0 * z.x0) := by grind
            have hb := abs_le_of_sq_le_k (w.x0 * z.x0) (w.x3 * z.x3) h0_nn hsq
            dsimp [d03] at hd03_neg; omega
          have hside_w : w.x2 * w.x2 < 3 * (w.x1 * w.x1) := by
            unfold rootFree60Sector3 at hsec_eq
            by_cases h0w : 0 < w.x1 ∧ 3 * (w.x1 * w.x1) > w.x2 * w.x2
            · omega
            · by_cases h2w : w.x1 < 0 ∧ 3 * (w.x1 * w.x1) > w.x2 * w.x2
              · omega
              · have h1w : 3 * (w.x1 * w.x1) ≤ w.x2 * w.x2 := by
                  by_cases h1 : 0 < w.x1
                  · omega
                  · by_cases h2 : w.x1 < 0
                    · omega
                    · have hz1 : w.x1 = 0 := by omega
                      rw [hz1] at *; have := sq_nonneg_k w.x2; omega
                have hsec_w : (if 0 < w.x1 && 3 * (w.x1 * w.x1) > w.x2 * w.x2 then 0
                    else if w.x1 < 0 && 3 * (w.x1 * w.x1) > w.x2 * w.x2 then 2 else 1) = 1 := by
                  have b0 : (decide (0 < w.x1) && decide (3 * (w.x1 * w.x1) > w.x2 * w.x2)) = false := by
                    by_cases h : 0 < w.x1
                    · simp [h, show ¬(3 * (w.x1 * w.x1) > w.x2 * w.x2) by omega]
                    · simp [h]
                  have b2 : (decide (w.x1 < 0) && decide (3 * (w.x1 * w.x1) > w.x2 * w.x2)) = false := by
                    by_cases h : w.x1 < 0
                    · simp [h, show ¬(3 * (w.x1 * w.x1) > w.x2 * w.x2) by omega]
                    · simp [h]
                  simp [b0, b2]
                have hsec_z1 : (if 0 < z.x1 && 3 * (z.x1 * z.x1) > z.x2 * z.x2 then 0
                    else if z.x1 < 0 && 3 * (z.x1 * z.x1) > z.x2 * z.x2 then 2 else 1) = 1 := by
                  have hs1 := hsec_eq.1
                  unfold rootFree60Sector3 at hs1
                  rw [← hs1]; exact hsec_w
                have h1z : 3 * (z.x1 * z.x1) ≤ z.x2 * z.x2 := by
                  by_cases h0z : 0 < z.x1 ∧ 3 * (z.x1 * z.x1) > z.x2 * z.x2
                  · have : (decide (0 < z.x1) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = true := by
                      simp [h0z.1, h0z.2]
                    simp [this] at hsec_z1
                  · by_cases h2z : z.x1 < 0 ∧ 3 * (z.x1 * z.x1) > z.x2 * z.x2
                    · have b0z : (decide (0 < z.x1) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = false := by
                        simp [show ¬(0 < z.x1) by omega]
                      have b2z : (decide (z.x1 < 0) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = true := by
                        simp [h2z.1, h2z.2]
                      simp [b0z, b2z] at hsec_z1
                    · by_cases h1 : 0 < z.x1
                      · omega
                      · by_cases h2 : z.x1 < 0
                        · omega
                        · have hz1 : z.x1 = 0 := by omega
                          rw [hz1] at *; have := sq_nonneg_k z.x2; omega
                exact False.elim (hs_ne1 ⟨h1w, h1z⟩)
          have hside_z : z.x2 * z.x2 < 3 * (z.x1 * z.x1) := by
            have hs1 := hsec_eq.1
            unfold rootFree60Sector3 at hs1
            by_cases h0w : 0 < w.x1
            · have b0w : (decide (0 < w.x1) && decide (3 * (w.x1 * w.x1) > w.x2 * w.x2)) = true := by
                simp [h0w, show 3 * (w.x1 * w.x1) > w.x2 * w.x2 by omega]
              rw [ite_eq_left b0w] at hs1
              by_cases h0z : (decide (0 < z.x1) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0z; omega
              · rw [ite_eq_right h0z] at hs1; split at hs1 <;> omega
            · have h2w : w.x1 < 0 := by
                by_cases h : w.x1 < 0
                · exact h
                · have hz1 : w.x1 = 0 := by omega
                  rw [hz1] at hside_w; have := sq_nonneg_k w.x2; omega
              have b0w : (decide (0 < w.x1) && decide (3 * (w.x1 * w.x1) > w.x2 * w.x2)) = false := by
                simp [h0w]
              have b2w : (decide (w.x1 < 0) && decide (3 * (w.x1 * w.x1) > w.x2 * w.x2)) = true := by
                simp [h2w, show 3 * (w.x1 * w.x1) > w.x2 * w.x2 by omega]
              rw [ite_eq_right (by rw [b0w]; decide), ite_eq_left b2w] at hs1
              by_cases h0z : (decide (0 < z.x1) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = true
              · rw [ite_eq_left h0z] at hs1; omega
              · rw [ite_eq_right h0z] at hs1
                by_cases h2z : (decide (z.x1 < 0) && decide (3 * (z.x1 * z.x1) > z.x2 * z.x2)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2z; omega
                · rw [ite_eq_right h2z] at hs1; omega
          have hbw := z3_belt_side_bounds p q hq hpq w hw_eq hw_belt' hside_w
          have hbz := z3_belt_side_bounds p q hq hpq z hz_eq hz_belt' hside_z
          let a0 : Int := if 0 ≤ w.x0 then w.x0 else -w.x0
          let c0 : Int := if 0 ≤ z.x0 then z.x0 else -z.x0
          let b0 : Int := if 0 ≤ w.x3 then w.x3 else -w.x3
          let d0 : Int := if 0 ≤ z.x3 then z.x3 else -z.x3
          have hkey := z3_belt_key_lemma rw_n rz_n a0 b0 c0 d0 hrw_pos hrz_pos
            (iabs_nonneg_k _) (iabs_nonneg_k _) (iabs_nonneg_k _) (iabs_nonneg_k _)
            (by rw [iabs_sq_k, iabs_sq_k]; exact hbw.1)
            (by rw [iabs_sq_k, iabs_sq_k]; exact hbz.1)
            (by rw [iabs_sq_k]; exact hbw.2)
            (by rw [iabs_sq_k]; exact hbz.2)
            (by
              have h0_eq : a0 * c0 = w.x0 * z.x0 := by
                dsimp [a0, c0]; rw [iabs_mul_k, ite_eq_left h0_nn]
              have h3_eq : b0 * d0 = -(w.x3 * z.x3) := by
                dsimp [b0, d0]; rw [iabs_mul_k, ite_eq_right (by omega : ¬(0 ≤ w.x3 * z.x3))]
              omega)
          have hd03_eq : b0 * d0 - a0 * c0 = -d03 := by
            have h0_eq : a0 * c0 = w.x0 * z.x0 := by
              dsimp [a0, c0]; rw [iabs_mul_k, ite_eq_left h0_nn]
            have h3_eq : b0 * d0 = -(w.x3 * z.x3) := by
              dsimp [b0, d0]; rw [iabs_mul_k, ite_eq_right (by omega : ¬(0 ≤ w.x3 * z.x3))]
            dsimp [d03]; omega
          rw [hd03_eq] at hkey
          have : (-d03) * (-d03) = d03 * d03 := by grind
          rw [this] at hkey; exact hkey
        have hA2 : 45 * 45 * (rw_n * rz_n) ≤ (90 * d12) * (90 * d12) := by
          have := Int.mul_le_mul_of_nonneg_left hcos.2 (by omega : (0 : Int) ≤ 2025)
          grind
        have hB2 : (-90 * d03) * (-90 * d03) ≤ 44 * 44 * (rw_n * rz_n) := by
          have h45 := Int.mul_le_mul_of_nonneg_left h180 (show (0 : Int) ≤ 45 by omega)
          have hstep := Int.mul_le_mul_of_nonneg_right (show (1935 : Int) ≤ 1936 by omega)
            (Int.mul_nonneg (show 0 ≤ rw_n by omega) (show 0 ≤ rz_n by omega))
          grind
        have hsub := sub_sq_ratio_le 45 44 (rw_n * rz_n) (90 * d12) (-90 * d03)
          (by omega) (by omega) (by omega) (Int.mul_nonneg (by omega) (by omega))
          (by omega) (by omega) hA2 hB2
        have h90_eq : (90 * d12 - (-90 * d03)) * (90 * d12 - (-90 * d03)) =
            8100 * (dot4 w z * dot4 w z) := by
          rw [hdot_split]; grind
        rw [h90_eq] at hsub; grind
    have hnu_r : 10 * dot4 w w ≤ 21 * rw_n := by unfold dot4 at hw_belt' ⊢; dsimp [rw_n]; omega
    have hnv_r : 10 * dot4 z z ≤ 21 * rz_n := by unfold dot4 at hz_belt' ⊢; dsimp [rz_n]; omega
    have hm := Int.mul_le_mul hnu_r hnv_r
      (Int.mul_nonneg (by omega) (dot4_nonneg_k z))
      (Int.mul_nonneg (by omega) (by omega))
    have h1 : 100 * (dot4 w w * dot4 z z) ≤ 441 * (rw_n * rz_n) := by grind
    have h2 := Int.mul_le_mul_of_nonneg_left hMr_le (by omega : (0 : Int) ≤ 441)
    rw [← hnw, ← hnz, ← hdsq_eq]
    have h3 : 100 * (dot4 w w * dot4 z z) ≤ 100 * (35721 * (dot4 w z * dot4 w z)) := by grind
    have := nonneg_of_mul_nonneg_pos_k 100
      (35721 * (dot4 w z * dot4 w z) - dot4 w w * dot4 z z) (by omega) (by grind)
    omega

-- ===========================================================================
-- 4. Universal 9-part barrier for ALL asymmetric (2,2,0) cones with l2 != m3
-- ===========================================================================

def asymPolarOctant9 (l2 m3 : Int) (u : Vec4Z) : Nat :=
  if (m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1) then
    0
  else
    let w := if 0 < u.x0 then u else if u.x0 < 0 then neg4 u
             else if firstNonzeroPos4 u then u else neg4 u
    1 + octant3 ⟨w.x1, w.x2, w.x3, 0⟩

private theorem asymPolarOctant9_lt_nine (l2 m3 : Int) (u : Vec4Z) :
    asymPolarOctant9 l2 m3 u < 9 := by
  unfold asymPolarOctant9
  by_cases hcap : (m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1)
  · rw [ite_eq_left hcap]; omega
  · rw [ite_eq_right hcap]
    generalize (if 0 < u.x0 then u else if u.x0 < 0 then neg4 u
                else if firstNonzeroPos4 u then u else neg4 u) = w
    unfold octant3; dsimp only
    by_cases b1 : 0 ≤ w.x1 <;> by_cases b2 : 0 ≤ w.x2 <;> by_cases b3 : 0 ≤ w.x3 <;>
      simp only [b1, b2, b3, ↓reduceIte] <;> omega

private theorem asymPolarOctant9_neg (l2 m3 : Int) (u : Vec4Z) :
    asymPolarOctant9 l2 m3 (neg4 u) = asymPolarOctant9 l2 m3 u := by
  unfold asymPolarOctant9
  have hsq : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x2 * (neg4 u).x2 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3 := by unfold neg4; grind
  have h1sq : (neg4 u).x1 * (neg4 u).x1 = u.x1 * u.x1 := by unfold neg4; grind
  rw [hsq, h1sq]
  by_cases hcap : (m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1)
  · simp only [hcap, ↓reduceIte]
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    have hnn := neg4_neg4_k u
    by_cases hp : 0 < u.x0
    · have hnp : ¬(0 < -u.x0) := by omega
      have hnn0 : -u.x0 < 0 := by omega
      unfold neg4 at *; dsimp only at *
      simp only [hp, hnp, hnn0, ↓reduceIte, hnn]
    · by_cases hn : u.x0 < 0
      · have hnp : 0 < -u.x0 := by omega
        unfold neg4 at *; dsimp only at *
        simp only [hp, hn, hnp, ↓reduceIte]
      · have hz : u.x0 = 0 := by omega
        by_cases h0 : u = ⟨0, 0, 0, 0⟩
        · subst h0; rfl
        · have hf := firstNonzeroPos4_neg_k u h0
          have hnz0 : -u.x0 = 0 := by omega
          simp only [show ¬(0 < (neg4 u).x0) by unfold neg4; dsimp; omega,
                     show ¬((neg4 u).x0 < 0) by unfold neg4; dsimp; omega,
                     hp, hn, ↓reduceIte]
          by_cases hfp : firstNonzeroPos4 u = true
          · have hfn : firstNonzeroPos4 (neg4 u) = false := by rw [hf, hfp]; rfl
            simp only [hfp, hfn, hnn, ↓reduceIte, Bool.false_eq_true]
          · have hff : firstNonzeroPos4 u = false := by cases hv : firstNonzeroPos4 u <;> simp_all
            have hfn : firstNonzeroPos4 (neg4 u) = true := by rw [hf, hff]; rfl
            simp only [hff, hfn, ↓reduceIte, Bool.false_eq_true]

theorem asymmetric_2_2_0_unequal_min_nine_part_universal_barrier
    (l1 l2 m3 m4 : Int) (u v : Vec4Z) :
    asymPolarOctant9 l2 m3 u < 9 ∧
    asymPolarOctant9 l2 m3 (neg4 u) = asymPolarOctant9 l2 m3 u ∧
    ((0 < l1 ∧ 0 < l2 ∧ l2 < m3 ∧ m3 ≤ m4 ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      l1 * (u.x0 * u.x0) + l2 * (u.x1 * u.x1) = m3 * (u.x2 * u.x2) + m4 * (u.x3 * u.x3) ∧
      l1 * (v.x0 * v.x0) + l2 * (v.x1 * v.x1) = m3 * (v.x2 * v.x2) + m4 * (v.x3 * v.x3) ∧
      asymPolarOctant9 l2 m3 u = asymPolarOctant9 l2 m3 v) →
      (l2 * (m3 - l2)) * (l2 * (m3 - l2)) * (dot4 u u * dot4 v v) ≤
      ((m3 + 3 * l2) * (l1 + m3)) * ((m3 + 3 * l2) * (l1 + m3)) * (dot4 u v * dot4 u v)) := by
  refine ⟨asymPolarOctant9_lt_nine l2 m3 u, asymPolarOctant9_neg l2 m3 u, ?_⟩
  intro ⟨hl1, hl2, hl2m3, hm3m4, hu_pos, hv_pos, hu_eq, hv_eq, hSame⟩
  let nu := dot4 u u
  let nv := dot4 v v
  let ru := u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3
  let rv := v.x0 * v.x0 + v.x2 * v.x2 + v.x3 * v.x3
  let s := m3 + 3 * l2
  let p := m3 + l2
  let q := 2 * l2
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hp_pos : 0 < p := by dsimp [p]; omega
  have hq_pos : 0 < q := by dsimp [q]; omega
  have hqp : q < p := by dsimp [p, q]; omega
  have hnu_eq : nu = u.x1 * u.x1 + ru := by dsimp [nu, ru]; unfold dot4; omega
  have hnv_eq : nv = v.x1 * v.x1 + rv := by dsimp [nv, rv]; unfold dot4; omega
  by_cases hu_cap : p * ru < q * (u.x1 * u.x1)
  · have hv_cap : p * rv < q * (v.x1 * v.x1) := by
      by_cases hvc : p * rv < q * (v.x1 * v.x1)
      · exact hvc
      · unfold asymPolarOctant9 at hSame
        have huc' : (m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1) := hu_cap
        have hvc' : ¬((m3 + l2) * (v.x0 * v.x0 + v.x2 * v.x2 + v.x3 * v.x3) < 2 * l2 * (v.x1 * v.x1)) := hvc
        rw [ite_eq_left huc', ite_eq_right hvc'] at hSame
        change (0 : Nat) = 1 + octant3 _ at hSame; omega
    have hps : p + q = s := by dsimp [p, q, s]; omega
    have hu1_bd : p * nu ≤ s * (u.x1 * u.x1) := by
      have e1 : p * nu = p * (u.x1 * u.x1) + p * ru := by rw [hnu_eq]; grind
      have e2 : s * (u.x1 * u.x1) = p * (u.x1 * u.x1) + q * (u.x1 * u.x1) := by rw [← hps]; grind
      omega
    have hv1_bd : p * nv ≤ s * (v.x1 * v.x1) := by
      have e1 : p * nv = p * (v.x1 * v.x1) + p * rv := by rw [hnv_eq]; grind
      have e2 : s * (v.x1 * v.x1) = p * (v.x1 * v.x1) + q * (v.x1 * v.x1) := by rw [← hps]; grind
      omega
    have hru_bd : s * ru ≤ q * nu := by
      have e1 : s * ru = p * ru + q * ru := by rw [← hps]; grind
      have e2 : q * nu = q * (u.x1 * u.x1) + q * ru := by rw [hnu_eq]; grind
      omega
    have hrv_bd : s * rv ≤ q * nv := by
      have e1 : s * rv = p * rv + q * rv := by rw [← hps]; grind
      have e2 : q * nv = q * (v.x1 * v.x1) + q * rv := by rw [hnv_eq]; grind
      omega
    let A : Int := s * (if 0 ≤ u.x1 * v.x1 then u.x1 * v.x1 else -(u.x1 * v.x1))
    let B : Int := s * (if 0 ≤ u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3
                        then u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3
                        else -(u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3))
    have hA2 : p * p * (nu * nv) ≤ A * A := by
      have hm := Int.mul_le_mul hu1_bd hv1_bd (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (by omega) (sq_nonneg_k u.x1))
      have hAA : A * A = s * s * ((u.x1 * v.x1) * (u.x1 * v.x1)) := by
        dsimp [A]
        calc _ = s * s * ((if 0 ≤ u.x1 * v.x1 then u.x1 * v.x1 else -(u.x1 * v.x1)) *
                          (if 0 ≤ u.x1 * v.x1 then u.x1 * v.x1 else -(u.x1 * v.x1))) := by grind
          _ = s * s * ((u.x1 * v.x1) * (u.x1 * v.x1)) := by rw [iabs_sq_k]
      grind
    have hB2 : B * B ≤ q * q * (nu * nv) := by
      have hcs := cauchy_schwarz_3_k u.x0 u.x2 u.x3 v.x0 v.x2 v.x3
      have hm := Int.mul_le_mul hru_bd hrv_bd
        (Int.mul_nonneg (by omega) (by have := sq_nonneg_k v.x0; have := sq_nonneg_k v.x2; have := sq_nonneg_k v.x3; dsimp [rv]; omega))
        (Int.mul_nonneg (by omega) (by omega))
      have hBB : B * B = s * s * ((u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3)) := by
        dsimp [B]
        calc _ = s * s * ((if 0 ≤ u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3 then u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3)) *
                          (if 0 ≤ u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3 then u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3))) := by grind
          _ = s * s * ((u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3)) := by rw [iabs_sq_k]
      have hcs_s := Int.mul_le_mul_of_nonneg_left hcs (sq_nonneg_k s)
      grind
    have hsub := sub_sq_ratio_le p q (nu * nv) A B hp_pos hq_pos hqp
      (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _)) hA2 hB2
    have hAB_nn : 0 ≤ A - B := by
      have hpB_sq : (p * B) * (p * B) ≤ (q * A) * (q * A) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hB2 (sq_nonneg_k p)
        have h2 := Int.mul_le_mul_of_nonneg_left hA2 (sq_nonneg_k q)
        grind
      have hle := sq_le_imp_le_k (p * B) (q * A)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _)))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _))) hpB_sq
      have : q * A ≤ p * A := Int.mul_le_mul_of_nonneg_right (by omega)
        (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
      have := nonneg_of_mul_nonneg_pos_k p (A - B) hp_pos (by grind)
      exact this
    have htri : A - B ≤ s * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) := by
      have hd : dot4 u v = u.x1 * v.x1 + (u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3) := by
        unfold dot4; omega
      have hsub_i := iabs_sub_le_add (u.x1 * v.x1) (u.x0 * v.x0 + u.x2 * v.x2 + u.x3 * v.x3)
      rw [← hd] at hsub_i
      have hm := Int.mul_le_mul_of_nonneg_left hsub_i (by omega : 0 ≤ s)
      dsimp [A, B]; grind
    have hsq := Int.mul_le_mul htri htri hAB_nn
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
    have hd_sq : (s * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) *
        (s * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) = s * s * (dot4 u v * dot4 u v) := by
      calc _ = s * s * ((if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) *
                        (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) := by grind
        _ = s * s * (dot4 u v * dot4 u v) := by rw [iabs_sq_k]
    rw [hd_sq] at hsq
    have hbase : (m3 - l2) * (m3 - l2) * (nu * nv) ≤ s * s * (dot4 u v * dot4 u v) := by
      have : p - q = m3 - l2 := by dsimp [p, q]; omega
      rw [this] at hsub; omega
    have hl2_le : l2 * l2 ≤ (l1 + m3) * (l1 + m3) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h1 := Int.mul_le_mul_of_nonneg_left hbase (sq_nonneg_k l2)
    have h2 := Int.mul_le_mul_of_nonneg_right hl2_le
      (Int.mul_nonneg (sq_nonneg_k s) (sq_nonneg_k (dot4 u v)))
    grind
  · have hv_cap : ¬(p * rv < q * (v.x1 * v.x1)) := by
      intro hvc
      unfold asymPolarOctant9 at hSame
      have huc' : ¬((m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1)) := hu_cap
      have hvc' : (m3 + l2) * (v.x0 * v.x0 + v.x2 * v.x2 + v.x3 * v.x3) < 2 * l2 * (v.x1 * v.x1) := hvc
      rw [ite_eq_right huc', ite_eq_left hvc'] at hSame
      change 1 + octant3 _ = (0 : Nat) at hSame; omega
    have hu0_bd : l2 * (m3 - l2) * nu ≤ s * (l1 + m3) * (u.x0 * u.x0) := by
      have hid : s * (l1 + m3) * (u.x0 * u.x0) - l2 * (m3 - l2) * nu =
          s * (m4 - m3) * (u.x3 * u.x3) + p * (p * ru - q * (u.x1 * u.x1)) := by
        dsimp [s, p, q, nu, ru]; unfold dot4; grind
      have ht1 : 0 ≤ s * (m4 - m3) * (u.x3 * u.x3) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_k u.x3)
      have ht2 : 0 ≤ p * (p * ru - q * (u.x1 * u.x1)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hv0_bd : l2 * (m3 - l2) * nv ≤ s * (l1 + m3) * (v.x0 * v.x0) := by
      have hid : s * (l1 + m3) * (v.x0 * v.x0) - l2 * (m3 - l2) * nv =
          s * (m4 - m3) * (v.x3 * v.x3) + p * (p * rv - q * (v.x1 * v.x1)) := by
        dsimp [s, p, q, nv, rv]; unfold dot4; grind
      have ht1 : 0 ≤ s * (m4 - m3) * (v.x3 * v.x3) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_k v.x3)
      have ht2 : 0 ≤ p * (p * rv - q * (v.x1 * v.x1)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hu0_ne : u.x0 ≠ 0 := by
      intro hz; rw [hz] at hu0_bd
      have : 0 < l2 * (m3 - l2) * nu := Int.mul_pos (Int.mul_pos hl2 (by omega)) hu_pos
      omega
    have hv0_ne : v.x0 ≠ 0 := by
      intro hz; rw [hz] at hv0_bd
      have : 0 < l2 * (m3 - l2) * nv := Int.mul_pos (Int.mul_pos hl2 (by omega)) hv_pos
      omega
    let w := if 0 < u.x0 then u else neg4 u
    let z := if 0 < v.x0 then v else neg4 v
    have hw0_pos : 0 < w.x0 := by
      dsimp [w]; by_cases h : 0 < u.x0
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; unfold neg4; dsimp; omega
    have hz0_pos : 0 < z.x0 := by
      dsimp [z]; by_cases h : 0 < v.x0
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; unfold neg4; dsimp; omega
    have hoct_eq : octant3 ⟨w.x1, w.x2, w.x3, 0⟩ = octant3 ⟨z.x1, z.x2, z.x3, 0⟩ := by
      unfold asymPolarOctant9 at hSame
      have huc' : ¬((m3 + l2) * (u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3) < 2 * l2 * (u.x1 * u.x1)) := hu_cap
      have hvc' : ¬((m3 + l2) * (v.x0 * v.x0 + v.x2 * v.x2 + v.x3 * v.x3) < 2 * l2 * (v.x1 * v.x1)) := hv_cap
      rw [ite_eq_right huc', ite_eq_right hvc'] at hSame
      have heq_w : (if 0 < u.x0 then u else if u.x0 < 0 then neg4 u else if firstNonzeroPos4 u then u else neg4 u) = w := by
        dsimp [w]; by_cases h : 0 < u.x0
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega : u.x0 < 0)]
      have heq_z : (if 0 < v.x0 then v else if v.x0 < 0 then neg4 v else if firstNonzeroPos4 v then v else neg4 v) = z := by
        dsimp [z]; by_cases h : 0 < v.x0
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega : v.x0 < 0)]
      rw [heq_w, heq_z] at hSame
      change 1 + octant3 ⟨w.x1, w.x2, w.x3, 0⟩ = 1 + octant3 ⟨z.x1, z.x2, z.x3, 0⟩ at hSame
      omega
    have h123_nn : 0 ≤ w.x1 * z.x1 + w.x2 * z.x2 + w.x3 * z.x3 := by
      let a1 : Nat := if 0 ≤ w.x1 then 1 else 0
      let a2 : Nat := if 0 ≤ w.x2 then 1 else 0
      let a3 : Nat := if 0 ≤ w.x3 then 1 else 0
      let b1 : Nat := if 0 ≤ z.x1 then 1 else 0
      let b2 : Nat := if 0 ≤ z.x2 then 1 else 0
      let b3 : Nat := if 0 ≤ z.x3 then 1 else 0
      have hoct_lin : a1 + 2 * a2 + 4 * a3 = b1 + 2 * b2 + 4 * b3 := by
        unfold octant3 at hoct_eq; dsimp only at hoct_eq
        have h2w : (if 0 ≤ w.x2 then (2 : Nat) else 0) = 2 * a2 := by dsimp [a2]; split <;> rfl
        have h3w : (if 0 ≤ w.x3 then (4 : Nat) else 0) = 4 * a3 := by dsimp [a3]; split <;> rfl
        have h2z : (if 0 ≤ z.x2 then (2 : Nat) else 0) = 2 * b2 := by dsimp [b2]; split <;> rfl
        have h3z : (if 0 ≤ z.x3 then (4 : Nat) else 0) = 4 * b3 := by dsimp [b3]; split <;> rfl
        rw [h2w, h3w, h2z, h3z] at hoct_eq
        omega
      have ha1 : a1 ≤ 1 := by dsimp [a1]; split <;> omega
      have ha2 : a2 ≤ 1 := by dsimp [a2]; split <;> omega
      have ha3 : a3 ≤ 1 := by dsimp [a3]; split <;> omega
      have hb1 : b1 ≤ 1 := by dsimp [b1]; split <;> omega
      have hb2 : b2 ≤ 1 := by dsimp [b2]; split <;> omega
      have hb3 : b3 ≤ 1 := by dsimp [b3]; split <;> omega
      have e1 : a1 = b1 := by omega
      have e2 : a2 = b2 := by omega
      have e3 : a3 = b3 := by omega
      have p1 : 0 ≤ w.x1 * z.x1 := by
        dsimp [a1, b1] at e1
        by_cases h1 : 0 ≤ w.x1 <;> by_cases h2 : 0 ≤ z.x1
        · exact Int.mul_nonneg h1 h2
        · rw [ite_eq_left h1, ite_eq_right h2] at e1; omega
        · rw [ite_eq_right h1, ite_eq_left h2] at e1; omega
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have p2 : 0 ≤ w.x2 * z.x2 := by
        dsimp [a2, b2] at e2
        by_cases h1 : 0 ≤ w.x2 <;> by_cases h2 : 0 ≤ z.x2
        · exact Int.mul_nonneg h1 h2
        · rw [ite_eq_left h1, ite_eq_right h2] at e2; omega
        · rw [ite_eq_right h1, ite_eq_left h2] at e2; omega
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have p3 : 0 ≤ w.x3 * z.x3 := by
        dsimp [a3, b3] at e3
        by_cases h1 : 0 ≤ w.x3 <;> by_cases h2 : 0 ≤ z.x3
        · exact Int.mul_nonneg h1 h2
        · rw [ite_eq_left h1, ite_eq_right h2] at e3; omega
        · rw [ite_eq_right h1, ite_eq_left h2] at e3; omega
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      omega
    have hwz_ge : w.x0 * z.x0 ≤ dot4 w z := by unfold dot4; omega
    have h0sq_le : (u.x0 * u.x0) * (v.x0 * v.x0) ≤ dot4 u v * dot4 u v := by
      have hw0_eq : w.x0 * w.x0 = u.x0 * u.x0 := by dsimp [w]; split; rfl; unfold neg4; grind
      have hz0_eq : z.x0 * z.x0 = v.x0 * v.x0 := by dsimp [z]; split; rfl; unfold neg4; grind
      have hdsq_eq : dot4 w z * dot4 w z = dot4 u v * dot4 u v := by
        dsimp [w, z]; split <;> split
        · rfl
        · rw [dot4_neg_right_k]; grind
        · rw [dot4_neg_left_k]; grind
        · rw [dot4_neg_neg_k]
      have hsq := Int.mul_le_mul hwz_ge hwz_ge (Int.mul_nonneg (by omega) (by omega))
        (by have := Int.mul_pos hw0_pos hz0_pos; omega)
      rw [hdsq_eq] at hsq
      have : (w.x0 * z.x0) * (w.x0 * z.x0) = (w.x0 * w.x0) * (z.x0 * z.x0) := by grind
      rw [this, hw0_eq, hz0_eq] at hsq; exact hsq
    have hm := Int.mul_le_mul hu0_bd hv0_bd
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_k u.x0))
    have hfin := Int.mul_le_mul_of_nonneg_left h0sq_le (sq_nonneg_k (s * (l1 + m3)))
    grind

-- ===========================================================================
-- 5. High-skew 8-part 45-deg barrier & pure-Int root-free 120-deg 3-sectors
-- ===========================================================================

def sector45_4 (x2 x3 : Int) : Nat :=
  if 0 < x2 && x3 < x2 then 0
  else if 0 < x2 then 1
  else if -x2 < x3 then 2
  else 3

def highSkew45Sector8 (u : Vec4Z) : Nat :=
  if u.x2 == 0 && u.x3 == 0 then 0
  else
    let w := if upperHalf2 u.x2 u.x3 then u else neg4 u
    2 * sector45_4 w.x2 w.x3 + (if 0 ≤ w.x1 then 0 else 1)

def rootFree120Sector3 (p : Vec2Z) : Nat :=
  if 0 < p.x && p.y * p.y ≤ 3 * (p.x * p.x) then 0
  else if 0 ≤ p.y then 1
  else 2

private theorem sector45_4_lt_four (x2 x3 : Int) : sector45_4 x2 x3 < 4 := by
  unfold sector45_4; split <;> (try split) <;> (try split) <;> omega

private theorem highSkew45Sector8_lt_eight (u : Vec4Z) : highSkew45Sector8 u < 8 := by
  unfold highSkew45Sector8
  by_cases hz : (u.x2 == 0 && u.x3 == 0) = true
  · rw [ite_eq_left hz]; omega
  · rw [ite_eq_right hz]
    have h := sector45_4_lt_four (if upperHalf2 u.x2 u.x3 then u else neg4 u).x2
      (if upperHalf2 u.x2 u.x3 then u else neg4 u).x3
    dsimp only
    by_cases h1 : 0 ≤ (if upperHalf2 u.x2 u.x3 then u else neg4 u).x1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]; omega

private theorem highSkew45Sector8_neg (u : Vec4Z) :
    highSkew45Sector8 (neg4 u) = highSkew45Sector8 u := by
  unfold highSkew45Sector8
  by_cases hz : u.x2 = 0 ∧ u.x3 = 0
  · rcases hz with ⟨h2, h3⟩
    have hu_z : (u.x2 == 0 && u.x3 == 0) = true := by simp [h2, h3]
    have hn_z : ((neg4 u).x2 == 0 && (neg4 u).x3 == 0) = true := by
      unfold neg4; dsimp; simp [h2, h3]
    simp only [hu_z, hn_z, ↓reduceIte]
  · have hu_z : (u.x2 == 0 && u.x3 == 0) = false := by
      by_cases h2 : u.x2 = 0
      · simp [h2, show u.x3 ≠ 0 from fun h => hz ⟨h2, h⟩]
      · simp [h2]
    have hn_z : ((neg4 u).x2 == 0 && (neg4 u).x3 == 0) = false := by
      unfold neg4; dsimp
      by_cases h2 : u.x2 = 0
      · simp [h2, show -u.x3 ≠ 0 by have := fun h => hz ⟨h2, h⟩; omega]
      · simp [show -u.x2 ≠ 0 by omega]
    have hnu := upperHalf2_neg_k u.x2 u.x3 hz
    have hnn := neg4_neg4_k u
    simp only [hn_z, hu_z, Bool.false_eq_true, ↓reduceIte]
    have hneg_x : (neg4 u).x2 = -u.x2 ∧ (neg4 u).x3 = -u.x3 := by unfold neg4; exact ⟨rfl, rfl⟩
    rw [hneg_x.1, hneg_x.2]
    by_cases hu : upperHalf2 u.x2 u.x3 = true
    · have hn : upperHalf2 (-u.x2) (-u.x3) = false := by rw [hnu, hu]; rfl
      simp only [hu, hn, Bool.false_eq_true, ↓reduceIte, hnn]
    · have huf : upperHalf2 u.x2 u.x3 = false := by cases hv : upperHalf2 u.x2 u.x3 <;> simp_all
      have hn : upperHalf2 (-u.x2) (-u.x3) = true := by rw [hnu, huf]; rfl
      simp only [huf, hn, Bool.false_eq_true, ↓reduceIte]

private theorem sector45_cos_bound (a b c d : Int)
    (h1 : upperHalf2 a b = true) (h2 : upperHalf2 c d = true)
    (hSame : sector45_4 a b = sector45_4 c d) :
    0 < a * c + b * d ∧
    (a * a + b * b) * (c * c + d * d) ≤ 2 * ((a * c + b * d) * (a * c + b * d)) := by
  have hb_ge : 0 ≤ b := by
    unfold upperHalf2 at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; omega
  have hd_ge : 0 ≤ d := by
    unfold upperHalf2 at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2; omega
  have h1nz : a ≠ 0 ∨ b ≠ 0 := by
    unfold upperHalf2 at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; omega
  have h2nz : c ≠ 0 ∨ d ≠ 0 := by
    unfold upperHalf2 at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2; omega
  have pos_45 : ∀ x y z w : Int, 0 < x → 0 ≤ y → y ≤ x → 0 < z → 0 ≤ w → w ≤ z →
      0 < x * z + y * w ∧
      (x * x + y * y) * (z * z + w * w) ≤ 2 * ((x * z + y * w) * (x * z + y * w)) := by
    intro x y z w hx hy hyx hz hw hwz
    refine ⟨by have := Int.mul_pos hx hz; have := Int.mul_nonneg hy hw; omega, ?_⟩
    have hid : 2 * ((x * z + y * w) * (x * z + y * w)) - (x * x + y * y) * (z * z + w * w) =
        (x * x - y * y) * (z * z - w * w) + 4 * (x * y) * (z * w) := by grind
    have t1 : 0 ≤ (x * x - y * y) * (z * z - w * w) :=
      Int.mul_nonneg (by have := Int.mul_le_mul hyx hyx hy (by omega); omega)
        (by have := Int.mul_le_mul hwz hwz hw (by omega); omega)
    have t2 : 0 ≤ 4 * (x * y) * (z * w) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hy))
        (Int.mul_nonneg (by omega) hw)
    omega
  unfold sector45_4 at hSame
  by_cases ha0 : 0 < a ∧ b < a
  · have hb0 : (decide (0 < a) && decide (b < a)) = true := by simp [ha0.1, ha0.2]
    by_cases hc0 : 0 < c ∧ d < c
    · exact pos_45 a b c d ha0.1 hb_ge (by omega) hc0.1 hd_ge (by omega)
    · have hd0 : (decide (0 < c) && decide (d < c)) = false := by
        by_cases h : 0 < c
        · simp [h, show ¬(d < c) by omega]
        · simp [h]
      simp only [hb0, hd0, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> (try split at hSame) <;> omega
  · have hb0 : (decide (0 < a) && decide (b < a)) = false := by
      by_cases h : 0 < a
      · simp [h, show ¬(b < a) by omega]
      · simp [h]
    by_cases hc0 : 0 < c ∧ d < c
    · have hd0 : (decide (0 < c) && decide (d < c)) = true := by simp [hc0.1, hc0.2]
      simp only [hb0, hd0, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> (try split at hSame) <;> omega
    · have hd0 : (decide (0 < c) && decide (d < c)) = false := by
        by_cases h : 0 < c
        · simp [h, show ¬(d < c) by omega]
        · simp [h]
      simp only [hb0, hd0, Bool.false_eq_true, ↓reduceIte] at hSame
      by_cases ha1 : 0 < a
      · by_cases hc1 : 0 < c
        · have hab : a ≤ b := by omega
          have hcd : c ≤ d := by omega
          have h := pos_45 b a d c (by omega) (by omega) hab (by omega) (by omega) hcd
          have e1 : b * d + a * c = a * c + b * d := by grind
          have e2 : b * b + a * a = a * a + b * b := by grind
          have e3 : d * d + c * c = c * c + d * d := by grind
          rw [e1, e2, e3] at h; exact h
        · simp only [ha1, hc1, ↓reduceIte] at hSame
          split at hSame <;> omega
      · by_cases hc1 : 0 < c
        · simp only [ha1, hc1, ↓reduceIte] at hSame
          split at hSame <;> omega
        · simp only [ha1, hc1, ↓reduceIte] at hSame
          by_cases ha2 : -a < b
          · by_cases hc2 : -c < d
            · have h := pos_45 b (-a) d (-c) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega)
              have e1 : b * d + (-a) * (-c) = a * c + b * d := by grind
              have e2 : b * b + (-a) * (-a) = a * a + b * b := by grind
              have e3 : d * d + (-c) * (-c) = c * c + d * d := by grind
              rw [e1, e2, e3] at h; exact h
            · simp only [ha2, hc2, ↓reduceIte] at hSame; omega
          · by_cases hc2 : -c < d
            · simp only [ha2, hc2, ↓reduceIte] at hSame; omega
            · have hbp : 0 < -a := by
                rcases Int.lt_or_eq_of_le (by omega : a ≤ 0) with h | h
                · omega
                · subst h
                  have : b = 0 := by omega
                  omega
              have hdp : 0 < -c := by
                rcases Int.lt_or_eq_of_le (by omega : c ≤ 0) with h | h
                · omega
                · subst h
                  have : d = 0 := by omega
                  omega
              have h := pos_45 (-a) b (-c) d hbp hb_ge (by omega) hdp hd_ge (by omega)
              have e1 : (-a) * (-c) + b * d = a * c + b * d := by grind
              have e2 : (-a) * (-a) + b * b = a * a + b * b := by grind
              have e3 : (-c) * (-c) + d * d = c * c + d * d := by grind
              rw [e1, e2, e3] at h; exact h

private theorem rootFree120Sector3_lt_three (p : Vec2Z) : rootFree120Sector3 p < 3 := by
  unfold rootFree120Sector3; split <;> (try split) <;> omega

private theorem rootFree120_cos_bound (p q : Vec2Z)
    (hSame : rootFree120Sector3 p = rootFree120Sector3 q) :
    0 ≤ dot2 p q ∨ 4 * (dot2 p q * dot2 p q) ≤ norm2 p * norm2 q := by
  rcases Int.le_total 0 (dot2 p q) with hpos | hneg
  · exact Or.inl hpos
  · right
    unfold rootFree120Sector3 at hSame
    by_cases hp0 : 0 < p.x ∧ p.y * p.y ≤ 3 * (p.x * p.x)
    · have hp0b : (decide (0 < p.x) && decide (p.y * p.y ≤ 3 * (p.x * p.x))) = true := by
        simp [hp0.1, hp0.2]
      by_cases hq0 : 0 < q.x ∧ q.y * q.y ≤ 3 * (q.x * q.x)
      · have hbd_neg : p.y * q.y < 0 := by unfold dot2 at hneg; have := Int.mul_pos hp0.1 hq0.1; omega
        let y1 : Int := if 0 ≤ p.y then p.y else -p.y
        let y2 : Int := if 0 ≤ q.y then q.y else -q.y
        have hy1 : 0 ≤ y1 := iabs_nonneg_k p.y
        have hy2 : 0 ≤ y2 := iabs_nonneg_k q.y
        have hy1_sq : y1 * y1 = p.y * p.y := iabs_sq_k p.y
        have hy2_sq : y2 * y2 = q.y * q.y := iabs_sq_k q.y
        have hpyqy : y1 * y2 = -(p.y * q.y) := by
          dsimp [y1, y2]; rw [iabs_mul_k, ite_eq_right (by omega : ¬(0 ≤ p.y * q.y))]
        have hgt : p.x * q.x ≤ y1 * y2 := by unfold dot2 at hneg; omega
        have h9_sq : (y1 * y2) * (y1 * y2) ≤ (3 * (p.x * q.x)) * (3 * (p.x * q.x)) := by
          have hm := Int.mul_le_mul (by omega : y1 * y1 ≤ 3 * (p.x * p.x))
            (by omega : y2 * y2 ≤ 3 * (q.x * q.x)) (sq_nonneg_k y2)
            (Int.mul_nonneg (by omega) (sq_nonneg_k p.x))
          grind
        have hle3 : y1 * y2 ≤ 3 * (p.x * q.x) :=
          sq_le_imp_le_k (y1 * y2) (3 * (p.x * q.x)) (Int.mul_nonneg hy1 hy2)
            (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) h9_sq
        have h1 : 0 ≤ 3 * (3 * (p.x * q.x) - y1 * y2) * (y1 * y2 - p.x * q.x) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have h2 : 0 ≤ (p.x * y2 - q.x * y1) * (p.x * y2 - q.x * y1) := sq_nonneg_k _
        have h3 : 0 ≤ 2 * (p.x * q.x) * (3 * (p.x * q.x) - y1 * y2) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
        have hid : (p.x * p.x + y1 * y1) * (q.x * q.x + y2 * y2) -
            4 * ((y1 * y2 - p.x * q.x) * (y1 * y2 - p.x * q.x)) =
            3 * (3 * (p.x * q.x) - y1 * y2) * (y1 * y2 - p.x * q.x) +
            (p.x * y2 - q.x * y1) * (p.x * y2 - q.x * y1) +
            2 * (p.x * q.x) * (3 * (p.x * q.x) - y1 * y2) := by grind
        have hdsq : (y1 * y2 - p.x * q.x) * (y1 * y2 - p.x * q.x) = dot2 p q * dot2 p q := by
          unfold dot2; rw [hpyqy]; grind
        unfold norm2; rw [← hy1_sq, ← hy2_sq, ← hdsq]; omega
      · have hq0b : (decide (0 < q.x) && decide (q.y * q.y ≤ 3 * (q.x * q.x))) = false := by
          by_cases h : 0 < q.x
          · simp [h, show ¬(q.y * q.y ≤ 3 * (q.x * q.x)) by omega]
          · simp [h]
        simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
        split at hSame <;> omega
    · have hp0b : (decide (0 < p.x) && decide (p.y * p.y ≤ 3 * (p.x * p.x))) = false := by
        by_cases h : 0 < p.x
        · simp [h, show ¬(p.y * p.y ≤ 3 * (p.x * p.x)) by omega]
        · simp [h]
      by_cases hq0 : 0 < q.x ∧ q.y * q.y ≤ 3 * (q.x * q.x)
      · have hq0b : (decide (0 < q.x) && decide (q.y * q.y ≤ 3 * (q.x * q.x))) = true := by
          simp [hq0.1, hq0.2]
        simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
        split at hSame <;> omega
      · have hq0b : (decide (0 < q.x) && decide (q.y * q.y ≤ 3 * (q.x * q.x))) = false := by
          by_cases h : 0 < q.x
          · simp [h, show ¬(q.y * q.y ≤ 3 * (q.x * q.x)) by omega]
          · simp [h]
        simp only [hp0b, hq0b, Bool.false_eq_true, ↓reduceIte] at hSame
        have sector12_aux : ∀ a b c d : Int, 0 ≤ b → 0 ≤ d →
            ¬(0 < a ∧ b * b ≤ 3 * (a * a)) → ¬(0 < c ∧ d * d ≤ 3 * (c * c)) →
            a * c + b * d ≤ 0 →
            4 * ((a * c + b * d) * (a * c + b * d)) ≤ (a * a + b * b) * (c * c + d * d) := by
          intro a b c d hb hd ha_not hc_not hdot
          have hbd_nn : 0 ≤ b * d := Int.mul_nonneg hb hd
          have hac_le : a * c ≤ -(b * d) := by omega
          by_cases ha_pos : 0 < a
          · have hba : 3 * (a * a) < b * b := by omega
            have hcn : c ≤ 0 := by
              rcases Int.le_total c 0 with h | h
              · exact h
              · rcases Int.lt_or_eq_of_le h with hcp | hc0
                · have : 0 < a * c := Int.mul_pos ha_pos hcp; omega
                · omega
            let x2 : Int := -c
            have hx2 : 0 ≤ x2 := by dsimp [x2]; omega
            have hax_ge : b * d ≤ a * x2 := by dsimp [x2]; grind
            have ht1 : 0 ≤ (b * b - 3 * (a * a)) * (x2 * x2) :=
              Int.mul_nonneg (by omega) (sq_nonneg_k x2)
            have ht2 : 0 ≤ d * (a * a * d + 8 * b * (a * x2) - 3 * b * b * d) := by
              have hax_b : 3 * b * b * d ≤ 8 * b * (a * x2) := by
                have := Int.mul_le_mul_of_nonneg_left hax_ge (Int.mul_nonneg (show (0 : Int) ≤ 8 by omega) hb)
                have : 0 ≤ 5 * (b * b) * d := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_k b)) hd
                grind
              exact Int.mul_nonneg hd (by have := Int.mul_nonneg (sq_nonneg_k a) hd; omega)
            have hid : (a * a + b * b) * (x2 * x2 + d * d) -
                4 * ((a * x2 - b * d) * (a * x2 - b * d)) =
                (b * b - 3 * (a * a)) * (x2 * x2) +
                d * (a * a * d + 8 * b * (a * x2) - 3 * b * b * d) := by grind
            have hdsq : (a * x2 - b * d) * (a * x2 - b * d) = (a * c + b * d) * (a * c + b * d) := by
              dsimp [x2]; grind
            have hcsq : x2 * x2 = c * c := by dsimp [x2]; grind
            rw [hcsq] at ht1
            rw [hdsq, hcsq] at hid
            have hnn : 0 ≤ (a * a + b * b) * (c * c + d * d) -
                4 * ((a * c + b * d) * (a * c + b * d)) := by rw [hid]; omega
            omega
          · by_cases hc_pos : 0 < c
            · have hdc : 3 * (c * c) < d * d := by omega
              let x1 : Int := -a
              have hx1 : 0 ≤ x1 := by dsimp [x1]; omega
              have hcx_ge : b * d ≤ c * x1 := by dsimp [x1]; grind
              have ht1 : 0 ≤ (d * d - 3 * (c * c)) * (x1 * x1) :=
                Int.mul_nonneg (by omega) (sq_nonneg_k x1)
              have ht2 : 0 ≤ b * (c * c * b + 8 * d * (c * x1) - 3 * d * d * b) := by
                have hcx_d : 3 * d * d * b ≤ 8 * d * (c * x1) := by
                  have := Int.mul_le_mul_of_nonneg_left hcx_ge (Int.mul_nonneg (by omega : (0 : Int) ≤ 8) hd)
                  have : 0 ≤ 5 * (d * d) * b := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_k d)) hb
                  grind
                exact Int.mul_nonneg hb (by have := Int.mul_nonneg (sq_nonneg_k c) hb; omega)
              have hid : (c * c + d * d) * (x1 * x1 + b * b) -
                  4 * ((c * x1 - b * d) * (c * x1 - b * d)) =
                  (d * d - 3 * (c * c)) * (x1 * x1) +
                  b * (c * c * b + 8 * d * (c * x1) - 3 * d * d * b) := by grind
              have hdsq : (c * x1 - b * d) * (c * x1 - b * d) = (a * c + b * d) * (a * c + b * d) := by
                dsimp [x1]; grind
              have hasq : x1 * x1 = a * a := by dsimp [x1]; grind
              rw [hdsq, hasq] at hid; grind
            · have : 0 ≤ a * c := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
              have : a * c + b * d = 0 := by omega
              rw [this]
              exact Int.mul_nonneg
                (by have := sq_nonneg_k a; have := sq_nonneg_k b; omega)
                (by have := sq_nonneg_k c; have := sq_nonneg_k d; omega)
        by_cases hpy : 0 ≤ p.y
        · by_cases hqy : 0 ≤ q.y
          · exact sector12_aux p.x p.y q.x q.y hpy hqy hp0 hq0 hneg
          · simp only [hpy, hqy, ↓reduceIte] at hSame; omega
        · by_cases hqy : 0 ≤ q.y
          · simp only [hpy, hqy, ↓reduceIte] at hSame; omega
          · have h := sector12_aux p.x (-p.y) q.x (-q.y) (by omega) (by omega)
              (by intro ⟨hx, hy⟩; exact hp0 ⟨hx, by grind⟩)
              (by intro ⟨hx, hy⟩; exact hq0 ⟨hx, by grind⟩)
              (by unfold dot2 at hneg; grind)
            unfold dot2 norm2 at *; grind

theorem asymmetric_2_2_0_high_skew_and_root_free_120_sectors
    (l1 l2 m3 m4 : Int) (u v : Vec4Z) (p q : Vec2Z) :
    highSkew45Sector8 u < 8 ∧
    highSkew45Sector8 (neg4 u) = highSkew45Sector8 u ∧
    rootFree120Sector3 p < 3 ∧
    (rootFree120Sector3 p = rootFree120Sector3 q →
      0 ≤ dot2 p q ∨ 4 * (dot2 p q * dot2 p q) ≤ norm2 p * norm2 q) ∧
    ((0 < l1 ∧ 0 < l2 ∧ l2 ≤ l1 ∧ 0 < m3 ∧ m3 ≤ m4 ∧ 2 * (m4 * m4) < l1 * l1 ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      l1 * (u.x0 * u.x0) + l2 * (u.x1 * u.x1) = m3 * (u.x2 * u.x2) + m4 * (u.x3 * u.x3) ∧
      l1 * (v.x0 * v.x0) + l2 * (v.x1 * v.x1) = m3 * (v.x2 * v.x2) + m4 * (v.x3 * v.x3) ∧
      highSkew45Sector8 u = highSkew45Sector8 v) →
      (l2 * l2) * ((l1 * l1 - 2 * (m4 * m4)) * (l1 * l1 - 2 * (m4 * m4))) *
        (dot4 u u * dot4 v v) ≤
      16 * ((l1 * l1) * (l1 * l1)) * ((l2 + m4) * (l2 + m4)) *
        (dot4 u v * dot4 u v)) := by
  refine ⟨highSkew45Sector8_lt_eight u, highSkew45Sector8_neg u,
          rootFree120Sector3_lt_three p, rootFree120_cos_bound p q, ?_⟩
  intro ⟨hl1, hl2, _, hm3, hm3m4, hskew, hu_pos, hv_pos, hu_eq, hv_eq, hSame⟩
  let Bu := u.x2 * u.x2 + u.x3 * u.x3
  let Bv := v.x2 * v.x2 + v.x3 * v.x3
  have hBu_pos : 0 < Bu := by
    by_cases hz : Bu = 0
    · have h2 : u.x2 * u.x2 = 0 := by have := sq_nonneg_k u.x2; have := sq_nonneg_k u.x3; dsimp [Bu] at hz; omega
      have h3 : u.x3 * u.x3 = 0 := by have := sq_nonneg_k u.x2; have := sq_nonneg_k u.x3; dsimp [Bu] at hz; omega
      rw [h2, h3] at hu_eq
      have h0 : u.x0 * u.x0 = 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ l1) (sq_nonneg_k u.x0)
        have := Int.mul_nonneg (by omega : 0 ≤ l2) (sq_nonneg_k u.x1)
        by_cases h : u.x0 * u.x0 = 0
        · exact h
        · have := Int.mul_pos hl1 (by have := sq_nonneg_k u.x0; omega : 0 < u.x0 * u.x0); omega
      have h1 : u.x1 * u.x1 = 0 := by
        have h0n : 0 ≤ l1 * (u.x0 * u.x0) := Int.mul_nonneg (by omega) (sq_nonneg_k u.x0)
        by_cases h : u.x1 * u.x1 = 0
        · exact h
        · have := Int.mul_pos hl2 (by have := sq_nonneg_k u.x1; omega : 0 < u.x1 * u.x1); omega
      unfold dot4 at hu_pos; omega
    · have := sq_nonneg_k u.x2; have := sq_nonneg_k u.x3; dsimp [Bu] at *; omega
  have hBv_pos : 0 < Bv := by
    by_cases hz : Bv = 0
    · have h2 : v.x2 * v.x2 = 0 := by have := sq_nonneg_k v.x2; have := sq_nonneg_k v.x3; dsimp [Bv] at hz; omega
      have h3 : v.x3 * v.x3 = 0 := by have := sq_nonneg_k v.x2; have := sq_nonneg_k v.x3; dsimp [Bv] at hz; omega
      rw [h2, h3] at hv_eq
      have h0 : v.x0 * v.x0 = 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ l2) (sq_nonneg_k v.x1)
        by_cases h : v.x0 * v.x0 = 0
        · exact h
        · have := Int.mul_pos hl1 (by have := sq_nonneg_k v.x0; omega : 0 < v.x0 * v.x0); omega
      have h1 : v.x1 * v.x1 = 0 := by
        have h0n : 0 ≤ l1 * (v.x0 * v.x0) := Int.mul_nonneg (by omega) (sq_nonneg_k v.x0)
        by_cases h : v.x1 * v.x1 = 0
        · exact h
        · have := Int.mul_pos hl2 (by have := sq_nonneg_k v.x1; omega : 0 < v.x1 * v.x1); omega
      unfold dot4 at hv_pos; omega
    · have := sq_nonneg_k v.x2; have := sq_nonneg_k v.x3; dsimp [Bv] at *; omega
  have hu_nz : ¬(u.x2 = 0 ∧ u.x3 = 0) := by intro ⟨h2, h3⟩; dsimp [Bu] at hBu_pos; rw [h2, h3] at hBu_pos; omega
  have hv_nz : ¬(v.x2 = 0 ∧ v.x3 = 0) := by intro ⟨h2, h3⟩; dsimp [Bv] at hBv_pos; rw [h2, h3] at hBv_pos; omega
  have hu_zf : (u.x2 == 0 && u.x3 == 0) = false := by
    by_cases h2 : u.x2 = 0
    · simp [h2, show u.x3 ≠ 0 from fun h => hu_nz ⟨h2, h⟩]
    · simp [h2]
  have hv_zf : (v.x2 == 0 && v.x3 == 0) = false := by
    by_cases h2 : v.x2 = 0
    · simp [h2, show v.x3 ≠ 0 from fun h => hv_nz ⟨h2, h⟩]
    · simp [h2]
  let w := if upperHalf2 u.x2 u.x3 then u else neg4 u
  let z := if upperHalf2 v.x2 v.x3 then v else neg4 v
  have hw_u : upperHalf2 w.x2 w.x3 = true := by
    dsimp [w]; by_cases h : upperHalf2 u.x2 u.x3 = true
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; unfold neg4; dsimp; rw [upperHalf2_neg_k u.x2 u.x3 hu_nz]
      cases hh : upperHalf2 u.x2 u.x3 <;> simp_all
  have hz_u : upperHalf2 z.x2 z.x3 = true := by
    dsimp [z]; by_cases h : upperHalf2 v.x2 v.x3 = true
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; unfold neg4; dsimp; rw [upperHalf2_neg_k v.x2 v.x3 hv_nz]
      cases hh : upperHalf2 v.x2 v.x3 <;> simp_all
  have hpair_eq : sector45_4 w.x2 w.x3 = sector45_4 z.x2 z.x3 ∧
      (if 0 ≤ w.x1 then (0 : Nat) else 1) = (if 0 ≤ z.x1 then 0 else 1) := by
    unfold highSkew45Sector8 at hSame
    simp only [hu_zf, hv_zf, Bool.false_eq_true, ↓reduceIte] at hSame
    change 2 * sector45_4 w.x2 w.x3 + (if 0 ≤ w.x1 then 0 else 1) =
           2 * sector45_4 z.x2 z.x3 + (if 0 ≤ z.x1 then 0 else 1) at hSame
    have bw : (if 0 ≤ w.x1 then (0 : Nat) else 1) < 2 := by split <;> omega
    have bz : (if 0 ≤ z.x1 then (0 : Nat) else 1) < 2 := by split <;> omega
    constructor <;> omega
  have h1_nn : 0 ≤ w.x1 * z.x1 := abs_prod_nonneg_k w.x1 z.x1 hpair_eq.2
  have hcos := sector45_cos_bound w.x2 w.x3 z.x2 z.x3 hw_u hz_u hpair_eq.1
  have hBu_w : w.x2 * w.x2 + w.x3 * w.x3 = Bu := by
    dsimp [w, Bu]; split
    · rfl
    · unfold neg4; grind
  have hBv_z : z.x2 * z.x2 + z.x3 * z.x3 = Bv := by
    dsimp [z, Bv]; split
    · rfl
    · unfold neg4; grind
  have hu0_bd : l1 * (w.x0 * w.x0) ≤ m4 * Bu := by
    have : l1 * (w.x0 * w.x0) + l2 * (w.x1 * w.x1) = m3 * (w.x2 * w.x2) + m4 * (w.x3 * w.x3) := by
      dsimp [w]; split
      · exact hu_eq
      · unfold neg4; grind
    have := Int.mul_nonneg (by omega : 0 ≤ l2) (sq_nonneg_k w.x1)
    have := Int.mul_le_mul_of_nonneg_right hm3m4 (sq_nonneg_k w.x2)
    rw [← hBu_w]; grind
  have hv0_bd : l1 * (z.x0 * z.x0) ≤ m4 * Bv := by
    have : l1 * (z.x0 * z.x0) + l2 * (z.x1 * z.x1) = m3 * (z.x2 * z.x2) + m4 * (z.x3 * z.x3) := by
      dsimp [z]; split
      · exact hv_eq
      · unfold neg4; grind
    have := Int.mul_nonneg (by omega : 0 ≤ l2) (sq_nonneg_k z.x1)
    have := Int.mul_le_mul_of_nonneg_right hm3m4 (sq_nonneg_k z.x2)
    rw [← hBv_z]; grind
  let P : Int := w.x2 * z.x2 + w.x3 * z.x3
  let Q : Int := if 0 ≤ w.x0 * z.x0 then w.x0 * z.x0 else -(w.x0 * z.x0)
  have hP_pos : 0 < P := hcos.1
  have hQ_nn : 0 ≤ Q := iabs_nonneg_k _
  have hP2_lo : Bu * Bv ≤ 2 * (P * P) := by rw [← hBu_w, ← hBv_z]; exact hcos.2
  have hP2_hi : P * P ≤ Bu * Bv := by rw [← hBu_w, ← hBv_z]; exact cauchy_schwarz_2_k w.x2 w.x3 z.x2 z.x3
  have hQ2_hi : (l1 * l1) * (Q * Q) ≤ (m4 * m4) * (Bu * Bv) := by
    have hm := Int.mul_le_mul hu0_bd hv0_bd
      (Int.mul_nonneg (by omega) (sq_nonneg_k z.x0))
      (Int.mul_nonneg (by omega) (by omega))
    have hQQ : Q * Q = (w.x0 * w.x0) * (z.x0 * z.x0) := by dsimp [Q]; rw [iabs_sq_k]; grind
    rw [hQQ]; grind
  have hQ_lt_P : Q < P := by
    have h1 : 2 * ((l1 * l1) * (Q * Q)) ≤ 2 * ((m4 * m4) * (Bu * Bv)) :=
      Int.mul_le_mul_of_nonneg_left hQ2_hi (by omega)
    have h2 : 2 * ((m4 * m4) * (Bu * Bv)) < (l1 * l1) * (Bu * Bv) := by
      have := Int.mul_lt_mul_of_pos_right hskew (Int.mul_pos hBu_pos hBv_pos); grind
    have h3 : (l1 * l1) * (Bu * Bv) ≤ 2 * ((l1 * l1) * (P * P)) := by
      have := Int.mul_le_mul_of_nonneg_left hP2_lo (sq_nonneg_k l1); grind
    have hlt : 0 < 2 * (l1 * l1) * (P * P - Q * Q) := by grind
    have := pos_of_mul_pos_pos_k (2 * (l1 * l1)) (P * P - Q * Q)
      (Int.mul_pos (by omega) (Int.mul_pos hl1 hl1)) hlt
    exact sq_lt_imp_lt_k Q P hQ_nn (by omega) (by omega)
  have hgap_lin : (l1 * l1 - 2 * (m4 * m4)) * (Bu * Bv) ≤ 4 * (l1 * l1) * P * (P - Q) := by
    have hdiff : (l1 * l1 - 2 * (m4 * m4)) * (Bu * Bv) ≤ 2 * (l1 * l1) * (P * P - Q * Q) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hP2_lo (sq_nonneg_k l1)
      have h2 := Int.mul_le_mul_of_nonneg_left hQ2_hi (by omega : (0 : Int) ≤ 2)
      grind
    have hfac : 2 * (l1 * l1) * (P * P - Q * Q) = 2 * (l1 * l1) * (P + Q) * (P - Q) := by grind
    have hPQ : P + Q ≤ 2 * P := by omega
    have hstep := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left hPQ (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (sq_nonneg_k l1)))
      (by omega : 0 ≤ P - Q)
    grind
  have hgap_sq : ((l1 * l1 - 2 * (m4 * m4)) * (l1 * l1 - 2 * (m4 * m4))) * (Bu * Bv) ≤
      16 * ((l1 * l1) * (l1 * l1)) * ((P - Q) * (P - Q)) := by
    have hsq := Int.mul_le_mul hgap_lin hgap_lin
      (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_k l1)) (by omega)) (by omega))
    have hP_le : 16 * ((l1 * l1) * (l1 * l1)) * (P * P) * ((P - Q) * (P - Q)) ≤
        16 * ((l1 * l1) * (l1 * l1)) * (Bu * Bv) * ((P - Q) * (P - Q)) :=
      Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hP2_hi (Int.mul_nonneg (by omega) (sq_nonneg_k (l1 * l1))))
        (sq_nonneg_k (P - Q))
    have hcomb : (Bu * Bv) * ((l1 * l1 - 2 * (m4 * m4)) * (l1 * l1 - 2 * (m4 * m4)) * (Bu * Bv)) ≤
        (Bu * Bv) * (16 * ((l1 * l1) * (l1 * l1)) * ((P - Q) * (P - Q))) := by grind
    have := nonneg_of_mul_nonneg_pos_k (Bu * Bv)
      (16 * ((l1 * l1) * (l1 * l1)) * ((P - Q) * (P - Q)) -
       (l1 * l1 - 2 * (m4 * m4)) * (l1 * l1 - 2 * (m4 * m4)) * (Bu * Bv))
      (Int.mul_pos hBu_pos hBv_pos) (by grind)
    omega
  have hPQ_le_dot : P - Q ≤ dot4 w z := by
    have hdot_w : dot4 w z = w.x0 * z.x0 + w.x1 * z.x1 + P := by unfold dot4; dsimp [P]; omega
    have hq_ge : -Q ≤ w.x0 * z.x0 := by dsimp [Q]; split <;> omega
    omega
  have hdot_sq : (P - Q) * (P - Q) ≤ dot4 u v * dot4 u v := by
    have hdsq_eq : dot4 w z * dot4 w z = dot4 u v * dot4 u v := by
      dsimp [w, z]; split <;> split
      · rfl
      · rw [dot4_neg_right_k]; grind
      · rw [dot4_neg_left_k]; grind
      · rw [dot4_neg_neg_k]
    rw [← hdsq_eq]
    exact Int.mul_le_mul hPQ_le_dot hPQ_le_dot (by omega) (by omega)
  have hnu_bd : l2 * dot4 u u ≤ (l2 + m4) * Bu := by
    have h1 : l2 * (u.x0 * u.x0 + u.x1 * u.x1) ≤ m4 * Bu := by
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : l2 ≤ l1) (sq_nonneg_k u.x0)
      have h3 := Int.mul_le_mul_of_nonneg_right hm3m4 (sq_nonneg_k u.x2)
      dsimp [Bu]; grind
    unfold dot4; dsimp [Bu] at h1 ⊢; grind
  have hnv_bd : l2 * dot4 v v ≤ (l2 + m4) * Bv := by
    have h1 : l2 * (v.x0 * v.x0 + v.x1 * v.x1) ≤ m4 * Bv := by
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : l2 ≤ l1) (sq_nonneg_k v.x0)
      have h3 := Int.mul_le_mul_of_nonneg_right hm3m4 (sq_nonneg_k v.x2)
      dsimp [Bv]; grind
    unfold dot4; dsimp [Bv] at h1 ⊢; grind
  have hprod_bd : (l2 * l2) * (dot4 u u * dot4 v v) ≤ ((l2 + m4) * (l2 + m4)) * (Bu * Bv) := by
    have hm := Int.mul_le_mul hnu_bd hnv_bd
      (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
    grind
  have s1 := Int.mul_le_mul_of_nonneg_left hprod_bd (sq_nonneg_k (l1 * l1 - 2 * (m4 * m4)))
  have s2 := Int.mul_le_mul_of_nonneg_left hgap_sq (sq_nonneg_k (l2 + m4))
  have s3 := Int.mul_le_mul_of_nonneg_left hdot_sq
    (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (sq_nonneg_k (l1 * l1))) (sq_nonneg_k (l2 + m4)))
  grind

-- ===========================================================================
-- 6. Harmonized kappa >= 29/10 hexagonal 8-cover with (u1, u4, u2, u3) lift
-- ===========================================================================

def firstPos1423 (u : Vec4Z) : Bool :=
  if u.x0 != 0 then decide (0 < u.x0)
  else if u.x3 != 0 then decide (0 < u.x3)
  else if u.x1 != 0 then decide (0 < u.x1)
  else if u.x2 != 0 then decide (0 < u.x2)
  else false

def tilde1423 (u : Vec4Z) : Vec4Z :=
  if firstPos1423 u then u else neg4 u

private theorem firstPos1423_neg (u : Vec4Z) (hnz : u ≠ ⟨0, 0, 0, 0⟩) :
    firstPos1423 (neg4 u) = !(firstPos1423 u) := by
  cases u with | mk x0 x1 x2 x3 =>
  unfold firstPos1423 neg4
  dsimp only
  by_cases h0 : x0 = 0
  · subst h0
    by_cases h3 : x3 = 0
    · subst h3
      by_cases h1 : x1 = 0
      · subst h1
        have h2 : x2 ≠ 0 := fun h => hnz (by subst h; rfl)
        have hb := bne_zero_neg x2 h2
        rw [hb.1, hb.2]
        by_cases h2p : 0 < x2
        · rw [decide_eq_true h2p, decide_eq_false (show ¬(0 < -x2) by omega)]; rfl
        · rw [decide_eq_false h2p, decide_eq_true (show 0 < -x2 by omega)]; rfl
      · have hb := bne_zero_neg x1 h1
        rw [hb.1, hb.2]
        by_cases h1p : 0 < x1
        · rw [decide_eq_true h1p, decide_eq_false (show ¬(0 < -x1) by omega)]; rfl
        · rw [decide_eq_false h1p, decide_eq_true (show 0 < -x1 by omega)]; rfl
    · have hb := bne_zero_neg x3 h3
      rw [hb.1, hb.2]
      by_cases h3p : 0 < x3
      · rw [decide_eq_true h3p, decide_eq_false (show ¬(0 < -x3) by omega)]; rfl
      · rw [decide_eq_false h3p, decide_eq_true (show 0 < -x3 by omega)]; rfl
  · have hb := bne_zero_neg x0 h0
    rw [hb.1, hb.2]
    by_cases h0p : 0 < x0
    · rw [decide_eq_true h0p, decide_eq_false (show ¬(0 < -x0) by omega)]; rfl
    · rw [decide_eq_false h0p, decide_eq_true (show 0 < -x0 by omega)]; rfl

private theorem tilde1423_neg (u : Vec4Z) : tilde1423 (neg4 u) = tilde1423 u := by
  by_cases hz : u = ⟨0, 0, 0, 0⟩
  · subst hz; decide
  · unfold tilde1423
    rw [firstPos1423_neg u hz, neg4_neg4_k u]
    cases firstPos1423 u <;> rfl

private theorem tilde1423_x0_nonneg (u : Vec4Z) : 0 ≤ (tilde1423 u).x0 := by
  unfold tilde1423
  by_cases h0 : u.x0 = 0
  · split
    · omega
    · unfold neg4; dsimp only; omega
  · have hb : (u.x0 != 0) = true := bne_iff_ne.mpr h0
    unfold firstPos1423
    rw [hb, ite_eq_left rfl]
    by_cases h0p : 0 < u.x0
    · rw [ite_eq_left (decide_eq_true h0p)]; omega
    · rw [ite_eq_right (by rw [decide_eq_false h0p]; decide)]; unfold neg4; dsimp only; omega

private theorem tilde1423_x0_pos_of_ne (u : Vec4Z) (hx0 : u.x0 ≠ 0) :
    0 < (tilde1423 u).x0 ∧ (0 < (tilde1423 u).x3 ↔ 0 < u.x0 * u.x3) := by
  have hb : (u.x0 != 0) = true := bne_iff_ne.mpr hx0
  unfold tilde1423 firstPos1423
  rw [hb, ite_eq_left rfl]
  by_cases h0p : 0 < u.x0
  · rw [ite_eq_left (decide_eq_true h0p)]
    refine ⟨h0p, ⟨fun h3 => Int.mul_pos h0p h3, fun hm => ?_⟩⟩
    rcases Int.le_total u.x3 0 with hle | hge
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ u.x0) hle; omega
    · rcases Int.lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · rw [← heq] at hm; simp at hm
  · rw [ite_eq_right (by rw [decide_eq_false h0p]; decide)]
    unfold neg4; dsimp only
    have h0n : u.x0 < 0 := by omega
    refine ⟨by omega, ⟨fun h3 => Int.mul_pos_of_neg_of_neg h0n (by omega), fun hm => ?_⟩⟩
    rcases Int.le_total 0 u.x3 with hge | hle
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : u.x0 ≤ 0) hge; omega
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · omega
      · rw [heq] at hm; simp at hm

private theorem tilde1423_norm (u : Vec4Z) : dot4 (tilde1423 u) (tilde1423 u) = dot4 u u := by
  unfold tilde1423; split
  · rfl
  · exact dot4_neg_neg_k u u

private theorem tilde1423_dot_sq (u v : Vec4Z) :
    dot4 (tilde1423 u) (tilde1423 v) * dot4 (tilde1423 u) (tilde1423 v) =
    dot4 u v * dot4 u v := by
  unfold tilde1423; split <;> split
  · rfl
  · rw [dot4_neg_right_k]; grind
  · rw [dot4_neg_left_k]; grind
  · rw [dot4_neg_neg_k]

def z3Harmonized8Color (u : Vec4Z) : Nat :=
  let tu := tilde1423 u
  if 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3) then
    if 0 < tu.x3 then 6 else 7
  else if upperHalf2 tu.x1 tu.x2 then
    rootFree60Sector3 tu.x1 tu.x2
  else
    3 + rootFree60Sector3 (-tu.x1) (-tu.x2)

private theorem z3Harmonized8Color_lt_eight (u : Vec4Z) : z3Harmonized8Color u < 8 := by
  unfold z3Harmonized8Color
  dsimp only
  split
  · split <;> omega
  · split
    · have := rootFree60Sector3_lt_three (tilde1423 u).x1 (tilde1423 u).x2; omega
    · have := rootFree60Sector3_lt_three (-(tilde1423 u).x1) (-(tilde1423 u).x2); omega

private theorem z3Harmonized8Color_neg (u : Vec4Z) :
    z3Harmonized8Color (neg4 u) = z3Harmonized8Color u := by
  unfold z3Harmonized8Color
  have hn : dot4 (neg4 u) (neg4 u) = dot4 u u := dot4_neg_neg_k u u
  have hs : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x3 * u.x3 := by unfold neg4; grind
  rw [tilde1423_neg u, hn, hs]

private theorem z3_pole_single_bound_29_10 (p q : Int) (hq : 0 < q) (hpq : 29 * q ≤ 10 * p)
    (u : Vec4Z)
    (hu_eq : p * (u.x3 * u.x3 - u.x0 * u.x0) = q * (u.x1 * u.x1 - u.x2 * u.x2))
    (hu_pos : 0 < dot4 u u)
    (hu_cap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)) :
    302 * dot4 u u < 1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) := by
  let nu := dot4 u u
  let su := u.x0 * u.x0 + u.x3 * u.x3
  let ru := u.x1 * u.x1 + u.x2 * u.x2
  let du := u.x3 * u.x3 - u.x0 * u.x0
  have hnu_eq : nu = su + ru := by dsimp [nu, su, ru]; unfold dot4; omega
  have hru_nn : 0 ≤ ru := by have := sq_nonneg_k u.x1; have := sq_nonneg_k u.x2; dsimp [ru]; omega
  have hdu_bd : -10 * ru ≤ 29 * du ∧ 29 * du ≤ 10 * ru := by
    have hp_pos : 0 < p := by omega
    have h1 : p * (10 * ru - 29 * du) = (10 * p - 29 * q) * ru + 58 * q * (u.x2 * u.x2) := by
      dsimp [ru, du]; grind
    have h2 : p * (10 * ru + 29 * du) = (10 * p - 29 * q) * ru + 58 * q * (u.x1 * u.x1) := by
      dsimp [ru, du]; grind
    have h1_nn : 0 ≤ (10 * p - 29 * q) * ru + 58 * q * (u.x2 * u.x2) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hru_nn)
        (Int.mul_nonneg (by omega) (sq_nonneg_k u.x2))
    have h2_nn : 0 ≤ (10 * p - 29 * q) * ru + 58 * q * (u.x1 * u.x1) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hru_nn)
        (Int.mul_nonneg (by omega) (sq_nonneg_k u.x1))
    have ha := nonneg_of_mul_nonneg_pos_k p (10 * ru - 29 * du) hp_pos (by rw [h1]; exact h1_nn)
    have hb := nonneg_of_mul_nonneg_pos_k p (10 * ru + 29 * du) hp_pos (by rw [h2]; exact h2_nn)
    omega
  have hdu_sq : 841 * (du * du) ≤ 100 * (ru * ru) := by
    by_cases h0 : 0 ≤ 29 * du
    · have := Int.mul_le_mul hdu_bd.2 hdu_bd.2 h0 (by omega); grind
    · have := Int.mul_le_mul (by omega : -(29 * du) ≤ 10 * ru)
        (by omega : -(29 * du) ≤ 10 * ru) (by omega) (by omega); grind
  have h4u03 : 841 * (su * su) - 100 * (ru * ru) ≤ 3364 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by
    have hid : 4 * ((u.x0 * u.x3) * (u.x0 * u.x3)) = su * su - du * du := by dsimp [su, du]; grind
    omega
  let e : Int := 21 * su - 11 * nu
  have he_pos : 0 < e := by dsimp [e]; omega
  have hpoly : 441 * (841 * (su * su) - 100 * (ru * ru)) =
      91761 * (nu * nu) + 20502 * nu * e + 741 * (e * e) := by
    have hsu_r : 21 * su = 11 * nu + e := by dsimp [e]; omega
    have h1 : 441 * (841 * (su * su) - 100 * (ru * ru)) =
        741 * ((21 * su) * (21 * su)) + 200 * (21 * nu) * (21 * su) - 100 * (21 * nu) * (21 * nu) := by
      have : ru = nu - su := by omega
      rw [this]; grind
    rw [h1, hsu_r]; grind
  have hsq_strict : (302 * nu) * (302 * nu) <
      (1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
      (1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h4u03 (by omega : (0 : Int) ≤ 441)
    have hr : (1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
        (1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) =
        441 * (3364 * ((u.x0 * u.x3) * (u.x0 * u.x3))) := by
      calc _ = 1483524 * ((if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
                          (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) := by grind
        _ = 1483524 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by rw [iabs_sq_k]
        _ = 441 * (3364 * ((u.x0 * u.x3) * (u.x0 * u.x3))) := by grind
    have hp1 : 0 < 20502 * nu * e := Int.mul_pos (Int.mul_pos (by omega) hu_pos) he_pos
    have hn2 : 0 ≤ 741 * (e * e) := Int.mul_nonneg (by omega) (sq_nonneg_k e)
    have hn3 : 0 ≤ 557 * (nu * nu) := Int.mul_nonneg (by omega) (sq_nonneg_k nu)
    have hl : (302 * nu) * (302 * nu) = 91204 * (nu * nu) := by grind
    omega
  exact sq_lt_imp_lt_k (302 * nu) _ (Int.mul_nonneg (by omega) (by omega))
    (Int.mul_nonneg (by omega) (iabs_nonneg_k _)) hsq_strict

private theorem z3_belt_side_bounds_29_10 (p q : Int) (hq : 0 < q) (hpq : 29 * q ≤ 10 * p)
    (w : Vec4Z)
    (hw_eq : p * (w.x3 * w.x3 - w.x0 * w.x0) = q * (w.x1 * w.x1 - w.x2 * w.x2))
    (hw_belt : 21 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w) :
    29 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ 10 * (w.x1 * w.x1 + w.x2 * w.x2) ∧
    580 * (w.x3 * w.x3) ≤ 419 * (w.x1 * w.x1 + w.x2 * w.x2) := by
  let ru := w.x1 * w.x1 + w.x2 * w.x2
  have hru_nn : 0 ≤ ru := by have := sq_nonneg_k w.x1; have := sq_nonneg_k w.x2; dsimp [ru]; omega
  have hsu_bd : 10 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * ru := by
    unfold dot4 at hw_belt; dsimp [ru]; omega
  have hp_pos : 0 < p := by omega
  have hdiff_ru : 29 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ 10 * ru := by
    have h1 : p * (10 * ru - 29 * (w.x3 * w.x3 - w.x0 * w.x0)) =
        (10 * p - 29 * q) * ru + 58 * q * (w.x2 * w.x2) := by dsimp [ru]; grind
    have h1_nn : 0 ≤ (10 * p - 29 * q) * ru + 58 * q * (w.x2 * w.x2) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hru_nn)
        (Int.mul_nonneg (by omega) (sq_nonneg_k w.x2))
    have ha := nonneg_of_mul_nonneg_pos_k p _ hp_pos (by rw [h1]; exact h1_nn)
    omega
  exact ⟨hdiff_ru, by omega⟩

private theorem z3_belt_mid_neg_bound_29_10 (p q : Int) (hq : 0 < q) (hpq : 29 * q ≤ 10 * p)
    (w : Vec4Z)
    (hw_eq : p * (w.x3 * w.x3 - w.x0 * w.x0) = q * (w.x1 * w.x1 - w.x2 * w.x2))
    (hw_mid : 3 * (w.x1 * w.x1) ≤ w.x2 * w.x2) :
    w.x3 * w.x3 ≤ w.x0 * w.x0 := by
  have hsub : p * (w.x0 * w.x0 - w.x3 * w.x3) = q * (w.x2 * w.x2 - w.x1 * w.x1) := by grind
  have h12 : w.x1 * w.x1 ≤ w.x2 * w.x2 := by have := sq_nonneg_k w.x1; omega
  have := nonneg_of_mul_nonneg_pos_k p (w.x0 * w.x0 - w.x3 * w.x3) (by omega)
    (by rw [hsub]; exact Int.mul_nonneg (by omega) (by omega))
  omega

private theorem z3_belt_key_lemma_29_10 (Ku Kv a b c d : Int)
    (hKu : 0 < Ku) (hKv : 0 < Kv)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hBA : 29 * (b * b - a * a) ≤ 10 * Ku) (hDC : 29 * (d * d - c * c) ≤ 10 * Kv)
    (hBbd : 580 * (b * b) ≤ 419 * Ku) (hDbd : 580 * (d * d) ≤ 419 * Kv)
    (hpos : a * c ≤ b * d) :
    1682 * ((b * d - a * c) * (b * d - a * c)) ≤ 419 * (Ku * Kv) := by
  let M : Int := Ku * Kv
  have hM_pos : 0 < M := Int.mul_pos hKu hKv
  by_cases hBsmall : 29 * (b * b) ≤ 10 * Ku
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd); grind
    have hm := Int.mul_le_mul hBsmall hDbd (Int.mul_nonneg (by omega) (sq_nonneg_k d)) (by omega)
    have : 10 * (1682 * ((b * b) * (d * d))) = (29 * (b * b)) * (580 * (d * d)) := by grind
    have : (10 * Ku) * (419 * Kv) = 10 * (419 * M) := by dsimp [M]; grind
    have := nonneg_of_mul_nonneg_pos_k 10
      (419 * M - 1682 * ((b * d - a * c) * (b * d - a * c))) (by omega) (by omega)
    omega
  by_cases hDsmall : 29 * (d * d) ≤ 10 * Kv
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd); grind
    have hm := Int.mul_le_mul hBbd hDsmall (Int.mul_nonneg (by omega) (sq_nonneg_k d)) (by omega)
    have : 10 * (1682 * ((b * b) * (d * d))) = (580 * (b * b)) * (29 * (d * d)) := by grind
    have : (419 * Ku) * (10 * Kv) = 10 * (419 * M) := by dsimp [M]; grind
    have := nonneg_of_mul_nonneg_pos_k 10
      (419 * M - 1682 * ((b * d - a * c) * (b * d - a * c))) (by omega) (by omega)
    omega
  let tu : Int := 580 * (b * b) - 200 * Ku
  let tv : Int := 580 * (d * d) - 200 * Kv
  let A0 : Int := Ku * tv
  let B0 : Int := Kv * tu
  let W : Int := tu * tv
  let qs : Int := 336400 * ((b * b) * (d * d))
  let ps : Int := 336400 * ((a * a) * (c * c))
  have htu_bds : 0 ≤ tu ∧ tu ≤ 219 * Ku := by dsimp [tu]; omega
  have htv_bds : 0 ≤ tv ∧ tv ≤ 219 * Kv := by dsimp [tv]; omega
  have hA0_bds : 0 ≤ A0 ∧ A0 ≤ 219 * M := by
    refine ⟨Int.mul_nonneg (by omega) htv_bds.1, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left htv_bds.2 (by omega : 0 ≤ Ku); dsimp [A0, M]; grind
  have hB0_bds : 0 ≤ B0 ∧ B0 ≤ 219 * M := by
    refine ⟨Int.mul_nonneg (by omega) htu_bds.1, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left htu_bds.2 (by omega : 0 ≤ Kv); dsimp [B0, M]; grind
  have hW_nn : 0 ≤ W := Int.mul_nonneg htu_bds.1 htv_bds.1
  have hW_le_ps : W ≤ ps := by
    have h1 : tu ≤ 580 * (a * a) := by dsimp [tu]; omega
    have h2 : tv ≤ 580 * (c * c) := by dsimp [tv]; omega
    have := Int.mul_le_mul h1 h2 htv_bds.1 (Int.mul_nonneg (by omega) (sq_nonneg_k a))
    dsimp [W, ps]; grind
  have hps_le_qs : ps ≤ qs := by
    have hsq : (a * c) * (a * c) ≤ (b * d) * (b * d) :=
      Int.mul_le_mul hpos hpos (Int.mul_nonneg ha hc) (Int.mul_nonneg hb hd)
    dsimp [ps, qs]; grind
  have hqs_eq : qs = 40000 * M + 200 * (A0 + B0) + W := by
    dsimp [qs, M, A0, B0, W, tu, tv]; grind
  have hMW_eq : M * W = A0 * B0 := by dsimp [M, W, A0, B0]; grind
  have hgoal_iff : qs + ps - 83800 * M ≤ 672800 * (a * b * c * d) →
      1682 * ((b * d - a * c) * (b * d - a * c)) ≤ 419 * M := by
    intro h
    have h200 : 200 * (419 * M - 1682 * ((b * d - a * c) * (b * d - a * c))) =
        672800 * (a * b * c * d) - (qs + ps - 83800 * M) := by dsimp [qs, ps]; grind
    have := nonneg_of_mul_nonneg_pos_k 200 _ (by omega) (by rw [h200]; omega)
    omega
  by_cases hX : qs + ps - 83800 * M ≤ 0
  · exact hgoal_iff (by
      have := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd; omega)
  · let Fbig (x : Int) : Int := 4 * qs * x - (qs + x - 83800 * M) * (qs + x - 83800 * M)
    have hF_qs : 0 ≤ Fbig qs := by
      have hid : Fbig qs = 83800 * M * (4 * qs - 83800 * M) := by dsimp [Fbig]; grind
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
    let x0 : Int := if 83800 * M ≤ qs + W then W else 83800 * M - qs
    have hx0_le_ps : x0 ≤ ps := by dsimp [x0]; split <;> omega
    have hF_x0 : 0 ≤ Fbig x0 := by
      dsimp [x0]
      by_cases hsum : 83800 * M ≤ qs + W
      · rw [ite_eq_left hsum]
        have hF_W_eq : Fbig W =
            400 * (100 * A0 * (219 * M - A0) + 100 * B0 * (219 * M - B0) +
                   419 * M * W + 219 * M * (100 * (A0 + B0) + W - 21900 * M)) := by
          dsimp [Fbig]
          rw [hqs_eq]
          have : A0 * B0 = M * W := hMW_eq.symm
          grind
        rw [hF_W_eq]
        have t1 : 0 ≤ 100 * A0 * (219 * M - A0) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hA0_bds.1) (by omega)
        have t2 : 0 ≤ 100 * B0 * (219 * M - B0) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) hB0_bds.1) (by omega)
        have t3 : 0 ≤ 419 * M * W :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hW_nn
        have t4 : 0 ≤ 219 * M * (100 * (A0 + B0) + W - 21900 * M) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        omega
      · rw [ite_eq_right hsum]
        have hid : Fbig (83800 * M - qs) = 4 * qs * (83800 * M - qs) := by dsimp [Fbig]; grind
        rw [hid]
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hF_ps : 0 ≤ Fbig ps := by
      have hconv : (qs - x0) * Fbig ps =
          (qs - ps) * Fbig x0 + (ps - x0) * Fbig qs + (qs - ps) * (ps - x0) * (qs - x0) := by
        dsimp [Fbig]; grind
      by_cases hqx : qs = x0
      · have : ps = qs := by omega
        rw [this]; exact hF_qs
      · have hrhs : 0 ≤ (qs - ps) * Fbig x0 + (ps - x0) * Fbig qs +
            (qs - ps) * (ps - x0) * (qs - x0) :=
          Int.add_nonneg
            (Int.add_nonneg (Int.mul_nonneg (by omega) hF_x0) (Int.mul_nonneg (by omega) hF_qs))
            (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        exact nonneg_of_mul_nonneg_pos_k (qs - x0) (Fbig ps) (by omega) (by omega)
    have h4qp : (qs + ps - 83800 * M) * (qs + ps - 83800 * M) ≤
        (672800 * (a * b * c * d)) * (672800 * (a * b * c * d)) := by
      have hqp_eq : (672800 * (a * b * c * d)) * (672800 * (a * b * c * d)) = 4 * qs * ps := by
        dsimp [qs, ps]; grind
      dsimp [Fbig] at hF_ps; omega
    have hle := sq_le_imp_le_k (qs + ps - 83800 * M) (672800 * (a * b * c * d)) (by omega)
      (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd)) h4qp
    exact hgoal_iff (by omega)

theorem harmonized_z3_kappa_29_10_full_circle_bounds (p q : Int) (u v : Vec4Z) :
    tilde1423 (neg4 u) = tilde1423 u ∧
    0 ≤ (tilde1423 u).x0 ∧
    z3Harmonized8Color u < 8 ∧
    z3Harmonized8Color (neg4 u) = z3Harmonized8Color u ∧
    ((0 < q ∧ 29 * q ≤ 10 * p ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      p * (u.x3 * u.x3 - u.x0 * u.x0) = q * (u.x1 * u.x1 - u.x2 * u.x2) ∧
      p * (v.x3 * v.x3 - v.x0 * v.x0) = q * (v.x1 * v.x1 - v.x2 * v.x2) ∧
      z3Harmonized8Color u = z3Harmonized8Color v) →
      if 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3) then
        16 * (dot4 u u * dot4 v v) < 41209 * (dot4 u v * dot4 u v)
      else
        dot4 u u * dot4 v v ≤ 5934096 * (dot4 u v * dot4 u v)) := by
  refine ⟨tilde1423_neg u, tilde1423_x0_nonneg u, z3Harmonized8Color_lt_eight u,
          z3Harmonized8Color_neg u, ?_⟩
  intro ⟨hq, hpq, hu_pos, hv_pos, hu_eq, hv_eq, hSame⟩
  let tu := tilde1423 u
  let tv := tilde1423 v
  have htu_n : dot4 tu tu = dot4 u u := tilde1423_norm u
  have htv_n : dot4 tv tv = dot4 v v := tilde1423_norm v
  have hdot_sq : dot4 tu tv * dot4 tu tv = dot4 u v * dot4 u v := tilde1423_dot_sq u v
  have htu_eq : p * (tu.x3 * tu.x3 - tu.x0 * tu.x0) = q * (tu.x1 * tu.x1 - tu.x2 * tu.x2) := by
    dsimp [tu]; unfold tilde1423; split
    · exact hu_eq
    · unfold neg4; grind
  have htv_eq : p * (tv.x3 * tv.x3 - tv.x0 * tv.x0) = q * (tv.x1 * tv.x1 - tv.x2 * tv.x2) := by
    dsimp [tv]; unfold tilde1423; split
    · exact hv_eq
    · unfold neg4; grind
  by_cases hu_cap : 11 * dot4 u u < 21 * (u.x0 * u.x0 + u.x3 * u.x3)
  · rw [ite_eq_left hu_cap]
    have hv_cap : 11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3) := by
      by_cases hvc : 11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3)
      · exact hvc
      · unfold z3Harmonized8Color at hSame
        rw [ite_eq_left hu_cap, ite_eq_right hvc] at hSame
        have hL : 6 ≤ (if 0 < (tilde1423 u).x3 then 6 else 7) := by split <;> omega
        have hR : (if upperHalf2 (tilde1423 v).x1 (tilde1423 v).x2 then
            rootFree60Sector3 (tilde1423 v).x1 (tilde1423 v).x2
            else 3 + rootFree60Sector3 (-(tilde1423 v).x1) (-(tilde1423 v).x2)) < 6 := by
          split
          · have := rootFree60Sector3_lt_three (tilde1423 v).x1 (tilde1423 v).x2; omega
          · have := rootFree60Sector3_lt_three (-(tilde1423 v).x1) (-(tilde1423 v).x2); omega
        omega
    have hu_b := z3_pole_single_bound_29_10 p q hq hpq u hu_eq hu_pos hu_cap
    have hv_b := z3_pole_single_bound_29_10 p q hq hpq v hv_eq hv_pos hv_cap
    have hu03_ne : u.x0 * u.x3 ≠ 0 := by
      intro hz; rw [hz] at hu_b; simp at hu_b; omega
    have hv03_ne : v.x0 * v.x3 ≠ 0 := by
      intro hz; rw [hz] at hv_b; simp at hv_b; omega
    have hu0_ne : u.x0 ≠ 0 := fun hz => hu03_ne (by simp [hz])
    have hv0_ne : v.x0 ≠ 0 := fun hz => hv03_ne (by simp [hz])
    have htu_s := tilde1423_x0_pos_of_ne u hu0_ne
    have htv_s := tilde1423_x0_pos_of_ne v hv0_ne
    have hsgn3 : (0 < tu.x3) ↔ (0 < tv.x3) := by
      unfold z3Harmonized8Color at hSame
      rw [ite_eq_left hu_cap, ite_eq_left hv_cap] at hSame
      change (if 0 < tu.x3 then 6 else 7) = (if 0 < tv.x3 then 6 else 7) at hSame
      by_cases h1 : 0 < tu.x3 <;> by_cases h2 : 0 < tv.x3 <;> simp_all <;> omega
    have hsgn : (if 0 ≤ u.x0 * u.x3 then (0 : Nat) else 1) =
        (if 0 ≤ v.x0 * v.x3 then 0 else 1) := by
      by_cases h1 : 0 < u.x0 * u.x3
      · have h2 : 0 < v.x0 * v.x3 := htv_s.2.mp (hsgn3.mp (htu_s.2.mpr h1))
        simp [show 0 ≤ u.x0 * u.x3 by omega, show 0 ≤ v.x0 * v.x3 by omega]
      · have h2 : ¬(0 < v.x0 * v.x3) := fun hp => h1 (htu_s.2.mp (hsgn3.mpr (htv_s.2.mpr hp)))
        simp [show ¬(0 ≤ u.x0 * u.x3) by omega, show ¬(0 ≤ v.x0 * v.x3) by omega]
    let A : Int := 609 * (if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3))
    let B : Int := 609 * (if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2))
    have hcross_nn : 0 ≤ (u.x0 * v.x0) * (u.x3 * v.x3) := by
      have : (u.x0 * v.x0) * (u.x3 * v.x3) = (u.x0 * u.x3) * (v.x0 * v.x3) := by grind
      rw [this]; exact abs_prod_nonneg_k _ _ hsgn
    have hA2 : 91204 * (dot4 u u * dot4 v v) < A * A := by
      have hm_u : 0 < (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) :=
        pos_of_mul_pos_pos_k 1218 _ (by omega)
          (by have := Int.mul_pos (show (0 : Int) < 302 by omega) hu_pos; omega)
      have hm_v : 0 < (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3)) :=
        pos_of_mul_pos_pos_k 1218 _ (by omega)
          (by have := Int.mul_pos (show (0 : Int) < 302 by omega) hv_pos; omega)
      have hm1 := Int.mul_lt_mul_of_pos_left hv_b (Int.mul_pos (show (0 : Int) < 302 by omega) hu_pos)
      have hm2 := Int.mul_lt_mul_of_pos_right hu_b (Int.mul_pos (show (0 : Int) < 1218 by omega) hm_v)
      have h1 : 91204 * (dot4 u u * dot4 v v) <
          (1218 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
          (1218 * (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3))) := by grind
      have hprod_eq : (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
          (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3)) =
          (u.x0 * v.x0) * (u.x3 * v.x3) := by
        rw [iabs_mul_k]
        have hnn : 0 ≤ (u.x0 * u.x3) * (v.x0 * v.x3) := by
          have : (u.x0 * u.x3) * (v.x0 * v.x3) = (u.x0 * v.x0) * (u.x3 * v.x3) := by grind
          omega
        rw [ite_eq_left hnn]; grind
      have hamgm : 4 * ((u.x0 * v.x0) * (u.x3 * v.x3)) ≤
          (u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3) := by
        have := sq_nonneg_k (u.x0 * v.x0 - u.x3 * v.x3); grind
      have hAA : A * A = 370881 * ((u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3)) := by
        dsimp [A]
        calc _ = 370881 * ((if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3)) *
                           (if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3))) := by grind
          _ = 370881 * ((u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3)) := by rw [iabs_sq_k]
      grind
    have hB2 : B * B ≤ 84100 * (dot4 u u * dot4 v v) := by
      have hru : 21 * (u.x1 * u.x1 + u.x2 * u.x2) ≤ 10 * dot4 u u := by unfold dot4 at hu_cap ⊢; omega
      have hrv : 21 * (v.x1 * v.x1 + v.x2 * v.x2) ≤ 10 * dot4 v v := by unfold dot4 at hv_cap ⊢; omega
      have hcs := cauchy_schwarz_2_k u.x1 u.x2 v.x1 v.x2
      have hm := Int.mul_le_mul hru hrv
        (Int.mul_nonneg (by omega) (by have := sq_nonneg_k v.x1; have := sq_nonneg_k v.x2; omega))
        (Int.mul_nonneg (by omega) (by omega))
      have hBB : B * B = 370881 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) := by
        dsimp [B]
        calc _ = 370881 * ((if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2)) *
                           (if 0 ≤ u.x1 * v.x1 + u.x2 * v.x2 then u.x1 * v.x1 + u.x2 * v.x2 else -(u.x1 * v.x1 + u.x2 * v.x2))) := by grind
          _ = 370881 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) := by rw [iabs_sq_k]
      have h9 := Int.mul_le_mul_of_nonneg_left hcs (by omega : (0 : Int) ≤ 441)
      have h10 : 441 * ((u.x1 * v.x1 + u.x2 * v.x2) * (u.x1 * v.x1 + u.x2 * v.x2)) ≤
          100 * (dot4 u u * dot4 v v) := by grind
      have h11 := Int.mul_le_mul_of_nonneg_left h10 (by omega : (0 : Int) ≤ 841)
      grind
    have hsub := sub_sq_ratio_lt 302 290 (dot4 u u * dot4 v v) A B
      (by omega) (by omega) (by omega) (Int.mul_pos hu_pos hv_pos)
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _)) hA2 hB2
    have htri : A - B ≤ 609 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) := by
      have hd : dot4 u v = (u.x0 * v.x0 + u.x3 * v.x3) + (u.x1 * v.x1 + u.x2 * v.x2) := by
        unfold dot4; omega
      dsimp [A, B]; split <;> split <;> split <;> omega
    have hAB_nn : 0 ≤ A - B := by
      have hpB_sq : (302 * B) * (302 * B) < (290 * A) * (290 * A) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hB2 (by omega : (0 : Int) ≤ 91204)
        have h2 := Int.mul_lt_mul_of_pos_left hA2 (by omega : (0 : Int) < 84100)
        grind
      have hlt := sq_lt_imp_lt_k (302 * B) (290 * A)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _)))
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (iabs_nonneg_k _))) hpB_sq
      have hA_nn : 0 ≤ A := Int.mul_nonneg (by omega) (iabs_nonneg_k _)
      omega
    have hsq_fin := Int.mul_le_mul htri htri hAB_nn
      (Int.mul_nonneg (by omega) (iabs_nonneg_k _))
    have hd_sq : (609 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) *
        (609 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) =
        370881 * (dot4 u v * dot4 u v) := by
      calc _ = 370881 * ((if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) *
                         (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) := by grind
        _ = 370881 * (dot4 u v * dot4 u v) := by rw [iabs_sq_k]
    rw [hd_sq] at hsq_fin
    have h9 : 9 * (16 * (dot4 u u * dot4 v v)) < 9 * (41209 * (dot4 u v * dot4 u v)) := by grind
    have := pos_of_mul_pos_pos_k 9
      (41209 * (dot4 u v * dot4 u v) - 16 * (dot4 u u * dot4 v v)) (by omega) (by omega)
    omega
  · rw [ite_eq_right hu_cap]
    have hv_cap : ¬(11 * dot4 v v < 21 * (v.x0 * v.x0 + v.x3 * v.x3)) := by
      intro hvc
      unfold z3Harmonized8Color at hSame
      rw [ite_eq_right hu_cap, ite_eq_left hvc] at hSame
      have hR : 6 ≤ (if 0 < (tilde1423 v).x3 then 6 else 7) := by split <;> omega
      have hL : (if upperHalf2 (tilde1423 u).x1 (tilde1423 u).x2 then
          rootFree60Sector3 (tilde1423 u).x1 (tilde1423 u).x2
          else 3 + rootFree60Sector3 (-(tilde1423 u).x1) (-(tilde1423 u).x2)) < 6 := by
        split
        · have := rootFree60Sector3_lt_three (tilde1423 u).x1 (tilde1423 u).x2; omega
        · have := rootFree60Sector3_lt_three (-(tilde1423 u).x1) (-(tilde1423 u).x2); omega
      omega
    have htu_belt : 21 * (tu.x0 * tu.x0 + tu.x3 * tu.x3) ≤ 11 * dot4 tu tu := by
      rw [htu_n]; dsimp [tu]; unfold tilde1423; split
      · omega
      · unfold neg4; grind
    have htv_belt : 21 * (tv.x0 * tv.x0 + tv.x3 * tv.x3) ≤ 11 * dot4 tv tv := by
      rw [htv_n]; dsimp [tv]; unfold tilde1423; split
      · omega
      · unfold neg4; grind
    let ru_n := tu.x1 * tu.x1 + tu.x2 * tu.x2
    let rv_n := tv.x1 * tv.x1 + tv.x2 * tv.x2
    have hru_lo : 10 * dot4 tu tu ≤ 21 * ru_n := by unfold dot4 at htu_belt ⊢; dsimp [ru_n]; omega
    have hrv_lo : 10 * dot4 tv tv ≤ 21 * rv_n := by unfold dot4 at htv_belt ⊢; dsimp [rv_n]; omega
    have hru_pos : 0 < ru_n := by rw [htu_n] at hru_lo; omega
    have hrv_pos : 0 < rv_n := by rw [htv_n] at hrv_lo; omega
    have htu_nz12 : ¬(tu.x1 = 0 ∧ tu.x2 = 0) := by
      intro ⟨h1, h2⟩; dsimp [ru_n] at hru_pos; rw [h1, h2] at hru_pos; omega
    have htv_nz12 : ¬(tv.x1 = 0 ∧ tv.x2 = 0) := by
      intro ⟨h1, h2⟩; dsimp [rv_n] at hrv_pos; rw [h1, h2] at hrv_pos; omega
    have h0_nn : 0 ≤ tu.x0 * tv.x0 :=
      Int.mul_nonneg (tilde1423_x0_nonneg u) (tilde1423_x0_nonneg v)
    have hcos_sec :
        0 < tu.x1 * tv.x1 + tu.x2 * tv.x2 ∧
        ru_n * rv_n ≤ 4 * ((tu.x1 * tv.x1 + tu.x2 * tv.x2) * (tu.x1 * tv.x1 + tu.x2 * tv.x2)) ∧
        rootFree60Sector3 (if upperHalf2 tu.x1 tu.x2 then tu.x1 else -tu.x1)
                          (if upperHalf2 tu.x1 tu.x2 then tu.x2 else -tu.x2) =
        rootFree60Sector3 (if upperHalf2 tv.x1 tv.x2 then tv.x1 else -tv.x1)
                          (if upperHalf2 tv.x1 tv.x2 then tv.x2 else -tv.x2) := by
      unfold z3Harmonized8Color at hSame
      rw [ite_eq_right hu_cap, ite_eq_right hv_cap] at hSame
      change (if upperHalf2 tu.x1 tu.x2 then rootFree60Sector3 tu.x1 tu.x2
              else 3 + rootFree60Sector3 (-tu.x1) (-tu.x2)) =
             (if upperHalf2 tv.x1 tv.x2 then rootFree60Sector3 tv.x1 tv.x2
              else 3 + rootFree60Sector3 (-tv.x1) (-tv.x2)) at hSame
      by_cases h1 : upperHalf2 tu.x1 tu.x2 = true
      · by_cases h2 : upperHalf2 tv.x1 tv.x2 = true
        · rw [ite_eq_left h1, ite_eq_left h2] at hSame
          have hb := rootFree60_cos_bound tu.x1 tu.x2 tv.x1 tv.x2 h1 h2 hSame
          refine ⟨hb.1, hb.2, ?_⟩
          simp [h1, h2, hSame]
        · have h2f : upperHalf2 tv.x1 tv.x2 = false := by cases hv : upperHalf2 tv.x1 tv.x2 <;> simp_all
          rw [ite_eq_left h1, ite_eq_right (by rw [h2f]; decide)] at hSame
          have := rootFree60Sector3_lt_three tu.x1 tu.x2; omega
      · have h1f : upperHalf2 tu.x1 tu.x2 = false := by cases hh : upperHalf2 tu.x1 tu.x2 <;> simp_all
        by_cases h2 : upperHalf2 tv.x1 tv.x2 = true
        · rw [ite_eq_right (by rw [h1f]; decide), ite_eq_left h2] at hSame
          have := rootFree60Sector3_lt_three tv.x1 tv.x2; omega
        · have h2f : upperHalf2 tv.x1 tv.x2 = false := by cases hv : upperHalf2 tv.x1 tv.x2 <;> simp_all
          rw [ite_eq_right (by rw [h1f]; decide), ite_eq_right (by rw [h2f]; decide)] at hSame
          have hsec : rootFree60Sector3 (-tu.x1) (-tu.x2) = rootFree60Sector3 (-tv.x1) (-tv.x2) := by omega
          have hu_n : upperHalf2 (-tu.x1) (-tu.x2) = true := by
            rw [upperHalf2_neg_k tu.x1 tu.x2 htu_nz12, h1f]; rfl
          have hv_n : upperHalf2 (-tv.x1) (-tv.x2) = true := by
            rw [upperHalf2_neg_k tv.x1 tv.x2 htv_nz12, h2f]; rfl
          have hb := rootFree60_cos_bound (-tu.x1) (-tu.x2) (-tv.x1) (-tv.x2) hu_n hv_n hsec
          have he1 : (-tu.x1) * (-tv.x1) + (-tu.x2) * (-tv.x2) = tu.x1 * tv.x1 + tu.x2 * tv.x2 := by grind
          have he2 : (-tu.x1) * (-tu.x1) + (-tu.x2) * (-tu.x2) = ru_n := by dsimp [ru_n]; grind
          have he3 : (-tv.x1) * (-tv.x1) + (-tv.x2) * (-tv.x2) = rv_n := by dsimp [rv_n]; grind
          rw [he1, he2, he3] at hb
          refine ⟨hb.1, hb.2, ?_⟩
          simp [h1f, h2f, hsec]
    let d12 := tu.x1 * tv.x1 + tu.x2 * tv.x2
    let d03 := tu.x0 * tv.x0 + tu.x3 * tv.x3
    have hdot_split : dot4 tu tv = d12 + d03 := by unfold dot4; dsimp [d12, d03]; omega
    have hMr_le : ru_n * rv_n ≤ 1345600 * (dot4 tu tv * dot4 tu tv) := by
      by_cases hd03_nn : 0 ≤ d03
      · have hge : d12 ≤ dot4 tu tv := by omega
        have hdsq := Int.mul_le_mul hge hge (by omega) (by omega)
        have h4 : ru_n * rv_n ≤ 4 * (d12 * d12) := hcos_sec.2.1
        have := sq_nonneg_k (dot4 tu tv)
        omega
      · have hd03_neg : d03 < 0 := by omega
        have hw3z3_neg : tu.x3 * tv.x3 < 0 := by dsimp [d03] at hd03_neg; omega
        have hmid_check : ¬(3 * (tu.x1 * tu.x1) ≤ tu.x2 * tu.x2 ∧ 3 * (tv.x1 * tv.x1) ≤ tv.x2 * tv.x2) := by
          intro ⟨h1, h2⟩
          have hw3 := z3_belt_mid_neg_bound_29_10 p q hq hpq tu htu_eq h1
          have hz3 := z3_belt_mid_neg_bound_29_10 p q hq hpq tv htv_eq h2
          have hm := Int.mul_le_mul hw3 hz3 (sq_nonneg_k tv.x3) (sq_nonneg_k tu.x0)
          have hsq : (tu.x3 * tv.x3) * (tu.x3 * tv.x3) ≤ (tu.x0 * tv.x0) * (tu.x0 * tv.x0) := by grind
          have hb := abs_le_of_sq_le_k (tu.x0 * tv.x0) (tu.x3 * tv.x3) h0_nn hsq
          dsimp [d03] at hd03_neg; omega
        have hbw := z3_belt_side_bounds_29_10 p q hq hpq tu htu_eq htu_belt
        have hbz := z3_belt_side_bounds_29_10 p q hq hpq tv htv_eq htv_belt
        let a0 : Int := if 0 ≤ tu.x0 then tu.x0 else -tu.x0
        let c0 : Int := if 0 ≤ tv.x0 then tv.x0 else -tv.x0
        let b0 : Int := if 0 ≤ tu.x3 then tu.x3 else -tu.x3
        let d0 : Int := if 0 ≤ tv.x3 then tv.x3 else -tv.x3
        have hkey := z3_belt_key_lemma_29_10 ru_n rv_n a0 b0 c0 d0 hru_pos hrv_pos
          (iabs_nonneg_k _) (iabs_nonneg_k _) (iabs_nonneg_k _) (iabs_nonneg_k _)
          (by rw [iabs_sq_k, iabs_sq_k]; exact hbw.1)
          (by rw [iabs_sq_k, iabs_sq_k]; exact hbz.1)
          (by rw [iabs_sq_k]; exact hbw.2)
          (by rw [iabs_sq_k]; exact hbz.2)
          (by
            have h0_eq : a0 * c0 = tu.x0 * tv.x0 := by
              dsimp [a0, c0]; rw [iabs_mul_k, ite_eq_left h0_nn]
            have h3_eq : b0 * d0 = -(tu.x3 * tv.x3) := by
              dsimp [b0, d0]; rw [iabs_mul_k, ite_eq_right (by omega : ¬(0 ≤ tu.x3 * tv.x3))]
            omega)
        have hd03_eq : b0 * d0 - a0 * c0 = -d03 := by
          have h0_eq : a0 * c0 = tu.x0 * tv.x0 := by
            dsimp [a0, c0]; rw [iabs_mul_k, ite_eq_left h0_nn]
          have h3_eq : b0 * d0 = -(tu.x3 * tv.x3) := by
            dsimp [b0, d0]; rw [iabs_mul_k, ite_eq_right (by omega : ¬(0 ≤ tu.x3 * tv.x3))]
          dsimp [d03]; omega
        rw [hd03_eq] at hkey
        have hneg_sq : (-d03) * (-d03) = d03 * d03 := by grind
        rw [hneg_sq] at hkey
        have hA2 : 580 * 580 * (ru_n * rv_n) ≤ (1160 * d12) * (1160 * d12) := by
          have := Int.mul_le_mul_of_nonneg_left hcos_sec.2.1 (by omega : (0 : Int) ≤ 336400)
          grind
        have hB2 : (-1160 * d03) * (-1160 * d03) ≤ 579 * 579 * (ru_n * rv_n) := by
          have h800 := Int.mul_le_mul_of_nonneg_left hkey (by omega : (0 : Int) ≤ 800)
          have hstep := Int.mul_le_mul_of_nonneg_right (by omega : (335200 : Int) ≤ 335241)
            (Int.mul_nonneg (by omega : 0 ≤ ru_n) (by omega : 0 ≤ rv_n))
          grind
        have hsub := sub_sq_ratio_le 580 579 (ru_n * rv_n) (1160 * d12) (-1160 * d03)
          (by omega) (by omega) (by omega) (Int.mul_nonneg (by omega) (by omega))
          (by omega) (by omega) hA2 hB2
        have heq_sub : 1160 * d12 - (-1160 * d03) = 1160 * dot4 tu tv := by omega
        rw [heq_sub] at hsub
        grind
    have hprod_n : 100 * (dot4 u u * dot4 v v) ≤ 441 * (ru_n * rv_n) := by
      rw [htu_n] at hru_lo; rw [htv_n] at hrv_lo
      have hm := Int.mul_le_mul hru_lo hrv_lo
        (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (by omega) (by omega))
      grind
    have hfin := Int.mul_le_mul_of_nonneg_left hMr_le (by omega : (0 : Int) ≤ 441)
    rw [hdot_sq] at hfin
    have h100 : 100 * (dot4 u u * dot4 v v) ≤ 100 * (5934096 * (dot4 u v * dot4 u v)) := by grind
    have := nonneg_of_mul_nonneg_pos_k 100
      (5934096 * (dot4 u v * dot4 u v) - dot4 u u * dot4 v v) (by omega) (by omega)
    omega

-- ===========================================================================
-- 7. Generalized Clifford identity & universal rational 1 <= p/q < 2 barrier
-- ===========================================================================

def rootFreeClifford9 (u : Vec4Z) : Nat :=
  3 * rootFree120Sector3 (zetaPlus u) + rootFree120Sector3 (zetaMinus u)

theorem rootFreeClifford9_lt_nine (u : Vec4Z) : rootFreeClifford9 u < 9 := by
  unfold rootFreeClifford9
  have h1 := rootFree120Sector3_lt_three (zetaPlus u)
  have h2 := rootFree120Sector3_lt_three (zetaMinus u)
  omega

theorem rootFreeClifford9_neg (u : Vec4Z) : rootFreeClifford9 (neg4 u) = rootFreeClifford9 u := by
  unfold rootFreeClifford9 zetaPlus zetaMinus neg4
  grind

theorem generalized_clifford_identity_and_rational_lt2_orth_free
    (p q a b : Int) (u v : Vec4Z) :
    rootFreeClifford9 u < 9 ∧
    rootFreeClifford9 (neg4 u) = rootFreeClifford9 u ∧
    ((a * a = (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) ∧
      b * b = (u.x2 * u.x2 + u.x3 * u.x3) * (v.x2 * v.x2 + v.x3 * v.x3)) →
      (a * b + dot2 (zetaPlus u) (zetaPlus v)) *
        (a * b + dot2 (zetaMinus u) (zetaMinus v)) =
      (b * (u.x0 * v.x0 + u.x1 * v.x1) + a * (u.x2 * v.x2 + u.x3 * v.x3)) *
        (b * (u.x0 * v.x0 + u.x1 * u.x1 * 0 + u.x1 * v.x1) + a * (u.x2 * v.x2 + u.x3 * v.x3))) ∧
    ((0 < q ∧ q ≤ p ∧ p < 2 * q ∧
      0 < dot4 u u ∧ 0 < dot4 v v ∧
      p * (u.x3 * u.x3 - u.x0 * u.x0) = q * (u.x1 * u.x1 - u.x2 * u.x2) ∧
      p * (v.x3 * v.x3 - v.x0 * v.x0) = q * (v.x1 * v.x1 - v.x2 * v.x2) ∧
      rootFreeClifford9 u = rootFreeClifford9 v) →
      dot4 u v ≠ 0) := by
  refine ⟨rootFreeClifford9_lt_nine u, rootFreeClifford9_neg u, ?_, ?_⟩
  · intro ⟨ha, hb⟩
    let A1 : Int := u.x0 * v.x0 + u.x1 * v.x1
    let B1 : Int := u.x2 * v.x2 + u.x3 * v.x3
    let zp : Int := dot2 (zetaPlus u) (zetaPlus v)
    let zm : Int := dot2 (zetaMinus u) (zetaMinus v)
    have hsum : zp + zm = 2 * A1 * B1 := by
      dsimp [zp, zm, A1, B1]; unfold dot2 zetaPlus zetaMinus; grind
    have hprod_id :
        a * a * (b * b) + zp * zm - b * b * (A1 * A1) - a * a * (B1 * B1) = 0 := by
      rw [ha, hb]; dsimp [zp, zm, A1, B1]; unfold dot2 zetaPlus zetaMinus; grind
    have hexp :
        (a * b + zp) * (a * b + zm) - (b * A1 + a * B1) * (b * A1 + a * B1) =
        a * b * (zp + zm - 2 * A1 * B1) +
        (a * a * (b * b) + zp * zm - b * b * (A1 * A1) - a * a * (B1 * B1)) := by grind
    have hzero : (a * b + zp) * (a * b + zm) = (b * A1 + a * B1) * (b * A1 + a * B1) := by
      have : zp + zm - 2 * A1 * B1 = 0 := by omega
      rw [this, hprod_id] at hexp; grind
    dsimp [zp, zm, A1, B1] at hzero
    grind
  · intro ⟨hq, hqp, hp2q, hu_pos, hv_pos, hu_eq, hv_eq, hSec⟩ horth
    have hblock_pos : ∀ w : Vec4Z, 0 < dot4 w w →
        p * (w.x3 * w.x3 - w.x0 * w.x0) = q * (w.x1 * w.x1 - w.x2 * w.x2) →
        0 < w.x0 * w.x0 + w.x1 * w.x1 ∧ 0 < w.x2 * w.x2 + w.x3 * w.x3 := by
      intro w hw_pos hw_eq
      have hbal : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3) := by
        grind
      constructor
      · by_cases hz : w.x0 * w.x0 + w.x1 * w.x1 = 0
        · have h0 : w.x0 * w.x0 = 0 := by have := sq_nonneg_k w.x0; have := sq_nonneg_k w.x1; omega
          have h1 : w.x1 * w.x1 = 0 := by have := sq_nonneg_k w.x0; have := sq_nonneg_k w.x1; omega
          rw [h0, h1] at hbal
          have h2 : w.x2 * w.x2 = 0 := by
            by_cases h : w.x2 * w.x2 = 0
            · exact h
            · have := Int.mul_pos hq (by have := sq_nonneg_k w.x2; omega : 0 < w.x2 * w.x2)
              have := Int.mul_nonneg (by omega : 0 ≤ p) (sq_nonneg_k w.x3); omega
          have h3 : w.x3 * w.x3 = 0 := by
            by_cases h : w.x3 * w.x3 = 0
            · exact h
            · have := Int.mul_pos (by omega : 0 < p) (by have := sq_nonneg_k w.x3; omega : 0 < w.x3 * w.x3)
              have := Int.mul_nonneg (by omega : 0 ≤ q) (sq_nonneg_k w.x2); omega
          unfold dot4 at hw_pos; omega
        · have := sq_nonneg_k w.x0; have := sq_nonneg_k w.x1; omega
      · by_cases hz : w.x2 * w.x2 + w.x3 * w.x3 = 0
        · have h2 : w.x2 * w.x2 = 0 := by have := sq_nonneg_k w.x2; have := sq_nonneg_k w.x3; omega
          have h3 : w.x3 * w.x3 = 0 := by have := sq_nonneg_k w.x2; have := sq_nonneg_k w.x3; omega
          rw [h2, h3] at hbal
          have h0 : w.x0 * w.x0 = 0 := by
            by_cases h : w.x0 * w.x0 = 0
            · exact h
            · have := Int.mul_pos (by omega : 0 < p) (by have := sq_nonneg_k w.x0; omega : 0 < w.x0 * w.x0)
              have := Int.mul_nonneg (by omega : 0 ≤ q) (sq_nonneg_k w.x1); omega
          have h1 : w.x1 * w.x1 = 0 := by
            by_cases h : w.x1 * w.x1 = 0
            · exact h
            · have := Int.mul_pos hq (by have := sq_nonneg_k w.x1; omega : 0 < w.x1 * w.x1)
              have := Int.mul_nonneg (by omega : 0 ≤ p) (sq_nonneg_k w.x0); omega
          unfold dot4 at hw_pos; omega
        · have := sq_nonneg_k w.x2; have := sq_nonneg_k w.x3; omega
    have hu_bp := hblock_pos u hu_pos hu_eq
    have hv_bp := hblock_pos v hv_pos hv_eq
    let ua := u.x0 * u.x0 + u.x1 * u.x1
    let ub := u.x2 * u.x2 + u.x3 * u.x3
    let va := v.x0 * v.x0 + v.x1 * v.x1
    let vb := v.x2 * v.x2 + v.x3 * v.x3
    let Asq := ua * va
    let Bsq := ub * vb
    have hAsq_pos : 0 < Asq := Int.mul_pos hu_bp.1 hv_bp.1
    have hBsq_pos : 0 < Bsq := Int.mul_pos hu_bp.2 hv_bp.2
    have hbal_u : q * ua ≤ p * ub ∧ q * ub ≤ p * ua := by
      have h1 : p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3) := by grind
      have hq1 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k u.x0)
      have hq2 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k u.x2)
      have hq3 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k u.x1)
      have hq4 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k u.x3)
      dsimp [ua, ub]; constructor <;> grind
    have hbal_v : q * va ≤ p * vb ∧ q * vb ≤ p * va := by
      have h1 : p * (v.x0 * v.x0) + q * (v.x1 * v.x1) = q * (v.x2 * v.x2) + p * (v.x3 * v.x3) := by grind
      have hq1 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k v.x0)
      have hq2 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k v.x2)
      have hq3 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k v.x1)
      have hq4 := Int.mul_le_mul_of_nonneg_right hqp (sq_nonneg_k v.x3)
      dsimp [va, vb]; constructor <;> grind
    have hratio1 : q * q * Asq ≤ p * p * Bsq := by
      have hm := Int.mul_le_mul hbal_u.1 hbal_v.1
        (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      dsimp [Asq, Bsq]; grind
    have hratio2 : q * q * Bsq ≤ p * p * Asq := by
      have hm := Int.mul_le_mul hbal_u.2 hbal_v.2
        (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      dsimp [Asq, Bsq]; grind
    let A1 : Int := u.x0 * v.x0 + u.x1 * v.x1
    let A2 : Int := u.x1 * v.x0 - u.x0 * v.x1
    let B2 : Int := u.x3 * v.x2 - u.x2 * v.x3
    have hB1 : u.x2 * v.x2 + u.x3 * v.x3 = -A1 := by unfold dot4 at horth; dsimp [A1]; omega
    have hA_pyth : A1 * A1 + A2 * A2 = Asq := by dsimp [A1, A2, Asq, ua, va]; grind
    have hB_pyth : A1 * A1 + B2 * B2 = Bsq := by dsimp [A1, B2, Bsq, ub, vb] at *; grind
    have hpair_sec :
        rootFree120Sector3 (zetaPlus u) = rootFree120Sector3 (zetaPlus v) ∧
        rootFree120Sector3 (zetaMinus u) = rootFree120Sector3 (zetaMinus v) := by
      unfold rootFreeClifford9 at hSec
      have := rootFree120Sector3_lt_three (zetaPlus u)
      have := rootFree120Sector3_lt_three (zetaMinus u)
      have := rootFree120Sector3_lt_three (zetaPlus v)
      have := rootFree120Sector3_lt_three (zetaMinus v)
      omega
    have hzp_eq : dot2 (zetaPlus u) (zetaPlus v) = -(A1 * A1) - A2 * B2 := by
      have h1 : dot2 (zetaPlus u) (zetaPlus v) = A1 * (u.x2 * v.x2 + u.x3 * v.x3) - A2 * B2 := by
        unfold dot2 zetaPlus; dsimp [A1, A2, B2]; grind
      rw [h1, hB1]; grind
    have hzm_eq : dot2 (zetaMinus u) (zetaMinus v) = -(A1 * A1) + A2 * B2 := by
      have h1 : dot2 (zetaMinus u) (zetaMinus v) = A1 * (u.x2 * v.x2 + u.x3 * v.x3) + A2 * B2 := by
        unfold dot2 zetaMinus; dsimp [A1, A2, B2]; grind
      rw [h1, hB1]; grind
    have hnp_u : norm2 (zetaPlus u) = ua * ub := by unfold norm2 zetaPlus; dsimp [ua, ub]; grind
    have hnp_v : norm2 (zetaPlus v) = va * vb := by unfold norm2 zetaPlus; dsimp [va, vb]; grind
    have hnm_u : norm2 (zetaMinus u) = ua * ub := by unfold norm2 zetaMinus; dsimp [ua, ub]; grind
    have hnm_v : norm2 (zetaMinus v) = va * vb := by unfold norm2 zetaMinus; dsimp [va, vb]; grind
    have hnp_eq : norm2 (zetaPlus u) * norm2 (zetaPlus v) = Asq * Bsq := by
      rw [hnp_u, hnp_v]; dsimp [Asq, Bsq]; grind
    have hnm_eq : norm2 (zetaMinus u) * norm2 (zetaMinus v) = Asq * Bsq := by
      rw [hnm_u, hnm_v]; dsimp [Asq, Bsq]; grind
    let P2 : Int := if 0 ≤ A2 * B2 then A2 * B2 else -(A2 * B2)
    have hP2_nn : 0 ≤ P2 := iabs_nonneg_k _
    have hP2_sq : P2 * P2 = (A2 * A2) * (B2 * B2) := by dsimp [P2]; rw [iabs_sq_k]; grind
    have h4bound : 4 * ((A1 * A1 + P2) * (A1 * A1 + P2)) ≤ Asq * Bsq := by
      have hpos_AB : 0 < Asq * Bsq := Int.mul_pos hAsq_pos hBsq_pos
      by_cases hab_nn : 0 ≤ A2 * B2
      · have hcb := rootFree120_cos_bound (zetaPlus u) (zetaPlus v) hpair_sec.1
        rw [hzp_eq, hnp_eq] at hcb
        have hPe : P2 = A2 * B2 := by dsimp [P2]; rw [ite_eq_left hab_nn]
        rw [hPe]
        cases hcb with
        | inl hl =>
          have : A1 * A1 = 0 := by have := sq_nonneg_k A1; omega
          have : A2 * B2 = 0 := by omega
          have h0 : A1 * A1 + A2 * B2 = 0 := by omega
          rw [h0]; omega
        | inr hr =>
          have : (-(A1 * A1) - A2 * B2) * (-(A1 * A1) - A2 * B2) =
              (A1 * A1 + A2 * B2) * (A1 * A1 + A2 * B2) := by grind
          omega
      · have hcb := rootFree120_cos_bound (zetaMinus u) (zetaMinus v) hpair_sec.2
        rw [hzm_eq, hnm_eq] at hcb
        have hPe : P2 = -(A2 * B2) := by dsimp [P2]; rw [ite_eq_right hab_nn]
        rw [hPe]
        cases hcb with
        | inl hl =>
          have : A1 * A1 = 0 := by have := sq_nonneg_k A1; omega
          have : -(A2 * B2) = 0 := by omega
          have h0 : A1 * A1 + -(A2 * B2) = 0 := by omega
          rw [h0]; omega
        | inr hr =>
          have : (-(A1 * A1) + A2 * B2) * (-(A1 * A1) + A2 * B2) =
              (A1 * A1 + -(A2 * B2)) * (A1 * A1 + -(A2 * B2)) := by grind
          omega
    rcases Int.le_total Bsq Asq with hBA | hAB
    · have hB2_le_A2 : B2 * B2 ≤ A2 * A2 := by omega
      have hB2_le_P2 : B2 * B2 ≤ P2 :=
        sq_le_imp_le_k (B2 * B2) P2 (sq_nonneg_k B2) hP2_nn
          (by rw [hP2_sq]; exact Int.mul_le_mul_of_nonneg_right hB2_le_A2 (sq_nonneg_k B2))
      have hB_le : Bsq ≤ A1 * A1 + P2 := by omega
      have hBsq2 : 4 * (Bsq * Bsq) ≤ Asq * Bsq := by
        have hm := Int.mul_le_mul hB_le hB_le (by omega) (by omega)
        omega
      have h4B : 4 * Bsq ≤ Asq := by
        have := nonneg_of_mul_nonneg_pos_k Bsq (Asq - 4 * Bsq) hBsq_pos (by grind)
        omega
      have hq2p2 : (2 * q) * (2 * q) ≤ p * p := by
        have h1 : 4 * (q * q) * Bsq ≤ p * p * Bsq := by
          have := Int.mul_le_mul_of_nonneg_left h4B (sq_nonneg_k q)
          grind
        have := nonneg_of_mul_nonneg_pos_k Bsq (p * p - 4 * (q * q)) hBsq_pos (by grind)
        grind
      have := sq_le_imp_le_k (2 * q) p (by omega) (by omega) hq2p2
      omega
    · have hA2_le_B2 : A2 * A2 ≤ B2 * B2 := by omega
      have hA2_le_P2 : A2 * A2 ≤ P2 :=
        sq_le_imp_le_k (A2 * A2) P2 (sq_nonneg_k A2) hP2_nn
          (by rw [hP2_sq]; exact Int.mul_le_mul_of_nonneg_left hA2_le_B2 (sq_nonneg_k A2))
      have hA_le : Asq ≤ A1 * A1 + P2 := by omega
      have hAsq2 : 4 * (Asq * Asq) ≤ Asq * Bsq := by
        have hm := Int.mul_le_mul hA_le hA_le (by omega) (by omega)
        omega
      have h4A : 4 * Asq ≤ Bsq := by
        have := nonneg_of_mul_nonneg_pos_k Asq (Bsq - 4 * Asq) hAsq_pos (by grind)
        omega
      have hq2p2 : (2 * q) * (2 * q) ≤ p * p := by
        have h1 : 4 * (q * q) * Asq ≤ p * p * Asq := by
          have := Int.mul_le_mul_of_nonneg_left h4A (sq_nonneg_k q)
          grind
        have := nonneg_of_mul_nonneg_pos_k Asq (p * p - 4 * (q * q)) hAsq_pos (by grind)
        grind
      have := sq_le_imp_le_k (2 * q) p (by omega) (by omega) hq2p2
      omega

#print axioms borel_closure_diameter_trap_and_uniform_gap
#print axioms gauss_michel928_and_rox90_five_track_coordinates
#print axioms root_free_z3_kappa_ge3_exact_bounds
#print axioms asymmetric_2_2_0_unequal_min_nine_part_universal_barrier
#print axioms asymmetric_2_2_0_high_skew_and_root_free_120_sectors
#print axioms harmonized_z3_kappa_29_10_full_circle_bounds
#print axioms generalized_clifford_identity_and_rational_lt2_orth_free
