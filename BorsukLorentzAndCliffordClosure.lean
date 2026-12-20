import BorsukDualCapsAndWalshSlice

/-
  BorsukLorentzAndCliffordClosure.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with five exact theorems:
    1. type_b_pi4_coatom_40_split: kernel proof that canonical rays in
       {-1,0,1}^4 \ {0} split as 40 = 24 (Peres rays, ||v||^2 in {1,2,4})
       + 16 (norm-3 rays).
    2. clifford_pythagorean_nine_sector_universal_barrier: universal integer
       proof for ALL u, v in Z^4 that the antipode-invariant Clifford maps
       zeta_+, zeta_- satisfy exact factorization on u0^2+u1^2 = u2^2+u3^2
       and partition into 3 x 3 = 9 disjoint (3,4,5) Pythagorean sectors
       with ||u||^2 * ||v||^2 <= 25 * (u . v)^2 (diam_F^2 <= 48/25 < 2).
    3. shifted_isotropic_quadrant4_universal_barrier: universal integer proof
       of the Pell |c| >= 3/17 shifted isotropic (2,2,0) 4-quadrant cover
       (diam_F^2 <= 2 - 2/83521 < 2).
    4. lorentz_3_1_eight_octant_universal_barrier: universal integer proof
       that every Lorentz (3,1,0) cone lambda_1*u0^2 + lambda_2*u1^2 +
       lambda_3*u2^2 = mu_4*u3^2 has strictly positive inner products in each
       of the 8 octants (u3 > 0) with lambda_3^2 * ||u||^2 * ||v||^2 <=
       (lambda_3 + mu_4)^2 * (u . v)^2.
    5. degenerate_lorentz_2_1_1_nine_part_universal_barrier: universal integer
       proof that every rank-3 degenerate Lorentz (2,1,1) cone
       lambda_1*u0^2 + lambda_2*u1^2 = mu_4*u3^2 splits into 1 polar cap
       (diam_F^2 <= 3/2 < 2) plus 8 octants (lambda_2^2 * ||u||^2 * ||v||^2 <=
       16 * (lambda_2 + mu_4)^2 * (u . v)^2).

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- Common integer helpers (Init-only)
-- ===========================================================================

private theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem abs_bounds_of_sq_le' (a b : Int) (ha : 0 ≤ a) (hsq : b * b ≤ a * a) :
    0 ≤ a + b ∧ 0 ≤ a - b := by
  have hdiff : 0 ≤ (a + b) * (a - b) := by
    have heq : (a + b) * (a - b) = a * a - b * b := by grind
    omega
  constructor
  · rcases Int.le_total 0 (a + b) with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hpos : 0 < a - b := by omega
        have hprod : (a + b) * (a - b) < 0 := Int.mul_neg_of_neg_of_pos hlt hpos
        omega
      · omega
  · rcases Int.le_total 0 (a - b) with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hpos : 0 < a + b := by omega
        have hprod : (a + b) * (a - b) < 0 := Int.mul_neg_of_pos_of_neg hpos hlt
        omega
      · omega

def neg4 (u : Vec4Z) : Vec4Z :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3⟩

def firstNonzeroPos4 (u : Vec4Z) : Bool :=
  if u.x0 != 0 then u.x0 > 0
  else if u.x1 != 0 then u.x1 > 0
  else if u.x2 != 0 then u.x2 > 0
  else if u.x3 != 0 then u.x3 > 0
  else false

def octant3 (u : Vec4Z) : Nat :=
  (if 0 ≤ u.x0 then 1 else 0) +
  (if 0 ≤ u.x1 then 2 else 0) +
  (if 0 ≤ u.x2 then 4 else 0)

private theorem octant3_lt_eight (u : Vec4Z) : octant3 u < 8 := by
  unfold octant3
  split <;> split <;> split <;> omega

private theorem same_sign_prod_nonneg (a b : Int)
    (h : (if 0 ≤ a then (1 : Nat) else 0) = (if 0 ≤ b then 1 else 0)) :
    0 ≤ a * b := by
  split at h
  · split at h
    · exact Int.mul_nonneg (by assumption) (by assumption)
    · omega
  · split at h
    · omega
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem octant3_dot_ge_x3 (u v : Vec4Z) (hOct : octant3 u = octant3 v) :
    u.x3 * v.x3 ≤ dot4 u v := by
  let a0 : Nat := if 0 ≤ u.x0 then 1 else 0
  let a1 : Nat := if 0 ≤ u.x1 then 1 else 0
  let a2 : Nat := if 0 ≤ u.x2 then 1 else 0
  let b0 : Nat := if 0 ≤ v.x0 then 1 else 0
  let b1 : Nat := if 0 ≤ v.x1 then 1 else 0
  let b2 : Nat := if 0 ≤ v.x2 then 1 else 0
  have ha0 : a0 ≤ 1 := by dsimp [a0]; split <;> omega
  have ha1 : a1 ≤ 1 := by dsimp [a1]; split <;> omega
  have ha2 : a2 ≤ 1 := by dsimp [a2]; split <;> omega
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split <;> omega
  have hu_eq : octant3 u = a0 + 2 * a1 + 4 * a2 := by
    unfold octant3; dsimp [a0, a1, a2]
    split <;> split <;> split <;> omega
  have hv_eq : octant3 v = b0 + 2 * b1 + 4 * b2 := by
    unfold octant3; dsimp [b0, b1, b2]
    split <;> split <;> split <;> omega
  have h_a0 : a0 = b0 := by omega
  have h_a1 : a1 = b1 := by omega
  have h_a2 : a2 = b2 := by omega
  have h0 : 0 ≤ u.x0 * v.x0 := same_sign_prod_nonneg u.x0 v.x0 h_a0
  have h1 : 0 ≤ u.x1 * v.x1 := same_sign_prod_nonneg u.x1 v.x1 h_a1
  have h2 : 0 ≤ u.x2 * v.x2 := same_sign_prod_nonneg u.x2 v.x2 h_a2
  unfold dot4
  omega

-- ===========================================================================
-- 1. Type B signed partition lattice Pi_4^B coatoms (40 = 24 + 16)
-- ===========================================================================

def pi4bCoatoms : List Vec4Z :=
  let vals : List Int := [-1, 0, 1]
  vals.foldr (fun x0 acc0 =>
    vals.foldr (fun x1 acc1 =>
      vals.foldr (fun x2 acc2 =>
        vals.foldr (fun x3 acc3 =>
          let u : Vec4Z := ⟨x0, x1, x2, x3⟩
          if firstNonzeroPos4 u then u :: acc3 else acc3) acc2) acc1) acc0) []

theorem type_b_pi4_coatom_40_split :
    let peresPart := pi4bCoatoms.filter fun v => [1, 2, 4].elem (dot4 v v)
    let norm3Part := pi4bCoatoms.filter fun v => dot4 v v == 3
    let peresList := idx24.map getRay
    pi4bCoatoms.length == 40 &&
    peresPart.length == 24 &&
    norm3Part.length == 16 &&
    (peresPart.all fun v => peresList.any fun r => v == r || v == neg4 r) &&
    (peresList.all fun r => peresPart.any fun v => v == r || v == neg4 r) = true := by
  decide

-- ===========================================================================
-- 2. Antipode-invariant Clifford maps & (3,4,5) Pythagorean 9-sector cover
-- ===========================================================================

def zetaPlus (u : Vec4Z) : Vec2Z :=
  ⟨u.x0 * u.x2 - u.x1 * u.x3, u.x0 * u.x3 + u.x1 * u.x2⟩

def zetaMinus (u : Vec4Z) : Vec2Z :=
  ⟨u.x0 * u.x2 + u.x1 * u.x3, u.x1 * u.x2 - u.x0 * u.x3⟩

def pythSector3 (p : Vec2Z) : Nat :=
  if p.x ≤ 0 ∧ 3 * p.x - 4 * p.y ≤ 0 then 0
  else if 0 < p.x ∧ 0 ≤ 3 * p.x + 4 * p.y then 1
  else 2

def cliffordSector9 (u : Vec4Z) : Nat :=
  3 * pythSector3 (zetaPlus u) + pythSector3 (zetaMinus u)

private theorem pythSector3_lt_three (p : Vec2Z) : pythSector3 p < 3 := by
  unfold pythSector3
  split
  · omega
  · split <;> omega

private theorem pythSector0_cos_bound (p q : Vec2Z)
    (hp1 : p.x ≤ 0) (hp2 : 3 * p.x - 4 * p.y ≤ 0)
    (hq1 : q.x ≤ 0) (hq2 : 3 * q.x - 4 * q.y ≤ 0) :
    0 ≤ dot2 p q ∨ 25 * (dot2 p q * dot2 p q) ≤ 9 * (norm2 p * norm2 q) := by
  rcases Int.le_total 0 (dot2 p q) with hpos | hneg
  · exact Or.inl hpos
  · rcases Int.lt_or_eq_of_le hneg with hlt_dot | heq_dot
    · right
      let a : Int := -2 * p.x + p.y
      let b0 : Int := -p.x - 2 * p.y
      let c : Int := -2 * q.x + q.y
      let d0 : Int := -q.x - 2 * q.y
      have ha : 0 ≤ a := by dsimp [a]; omega
      have hc : 0 ≤ c := by dsimp [c]; omega
      have hdot5 : 5 * dot2 p q = a * c + b0 * d0 := by
        unfold dot2; dsimp [a, b0, c, d0]; grind
      have hnorm_p : a * a + b0 * b0 = 5 * norm2 p := by
        unfold norm2; dsimp [a, b0]; grind
      have hnorm_q : c * c + d0 * d0 = 5 * norm2 q := by
        unfold norm2; dsimp [c, d0]; grind
      have hb0_sq : b0 * b0 ≤ (2 * a) * (2 * a) := by
        have hdiff : (2 * a) * (2 * a) - b0 * b0 = 5 * (-p.x) * (4 * p.y - 3 * p.x) := by
          dsimp [a, b0]; grind
        have hnn : 0 ≤ 5 * (-p.x) * (4 * p.y - 3 * p.x) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
      have hd0_sq : d0 * d0 ≤ (2 * c) * (2 * c) := by
        have hdiff : (2 * c) * (2 * c) - d0 * d0 = 5 * (-q.x) * (4 * q.y - 3 * q.x) := by
          dsimp [c, d0]; grind
        have hnn : 0 ≤ 5 * (-q.x) * (4 * q.y - 3 * q.x) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
      have hb0_bds := abs_bounds_of_sq_le' (2 * a) b0 (by omega) hb0_sq
      have hd0_bds := abs_bounds_of_sq_le' (2 * c) d0 (by omega) hd0_sq
      have hac_ge : 0 ≤ a * c := Int.mul_nonneg ha hc
      have hbd_neg : b0 * d0 < 0 := by omega
      have hsign : (0 < b0 ∧ d0 < 0) ∨ (b0 < 0 ∧ 0 < d0) := by
        rcases Int.le_total 0 b0 with hb1 | hb2
        · rcases Int.lt_or_eq_of_le hb1 with hbpos | hb0z
          · left; refine ⟨hbpos, ?_⟩
            rcases Int.le_total 0 d0 with hd1 | hd2
            · have := Int.mul_nonneg hb1 hd1; omega
            · rcases Int.lt_or_eq_of_le hd2 with hdlt | hd0z
              · exact hdlt
              · simp [hd0z] at hbd_neg
          · simp [← hb0z] at hbd_neg
        · rcases Int.lt_or_eq_of_le hb2 with hblt | hb0z
          · right; refine ⟨hblt, ?_⟩
            rcases Int.le_total 0 d0 with hd1 | hd2
            · rcases Int.lt_or_eq_of_le hd1 with hdpos | hd0z
              · exact hdpos
              · simp [← hd0z] at hbd_neg
            · have := Int.mul_nonneg_of_nonpos_of_nonpos hb2 hd2; omega
          · simp [hb0z] at hbd_neg
      let b : Int := if 0 ≤ b0 then b0 else -b0
      let e : Int := if 0 ≤ b0 then -d0 else d0
      have hb_ge : 0 ≤ b := by dsimp [b]; split <;> omega
      have he_ge : 0 ≤ e := by
        dsimp [e]; split <;> (cases hsign with | inl h => omega | inr h => omega)
      have hb_le : b ≤ 2 * a := by dsimp [b]; split <;> omega
      have he_le : e ≤ 2 * c := by dsimp [e]; split <;> omega
      have hbe_eq : b * e = -(b0 * d0) := by dsimp [b, e]; split <;> grind
      have hbe_ge_ac : a * c ≤ b * e := by omega
      let uu : Int := 2 * a - b
      let vv : Int := 2 * c - e
      have huu : 0 ≤ uu := by dsimp [uu]; omega
      have hvv : 0 ≤ vv := by dsimp [vv]; omega
      have h4t : 3 * b * e - b * vv - e * uu - uu * vv = 4 * (b * e - a * c) := by
        dsimp [uu, vv]; grind
      have ht_nonneg : 0 ≤ 3 * b * e - b * vv - e * uu - uu * vv := by omega
      have hident :
          16 * (9 * (a * a + b * b) * (c * c + e * e) -
                25 * (b * e - a * c) * (b * e - a * c)) =
            32 * uu * vv * (3 * b * e - b * vv - e * uu - uu * vv) +
            240 * (b * b) * (e * vv) +
            20 * (b * b) * (vv * vv) +
            240 * (e * e) * (b * uu) +
            40 * (b * uu) * (e * vv) +
            20 * (e * e) * (uu * uu) +
            16 * (uu * uu) * (vv * vv) := by
        dsimp [uu, vv]; grind
      have h1 : 0 ≤ 32 * uu * vv * (3 * b * e - b * vv - e * uu - uu * vv) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) huu) hvv) ht_nonneg
      have h2 : 0 ≤ 240 * (b * b) * (e * vv) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg' b)) (Int.mul_nonneg he_ge hvv)
      have h3 : 0 ≤ 20 * (b * b) * (vv * vv) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg' b)) (sq_nonneg' vv)
      have h4 : 0 ≤ 240 * (e * e) * (b * uu) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg' e)) (Int.mul_nonneg hb_ge huu)
      have h5 : 0 ≤ 40 * (b * uu) * (e * vv) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hb_ge huu)) (Int.mul_nonneg he_ge hvv)
      have h6 : 0 ≤ 20 * (e * e) * (uu * uu) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg' e)) (sq_nonneg' uu)
      have h7 : 0 ≤ 16 * (uu * uu) * (vv * vv) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg' uu)) (sq_nonneg' vv)
      have hmain_raw : 25 * (b * e - a * c) * (b * e - a * c) ≤
          9 * (a * a + b * b) * (c * c + e * e) := by omega
      have hmain : 25 * ((b * e - a * c) * (b * e - a * c)) ≤
          9 * ((a * a + b * b) * (c * c + e * e)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
        exact hmain_raw
      have hbb : b * b = b0 * b0 := by dsimp [b]; split <;> grind
      have hee : e * e = d0 * d0 := by dsimp [e]; split <;> grind
      have hlhs : (b * e - a * c) * (b * e - a * c) = 25 * (dot2 p q * dot2 p q) := by
        have : b * e - a * c = -(5 * dot2 p q) := by omega
        rw [this]; grind
      have hrhs : (a * a + b * b) * (c * c + e * e) = 25 * (norm2 p * norm2 q) := by
        rw [hbb, hee, hnorm_p, hnorm_q]; grind
      rw [hlhs, hrhs] at hmain
      omega
    · right
      rw [heq_dot]
      have hnp : 0 ≤ norm2 p := by unfold norm2; have := sq_nonneg' p.x; have := sq_nonneg' p.y; omega
      have hnq : 0 ≤ norm2 q := by unfold norm2; have := sq_nonneg' q.x; have := sq_nonneg' q.y; omega
      have := Int.mul_nonneg hnp hnq
      omega

private theorem pythSector2_cos_bound (p q : Vec2Z)
    (hp0 : ¬(p.x ≤ 0 ∧ 3 * p.x - 4 * p.y ≤ 0))
    (hp1 : ¬(0 < p.x ∧ 0 ≤ 3 * p.x + 4 * p.y))
    (hq0 : ¬(q.x ≤ 0 ∧ 3 * q.x - 4 * q.y ≤ 0))
    (hq1 : ¬(0 < q.x ∧ 0 ≤ 3 * q.x + 4 * q.y)) :
    0 ≤ dot2 p q ∨ 25 * (dot2 p q * dot2 p q) ≤ 9 * (norm2 p * norm2 q) := by
  rcases Int.le_total 0 (dot2 p q) with hpos | hneg
  · exact Or.inl hpos
  · right
    have hpy : p.y < 0 := by omega
    have hqy : q.y < 0 := by omega
    let x1 : Int := if 0 ≤ p.x then p.x else -p.x
    let x2 : Int := if 0 ≤ q.x then q.x else -q.x
    have hx1 : 0 ≤ x1 := by dsimp [x1]; split <;> omega
    have hx2 : 0 ≤ x2 := by dsimp [x2]; split <;> omega
    have hpx_bd : 3 * x1 ≤ -4 * p.y := by dsimp [x1]; split <;> omega
    have hqx_bd : 3 * x2 ≤ -4 * q.y := by dsimp [x2]; split <;> omega
    have hyy : 0 < p.y * q.y := Int.mul_pos_of_neg_of_neg hpy hqy
    have hpxqx : p.x * q.x = -(x1 * x2) := by
      have hprod_neg : p.x * q.x < 0 := by unfold dot2 at hneg; omega
      dsimp [x1, x2]
      split
      · split
        · rename_i hpa hqa
          have := Int.mul_nonneg hpa hqa; omega
        · grind
      · split
        · grind
        · rename_i hpa hqa
          have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : p.x ≤ 0) (by omega : q.x ≤ 0)
          omega
    have h9xx : 9 * (x1 * x2) ≤ 16 * (p.y * q.y) := by
      have hm := Int.mul_le_mul hpx_bd hqx_bd (by omega) (by omega)
      grind
    have hdot_eq : -(dot2 p q) = x1 * x2 - p.y * q.y := by
      unfold dot2; rw [hpxqx]; omega
    have hlin : 9 * (-(dot2 p q)) ≤ 7 * (p.y * q.y) := by omega
    have hsq1 : (9 * (-(dot2 p q))) * (9 * (-(dot2 p q))) ≤
        (7 * (p.y * q.y)) * (7 * (p.y * q.y)) :=
      Int.mul_le_mul hlin hlin (by omega) (by omega)
    have hsq2 : 81 * (dot2 p q * dot2 p q) ≤ 49 * ((p.y * q.y) * (p.y * q.y)) := by grind
    have hgt : p.y * q.y ≤ x1 * x2 := by omega
    have hxx_sq : (p.y * q.y) * (p.y * q.y) ≤ (x1 * x2) * (x1 * x2) :=
      Int.mul_le_mul hgt hgt (by omega) (Int.mul_nonneg hx1 hx2)
    have hnorm_ge : 2 * ((p.y * q.y) * (p.y * q.y)) ≤ norm2 p * norm2 q := by
      have h1 : norm2 p * norm2 q =
          (x1 * x2) * (x1 * x2) + (p.y * q.y) * (p.y * q.y) +
          (x1 * q.y) * (x1 * q.y) + (x2 * p.y) * (x2 * p.y) := by
        unfold norm2; dsimp [x1, x2]; split <;> split <;> grind
      have hs1 := sq_nonneg' (x1 * q.y)
      have hs2 := sq_nonneg' (x2 * p.y)
      omega
    have h162 : 162 * (dot2 p q * dot2 p q) ≤ 49 * (norm2 p * norm2 q) := by
      have hmul2 := Int.mul_le_mul_of_nonneg_left hsq2 (by omega : (0 : Int) ≤ 2)
      have hmul49 := Int.mul_le_mul_of_nonneg_left hnorm_ge (by omega : (0 : Int) ≤ 49)
      grind
    have hnn_norm : 0 ≤ norm2 p * norm2 q :=
      Int.mul_nonneg (by unfold norm2; have := sq_nonneg' p.x; have := sq_nonneg' p.y; omega)
        (by unfold norm2; have := sq_nonneg' q.x; have := sq_nonneg' q.y; omega)
    have hmul25 := Int.mul_le_mul_of_nonneg_left h162 (by omega : (0 : Int) ≤ 25)
    have hcoef : 1225 * (norm2 p * norm2 q) ≤ 1458 * (norm2 p * norm2 q) :=
      Int.mul_le_mul_of_nonneg_right (by omega : (1225 : Int) ≤ 1458) hnn_norm
    omega

private theorem pythSector3_cos_bound (p q : Vec2Z) (hSame : pythSector3 p = pythSector3 q) :
    0 ≤ dot2 p q ∨ 25 * (dot2 p q * dot2 p q) ≤ 9 * (norm2 p * norm2 q) := by
  unfold pythSector3 at hSame
  split at hSame
  · rename_i hp
    split at hSame
    · rename_i hq; exact pythSector0_cos_bound p q hp.1 hp.2 hq.1 hq.2
    · split at hSame <;> omega
  · split at hSame
    · rename_i hp0 hp1
      split at hSame
      · omega
      · split at hSame
        · rename_i hq0 hq1
          have h := pythSector0_cos_bound ⟨-p.x, p.y⟩ ⟨-q.x, q.y⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          unfold dot2 norm2 at h ⊢
          grind
        · omega
    · rename_i hp0 hp1
      split at hSame
      · omega
      · split at hSame
        · omega
        · rename_i hq0 hq1; exact pythSector2_cos_bound p q hp0 hp1 hq0 hq1

private theorem clifford_factor_lower (M Z : Int) (hM : 0 ≤ M)
    (hBound : 0 ≤ Z ∨ 25 * (Z * Z) ≤ 9 * (M * M)) :
    2 * M ≤ 5 * (M + Z) := by
  cases hBound with
  | inl hpos => omega
  | inr hsq =>
    have hb := abs_bounds_of_sq_le' (3 * M) (5 * Z) (by omega) (by grind)
    omega

theorem clifford_pythagorean_nine_sector_universal_barrier (u v : Vec4Z) (ru rv : Int) :
    cliffordSector9 u < 9 ∧
    cliffordSector9 (neg4 u) = cliffordSector9 u ∧
    ((u.x0 * u.x0 + u.x1 * u.x1 = ru ∧ u.x2 * u.x2 + u.x3 * u.x3 = ru ∧
      v.x0 * v.x0 + v.x1 * v.x1 = rv ∧ v.x2 * v.x2 + v.x3 * v.x3 = rv) →
      (ru * rv + dot2 (zetaPlus u) (zetaPlus v)) *
        (ru * rv + dot2 (zetaMinus u) (zetaMinus v)) =
      (ru * rv) * (dot4 u v * dot4 u v) ∧
      (cliffordSector9 u = cliffordSector9 v →
        dot4 u u * dot4 v v ≤ 25 * (dot4 u v * dot4 u v))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cliffordSector9
    have hp := pythSector3_lt_three (zetaPlus u)
    have hm := pythSector3_lt_three (zetaMinus u)
    omega
  · unfold cliffordSector9 zetaPlus zetaMinus neg4
    grind
  · intro ⟨hu1, hu2, hv1, hv2⟩
    have hfac :
        (ru * rv + dot2 (zetaPlus u) (zetaPlus v)) *
          (ru * rv + dot2 (zetaMinus u) (zetaMinus v)) =
        (ru * rv) * (dot4 u v * dot4 u v) := by
      unfold dot2 zetaPlus zetaMinus dot4
      have : ru * rv = (u.x0 * u.x0 + u.x1 * u.x1) * (v.x0 * v.x0 + v.x1 * v.x1) := by
        rw [hu1, hv1]
      grind
    refine ⟨hfac, ?_⟩
    intro hSec
    have hru : 0 ≤ ru := by
      have := sq_nonneg' u.x0; have := sq_nonneg' u.x1; omega
    have hrv : 0 ≤ rv := by
      have := sq_nonneg' v.x0; have := sq_nonneg' v.x1; omega
    have hM_ge : 0 ≤ ru * rv := Int.mul_nonneg hru hrv
    rcases Int.lt_or_eq_of_le hM_ge with hM_pos | hM_zero
    · have hPair :
          pythSector3 (zetaPlus u) = pythSector3 (zetaPlus v) ∧
          pythSector3 (zetaMinus u) = pythSector3 (zetaMinus v) := by
        unfold cliffordSector9 at hSec
        have := pythSector3_lt_three (zetaPlus u)
        have := pythSector3_lt_three (zetaMinus u)
        have := pythSector3_lt_three (zetaPlus v)
        have := pythSector3_lt_three (zetaMinus v)
        omega
      have hnp_u : norm2 (zetaPlus u) = ru * ru := by
        unfold norm2 zetaPlus; grind
      have hnp_v : norm2 (zetaPlus v) = rv * rv := by
        unfold norm2 zetaPlus; grind
      have hnm_u : norm2 (zetaMinus u) = ru * ru := by
        unfold norm2 zetaMinus; grind
      have hnm_v : norm2 (zetaMinus v) = rv * rv := by
        unfold norm2 zetaMinus; grind
      have hbp := clifford_factor_lower (ru * rv) (dot2 (zetaPlus u) (zetaPlus v)) hM_ge (by
        have h := pythSector3_cos_bound (zetaPlus u) (zetaPlus v) hPair.1
        rw [hnp_u, hnp_v] at h
        cases h with
        | inl hl => exact Or.inl hl
        | inr hr => exact Or.inr (by grind))
      have hbm := clifford_factor_lower (ru * rv) (dot2 (zetaMinus u) (zetaMinus v)) hM_ge (by
        have h := pythSector3_cos_bound (zetaMinus u) (zetaMinus v) hPair.2
        rw [hnm_u, hnm_v] at h
        cases h with
        | inl hl => exact Or.inl hl
        | inr hr => exact Or.inr (by grind))
      have hmul := Int.mul_le_mul hbp hbm (by omega) (by omega)
      have hlhs : (2 * (ru * rv)) * (2 * (ru * rv)) = 4 * (ru * rv) * (ru * rv) := by grind
      have hrhs :
          (5 * (ru * rv + dot2 (zetaPlus u) (zetaPlus v))) *
          (5 * (ru * rv + dot2 (zetaMinus u) (zetaMinus v))) =
          (ru * rv) * (25 * (dot4 u v * dot4 u v)) := by
        calc
          _ = 25 * ((ru * rv + dot2 (zetaPlus u) (zetaPlus v)) *
                    (ru * rv + dot2 (zetaMinus u) (zetaMinus v))) := by grind
          _ = 25 * ((ru * rv) * (dot4 u v * dot4 u v)) := by rw [hfac]
          _ = (ru * rv) * (25 * (dot4 u v * dot4 u v)) := by grind
      rw [hlhs, hrhs] at hmul
      have h4 : 4 * (ru * rv) ≤ 25 * (dot4 u v * dot4 u v) := by
        have hdiff : 0 ≤ (ru * rv) * (25 * (dot4 u v * dot4 u v) - 4 * (ru * rv)) := by grind
        rcases Int.le_total 0 (25 * (dot4 u v * dot4 u v) - 4 * (ru * rv)) with hge | hle
        · omega
        · rcases Int.lt_or_eq_of_le hle with hlt | heq
          · have := Int.mul_neg_of_pos_of_neg hM_pos hlt; omega
          · omega
      have hnu : dot4 u u = 2 * ru := by unfold dot4; omega
      have hnv : dot4 v v = 2 * rv := by unfold dot4; omega
      rw [hnu, hnv]; grind
    · have hz : ru * rv = 0 := hM_zero.symm
      have hnu : dot4 u u = 2 * ru := by unfold dot4; omega
      have hnv : dot4 v v = 2 * rv := by unfold dot4; omega
      have hnn : dot4 u u * dot4 v v = 0 := by rw [hnu, hnv]; grind
      have := sq_nonneg' (dot4 u v)
      omega

-- ===========================================================================
-- 3. Pell |c| >= 3/17 shifted isotropic (2,2,0) 4-quadrant cover
-- ===========================================================================

def phi2 (u : Vec4Z) : Vec2Z :=
  ⟨u.x0 * u.x0 - u.x1 * u.x1, 2 * u.x0 * u.x1⟩

def quad4 (p : Vec2Z) : Nat :=
  if 0 < p.x ∧ 0 ≤ p.y then 0
  else if p.x ≤ 0 ∧ 0 < p.y then 1
  else if p.x < 0 ∧ p.y ≤ 0 then 2
  else 3

private theorem quad4_lt_four (p : Vec2Z) : quad4 p < 4 := by
  unfold quad4
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem quad4_dot_nonneg (p q : Vec2Z) (hSame : quad4 p = quad4 q) :
    0 ≤ dot2 p q := by
  unfold quad4 at hSame
  unfold dot2
  split at hSame
  · split at hSame
    · have := Int.mul_nonneg (by omega : 0 ≤ p.x) (by omega : 0 ≤ q.x)
      have := Int.mul_nonneg (by omega : 0 ≤ p.y) (by omega : 0 ≤ q.y)
      omega
    · split at hSame <;> (try split at hSame) <;> omega
  · split at hSame
    · split at hSame
      · omega
      · split at hSame
        · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : p.x ≤ 0) (by omega : q.x ≤ 0)
          have := Int.mul_nonneg (by omega : 0 ≤ p.y) (by omega : 0 ≤ q.y)
          omega
        · split at hSame <;> omega
    · split at hSame
      · split at hSame
        · omega
        · split at hSame
          · omega
          · split at hSame
            · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : p.x ≤ 0) (by omega : q.x ≤ 0)
              have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : p.y ≤ 0) (by omega : q.y ≤ 0)
              omega
            · omega
      · split at hSame
        · omega
        · split at hSame
          · omega
          · split at hSame
            · omega
            · have := Int.mul_nonneg (by omega : 0 ≤ p.x) (by omega : 0 ≤ q.x)
              have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : p.y ≤ 0) (by omega : q.y ≤ 0)
              omega

theorem shifted_isotropic_quadrant4_universal_barrier (u v : Vec4Z)
    (hru : 0 < u.x0 * u.x0 + u.x1 * u.x1)
    (hrv : 0 < v.x0 * v.x0 + v.x1 * v.x1)
    (hu : 10 * (u.x2 * u.x2 + u.x3 * u.x3) ≤ 7 * (u.x0 * u.x0 + u.x1 * u.x1))
    (hv : 10 * (v.x2 * v.x2 + v.x3 * v.x3) ≤ 7 * (v.x0 * v.x0 + v.x1 * v.x1))
    (hQ : quad4 (phi2 u) = quad4 (phi2 v)) :
    quad4 (phi2 u) < 4 ∧
    phi2 (neg4 u) = phi2 u ∧
    dot4 u v ≠ 0 ∧
    dot4 u u * dot4 v v ≤ 83521 * (dot4 u v * dot4 u v) := by
  let ra : Int := u.x0 * u.x0 + u.x1 * u.x1
  let rb : Int := u.x2 * u.x2 + u.x3 * u.x3
  let sa : Int := v.x0 * v.x0 + v.x1 * v.x1
  let sb : Int := v.x2 * v.x2 + v.x3 * v.x3
  let A : Int := u.x0 * v.x0 + u.x1 * v.x1
  let B : Int := u.x2 * v.x2 + u.x3 * v.x3
  have hphi_dot : 0 ≤ dot2 (phi2 u) (phi2 v) := quad4_dot_nonneg (phi2 u) (phi2 v) hQ
  have h2A2 : 2 * (A * A) = ra * sa + dot2 (phi2 u) (phi2 v) := by
    unfold dot2 phi2; dsimp [A, ra, sa]; grind
  have hA2 : ra * sa ≤ 2 * (A * A) := by omega
  have hB2 : B * B ≤ rb * sb := by
    have : rb * sb - B * B = (u.x2 * v.x3 - u.x3 * v.x2) * (u.x2 * v.x3 - u.x3 * v.x2) := by
      dsimp [rb, sb, B]; grind
    have := sq_nonneg' (u.x2 * v.x3 - u.x3 * v.x2)
    omega
  have hrbsb : 100 * (rb * sb) ≤ 49 * (ra * sa) := by
    have hm := Int.mul_le_mul hu hv (by have := sq_nonneg' v.x2; have := sq_nonneg' v.x3; omega)
      (by omega)
    grind
  have hdiff : ra * sa ≤ 100 * (A * A - B * B) := by omega
  have hrasa_pos : 0 < ra * sa := Int.mul_pos hru hrv
  have hsq_diff : (ra * sa) * (ra * sa) ≤
      (100 * (A * A - B * B)) * (100 * (A * A - B * B)) :=
    Int.mul_le_mul hdiff hdiff (by omega) (by omega)
  have hAB_prod : (ra * sa) * (ra * sa) ≤
      10000 * ((A + B) * (A + B)) * ((A - B) * (A - B)) := by
    have : (100 * (A * A - B * B)) * (100 * (A * A - B * B)) =
        10000 * ((A + B) * (A + B)) * ((A - B) * (A - B)) := by grind
    omega
  have hne : dot4 u v ≠ 0 := by
    intro hz
    have : A + B = 0 := by unfold dot4 at hz; dsimp [A, B]; omega
    rw [this] at hAB_prod
    have hprod_pos : 0 < (ra * sa) * (ra * sa) := Int.mul_pos hrasa_pos hrasa_pos
    omega
  have hcs : (A - B) * (A - B) ≤ dot4 u u * dot4 v v := by
    have hlag : dot4 u u * dot4 v v - (A - B) * (A - B) =
        (u.x0 * v.x1 - u.x1 * v.x0) * (u.x0 * v.x1 - u.x1 * v.x0) +
        (u.x0 * (-v.x2) - u.x2 * v.x0) * (u.x0 * (-v.x2) - u.x2 * v.x0) +
        (u.x0 * (-v.x3) - u.x3 * v.x0) * (u.x0 * (-v.x3) - u.x3 * v.x0) +
        (u.x1 * (-v.x2) - u.x2 * v.x1) * (u.x1 * (-v.x2) - u.x2 * v.x1) +
        (u.x1 * (-v.x3) - u.x3 * v.x1) * (u.x1 * (-v.x3) - u.x3 * v.x1) +
        (u.x2 * v.x3 - u.x3 * v.x2) * (u.x2 * v.x3 - u.x3 * v.x2) := by
      unfold dot4; dsimp [A, B]; grind
    have := sq_nonneg' (u.x0 * v.x1 - u.x1 * v.x0)
    have := sq_nonneg' (u.x0 * (-v.x2) - u.x2 * v.x0)
    have := sq_nonneg' (u.x0 * (-v.x3) - u.x3 * v.x0)
    have := sq_nonneg' (u.x1 * (-v.x2) - u.x2 * v.x1)
    have := sq_nonneg' (u.x1 * (-v.x3) - u.x3 * v.x1)
    have := sq_nonneg' (u.x2 * v.x3 - u.x3 * v.x2)
    omega
  have hnu_pos : 0 < dot4 u u := by
    unfold dot4; have := sq_nonneg' u.x2; have := sq_nonneg' u.x3; omega
  have hnv_pos : 0 < dot4 v v := by
    unfold dot4; have := sq_nonneg' v.x2; have := sq_nonneg' v.x3; omega
  have hM_pos : 0 < dot4 u u * dot4 v v := Int.mul_pos hnu_pos hnv_pos
  have h10u : 10 * dot4 u u ≤ 17 * ra := by unfold dot4; dsimp [ra]; omega
  have h10v : 10 * dot4 v v ≤ 17 * sa := by unfold dot4; dsimp [sa]; omega
  have h100M : 100 * (dot4 u u * dot4 v v) ≤ 289 * (ra * sa) := by
    have hm := Int.mul_le_mul h10u h10v (by omega) (by omega)
    grind
  have hM_sq : 10000 * ((dot4 u u * dot4 v v) * (dot4 u u * dot4 v v)) ≤
      83521 * ((ra * sa) * (ra * sa)) := by
    have hm := Int.mul_le_mul h100M h100M (by omega) (by omega)
    grind
  have hdot_eq : dot4 u v = A + B := by unfold dot4; dsimp [A, B]; omega
  have hchain :
      10000 * ((dot4 u u * dot4 v v) * (dot4 u u * dot4 v v)) ≤
      83521 * (10000 * ((dot4 u v * dot4 u v) * (dot4 u u * dot4 v v))) := by
    have hstep1 : 10000 * ((A + B) * (A + B)) * ((A - B) * (A - B)) ≤
        10000 * ((A + B) * (A + B)) * (dot4 u u * dot4 v v) :=
      Int.mul_le_mul_of_nonneg_left hcs (Int.mul_nonneg (by omega) (sq_nonneg' (A + B)))
    have hstep2 : (ra * sa) * (ra * sa) ≤
        10000 * ((dot4 u v * dot4 u v) * (dot4 u u * dot4 v v)) := by
      rw [hdot_eq]; grind
    have hstep3 := Int.mul_le_mul_of_nonneg_left hstep2 (by omega : (0 : Int) ≤ 83521)
    omega
  refine ⟨quad4_lt_four (phi2 u), by unfold phi2 neg4; grind, hne, ?_⟩
  rcases Int.le_total (dot4 u u * dot4 v v) (83521 * (dot4 u v * dot4 u v)) with hok | hbad
  · exact hok
  · rcases Int.lt_or_eq_of_le hbad with hlt | heq
    · have : (10000 * (dot4 u u * dot4 v v)) * (83521 * (dot4 u v * dot4 u v) - dot4 u u * dot4 v v) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      grind
    · omega

-- ===========================================================================
-- 4. Universal Lorentz (3,1,0) 8-octant Borsuk barrier
-- ===========================================================================

theorem lorentz_3_1_eight_octant_universal_barrier
    (l1 l2 l3 mu4 : Int)
    (hl3 : 0 < l3) (hl2 : l3 ≤ l2) (hl1 : l2 ≤ l1) (hmu4 : 0 < mu4)
    (u v : Vec4Z)
    (hu : l1 * (u.x0 * u.x0) + l2 * (u.x1 * u.x1) + l3 * (u.x2 * u.x2) = mu4 * (u.x3 * u.x3))
    (hv : l1 * (v.x0 * v.x0) + l2 * (v.x1 * v.x1) + l3 * (v.x2 * v.x2) = mu4 * (v.x3 * v.x3))
    (hu3 : 0 < u.x3) (hv3 : 0 < v.x3) (hOct : octant3 u = octant3 v) :
    octant3 u < 8 ∧
    0 < dot4 u v ∧
    (l3 * l3) * (dot4 u u * dot4 v v) ≤ ((l3 + mu4) * (l3 + mu4)) * (dot4 u v * dot4 u v) := by
  have hu_ge : l3 * (u.x0 * u.x0 + u.x1 * u.x1 + u.x2 * u.x2) ≤ mu4 * (u.x3 * u.x3) := by
    have h0 := Int.mul_le_mul_of_nonneg_right (by omega : l3 ≤ l1) (sq_nonneg' u.x0)
    have h1 := Int.mul_le_mul_of_nonneg_right hl2 (sq_nonneg' u.x1)
    grind
  have hv_ge : l3 * (v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2) ≤ mu4 * (v.x3 * v.x3) := by
    have h0 := Int.mul_le_mul_of_nonneg_right (by omega : l3 ≤ l1) (sq_nonneg' v.x0)
    have h1 := Int.mul_le_mul_of_nonneg_right hl2 (sq_nonneg' v.x1)
    grind
  have hu_norm : l3 * dot4 u u ≤ (l3 + mu4) * (u.x3 * u.x3) := by unfold dot4; grind
  have hv_norm : l3 * dot4 v v ≤ (l3 + mu4) * (v.x3 * v.x3) := by unfold dot4; grind
  have hnu_nn : 0 ≤ dot4 u u := by
    unfold dot4
    have := sq_nonneg' u.x0; have := sq_nonneg' u.x1; have := sq_nonneg' u.x2; have := sq_nonneg' u.x3
    omega
  have hnv_nn : 0 ≤ dot4 v v := by
    unfold dot4
    have := sq_nonneg' v.x0; have := sq_nonneg' v.x1; have := sq_nonneg' v.x2; have := sq_nonneg' v.x3
    omega
  have hmul := Int.mul_le_mul hu_norm hv_norm (Int.mul_nonneg (by omega) hnv_nn)
    (Int.mul_nonneg (by omega) (sq_nonneg' u.x3))
  have h33_pos : 0 < u.x3 * v.x3 := Int.mul_pos hu3 hv3
  have hdot_ge : u.x3 * v.x3 ≤ dot4 u v := octant3_dot_ge_x3 u v hOct
  have hdot_sq : (u.x3 * v.x3) * (u.x3 * v.x3) ≤ dot4 u v * dot4 u v :=
    Int.mul_le_mul hdot_ge hdot_ge (by omega) (by omega)
  have hstep := Int.mul_le_mul_of_nonneg_left hdot_sq (sq_nonneg' (l3 + mu4))
  refine ⟨octant3_lt_eight u, by omega, ?_⟩
  grind

-- ===========================================================================
-- 5. Universal rank-3 degenerate Lorentz (2,1,1) 1 + 8 = 9 Borsuk barrier
-- ===========================================================================

private theorem polar_cap_barrier (u v : Vec4Z)
    (hnu : 0 < dot4 u u) (hnv : 0 < dot4 v v)
    (hcu : 3 * dot4 u u ≤ 4 * (u.x2 * u.x2))
    (hcv : 3 * dot4 v v ≤ 4 * (v.x2 * v.x2))
    (hu2 : 0 < u.x2) (hv2 : 0 < v.x2) :
    0 < dot4 u v ∧ dot4 u u * dot4 v v ≤ 4 * (dot4 u v * dot4 u v) := by
  let M : Int := dot4 u u * dot4 v v
  let A : Int := 4 * (u.x2 * v.x2)
  let B : Int := 4 * (u.x0 * v.x0 + u.x1 * v.x1 + u.x3 * v.x3)
  have hM_pos : 0 < M := Int.mul_pos hnu hnv
  have hA_pos : 0 < A := Int.mul_pos (by omega) (Int.mul_pos hu2 hv2)
  have hA2 : 9 * M ≤ A * A := by
    have hm := Int.mul_le_mul hcu hcv (by omega) (by omega)
    dsimp [M, A]; grind
  have hB2 : B * B ≤ M := by
    have hrest_u : 4 * (u.x0 * u.x0 + u.x1 * u.x1 + u.x3 * u.x3) ≤ dot4 u u := by
      unfold dot4 at hcu ⊢; omega
    have hrest_v : 4 * (v.x0 * v.x0 + v.x1 * v.x1 + v.x3 * v.x3) ≤ dot4 v v := by
      unfold dot4 at hcv ⊢; omega
    have hcs3 : (u.x0 * v.x0 + u.x1 * v.x1 + u.x3 * v.x3) *
                (u.x0 * v.x0 + u.x1 * v.x1 + u.x3 * v.x3) ≤
                (u.x0 * u.x0 + u.x1 * u.x1 + u.x3 * u.x3) *
                (v.x0 * v.x0 + v.x1 * v.x1 + v.x3 * v.x3) := by
      have hlag :
          (u.x0 * u.x0 + u.x1 * u.x1 + u.x3 * u.x3) *
            (v.x0 * v.x0 + v.x1 * v.x1 + v.x3 * v.x3) -
          (u.x0 * v.x0 + u.x1 * v.x1 + u.x3 * v.x3) *
            (u.x0 * v.x0 + u.x1 * v.x1 + u.x3 * v.x3) =
          (u.x0 * v.x1 - u.x1 * v.x0) * (u.x0 * v.x1 - u.x1 * v.x0) +
          (u.x0 * v.x3 - u.x3 * v.x0) * (u.x0 * v.x3 - u.x3 * v.x0) +
          (u.x1 * v.x3 - u.x3 * v.x1) * (u.x1 * v.x3 - u.x3 * v.x1) := by grind
      have := sq_nonneg' (u.x0 * v.x1 - u.x1 * v.x0)
      have := sq_nonneg' (u.x0 * v.x3 - u.x3 * v.x0)
      have := sq_nonneg' (u.x1 * v.x3 - u.x3 * v.x1)
      omega
    have hm := Int.mul_le_mul hrest_u hrest_v
      (by have := sq_nonneg' v.x0; have := sq_nonneg' v.x1; have := sq_nonneg' v.x3; omega)
      (by omega)
    dsimp [B, M]; grind
  have h4dot : 4 * dot4 u v = A + B := by unfold dot4; dsimp [A, B]; grind
  rcases Int.le_total 0 B with hBpos | hBneg
  · have hsum_pos : 0 < A + B := by omega
    have hsq : A * A ≤ (A + B) * (A + B) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    have : (A + B) * (A + B) = 16 * (dot4 u v * dot4 u v) := by rw [← h4dot]; grind
    omega
  · let C : Int := -B
    have hC_ge : 0 ≤ C := by dsimp [C]; omega
    have hC2 : C * C ≤ M := by dsimp [C]; grind
    have hAC_bds := abs_bounds_of_sq_le' A (3 * C) (by omega) (by grind)
    have hX_pos : 0 < A - C := by
      rcases Int.lt_or_eq_of_le hC_ge with hCpos | hC0
      · omega
      · have hz : C = 0 := hC0.symm
        omega
    have hX_sq : 4 * M ≤ (A - C) * (A - C) := by
      rcases Int.le_total (4 * M) ((A - C) * (A - C)) with hok | hbad
      · exact hok
      · rcases Int.lt_or_eq_of_le hbad with hlt | heq
        · have hXC_sq : ((A - C) * C) * ((A - C) * C) < (2 * M) * (2 * M) := by
            have h1 : (A - C) * (A - C) * (C * C) ≤ (A - C) * (A - C) * M :=
              Int.mul_le_mul_of_nonneg_left hC2 (sq_nonneg' (A - C))
            have h2 : (A - C) * (A - C) * M < (4 * M) * M :=
              Int.mul_lt_mul_of_pos_right hlt hM_pos
            grind
          have hXC_lt : (A - C) * C < 2 * M := by
            rcases Int.le_total (2 * M) ((A - C) * C) with hge | hlt'
            · have := Int.mul_le_mul hge hge (by omega) (Int.mul_nonneg (by omega) hC_ge)
              omega
            · rcases Int.lt_or_eq_of_le hlt' with hlt'' | heq'
              · exact hlt''
              · rw [heq'] at hXC_sq; omega
          have hA_exp : A * A = (A - C) * (A - C) + 2 * ((A - C) * C) + C * C := by grind
          omega
        · omega
    refine ⟨by omega, ?_⟩
    have : (A - C) * (A - C) = 16 * (dot4 u v * dot4 u v) := by
      have hAC : A - C = 4 * dot4 u v := by dsimp [C]; omega
      rw [hAC]; grind
    omega

theorem degenerate_lorentz_2_1_1_nine_part_universal_barrier
    (l1 l2 mu4 : Int)
    (hl2 : 0 < l2) (hl1 : l2 ≤ l1) (hmu4 : 0 < mu4)
    (u v : Vec4Z)
    (hu : l1 * (u.x0 * u.x0) + l2 * (u.x1 * u.x1) = mu4 * (u.x3 * u.x3))
    (hv : l1 * (v.x0 * v.x0) + l2 * (v.x1 * v.x1) = mu4 * (v.x3 * v.x3))
    (hnu : 0 < dot4 u u) (hnv : 0 < dot4 v v) :
    ((3 * dot4 u u ≤ 4 * (u.x2 * u.x2) ∧ 3 * dot4 v v ≤ 4 * (v.x2 * v.x2) ∧
      0 < u.x2 ∧ 0 < v.x2) →
      0 < dot4 u v ∧ dot4 u u * dot4 v v ≤ 4 * (dot4 u v * dot4 u v)) ∧
    ((4 * (u.x2 * u.x2) < 3 * dot4 u u ∧ 4 * (v.x2 * v.x2) < 3 * dot4 v v) →
      u.x3 ≠ 0 ∧ v.x3 ≠ 0 ∧
      ((0 < u.x3 ∧ 0 < v.x3 ∧ octant3 u = octant3 v) →
        0 < dot4 u v ∧
        (l2 * l2) * (dot4 u u * dot4 v v) ≤
          16 * ((l2 + mu4) * (l2 + mu4)) * (dot4 u v * dot4 u v))) := by
  constructor
  · intro ⟨hcu, hcv, hu2, hv2⟩
    exact polar_cap_barrier u v hnu hnv hcu hcv hu2 hv2
  · intro ⟨hcu, hcv⟩
    have hu3_ne : u.x3 ≠ 0 := by
      intro hz
      have hu0 : l1 * (u.x0 * u.x0) + l2 * (u.x1 * u.x1) = 0 := by simp [hz] at hu; exact hu
      have h0 : 0 ≤ l1 * (u.x0 * u.x0) := Int.mul_nonneg (by omega) (sq_nonneg' u.x0)
      have h1 : 0 ≤ l2 * (u.x1 * u.x1) := Int.mul_nonneg (by omega) (sq_nonneg' u.x1)
      have h0z : l1 * (u.x0 * u.x0) = 0 := by omega
      have h1z : l2 * (u.x1 * u.x1) = 0 := by omega
      have hx0 : u.x0 * u.x0 = 0 := by
        rcases Int.lt_or_eq_of_le (sq_nonneg' u.x0) with hpos | heq
        · have := Int.mul_pos (by omega : 0 < l1) hpos; omega
        · exact heq.symm
      have hx1 : u.x1 * u.x1 = 0 := by
        rcases Int.lt_or_eq_of_le (sq_nonneg' u.x1) with hpos | heq
        · have := Int.mul_pos (by omega : 0 < l2) hpos; omega
        · exact heq.symm
      have := sq_nonneg' u.x2
      unfold dot4 at hcu
      rw [hx0, hx1, hz] at hcu
      simp at hcu
      omega
    have hv3_ne : v.x3 ≠ 0 := by
      intro hz
      have hv0 : l1 * (v.x0 * v.x0) + l2 * (v.x1 * v.x1) = 0 := by simp [hz] at hv; exact hv
      have h0 : 0 ≤ l1 * (v.x0 * v.x0) := Int.mul_nonneg (by omega) (sq_nonneg' v.x0)
      have h1 : 0 ≤ l2 * (v.x1 * v.x1) := Int.mul_nonneg (by omega) (sq_nonneg' v.x1)
      have h0z : l1 * (v.x0 * v.x0) = 0 := by omega
      have h1z : l2 * (v.x1 * v.x1) = 0 := by omega
      have hx0 : v.x0 * v.x0 = 0 := by
        rcases Int.lt_or_eq_of_le (sq_nonneg' v.x0) with hpos | heq
        · have := Int.mul_pos (by omega : 0 < l1) hpos; omega
        · exact heq.symm
      have hx1 : v.x1 * v.x1 = 0 := by
        rcases Int.lt_or_eq_of_le (sq_nonneg' v.x1) with hpos | heq
        · have := Int.mul_pos (by omega : 0 < l2) hpos; omega
        · exact heq.symm
      have := sq_nonneg' v.x2
      unfold dot4 at hcv
      rw [hx0, hx1, hz] at hcv
      simp at hcv
      omega
    refine ⟨hu3_ne, hv3_ne, ?_⟩
    intro ⟨hu3, hv3, hOct⟩
    have hu_rem : dot4 u u ≤ 4 * (u.x0 * u.x0 + u.x1 * u.x1 + u.x3 * u.x3) := by
      unfold dot4 at hcu ⊢; omega
    have hv_rem : dot4 v v ≤ 4 * (v.x0 * v.x0 + v.x1 * v.x1 + v.x3 * v.x3) := by
      unfold dot4 at hcv ⊢; omega
    have hu_ge : l2 * (u.x0 * u.x0 + u.x1 * u.x1) ≤ mu4 * (u.x3 * u.x3) := by
      have h0 := Int.mul_le_mul_of_nonneg_right hl1 (sq_nonneg' u.x0)
      grind
    have hv_ge : l2 * (v.x0 * v.x0 + v.x1 * v.x1) ≤ mu4 * (v.x3 * v.x3) := by
      have h0 := Int.mul_le_mul_of_nonneg_right hl1 (sq_nonneg' v.x0)
      grind
    have hu_norm : l2 * dot4 u u ≤ 4 * (l2 + mu4) * (u.x3 * u.x3) := by
      have := Int.mul_le_mul_of_nonneg_left hu_rem (by omega : 0 ≤ l2)
      grind
    have hv_norm : l2 * dot4 v v ≤ 4 * (l2 + mu4) * (v.x3 * v.x3) := by
      have := Int.mul_le_mul_of_nonneg_left hv_rem (by omega : 0 ≤ l2)
      grind
    have hmul := Int.mul_le_mul hu_norm hv_norm
      (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (sq_nonneg' u.x3))
    have h33_pos : 0 < u.x3 * v.x3 := Int.mul_pos hu3 hv3
    have hdot_ge : u.x3 * v.x3 ≤ dot4 u v := octant3_dot_ge_x3 u v hOct
    have hdot_sq : (u.x3 * v.x3) * (u.x3 * v.x3) ≤ dot4 u v * dot4 u v :=
      Int.mul_le_mul hdot_ge hdot_ge (by omega) (by omega)
    have hstep := Int.mul_le_mul_of_nonneg_left hdot_sq
      (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (sq_nonneg' (l2 + mu4)))
    refine ⟨by omega, ?_⟩
    grind

#print axioms type_b_pi4_coatom_40_split
#print axioms clifford_pythagorean_nine_sector_universal_barrier
#print axioms shifted_isotropic_quadrant4_universal_barrier
#print axioms lorentz_3_1_eight_octant_universal_barrier
#print axioms degenerate_lorentz_2_1_1_nine_part_universal_barrier
