import BorsukProjectorSeparation

/-
  BorsukObliqueProjectionBarrier.lean
  Standalone zero-Mathlib Lean 4.37.1 theorem proving the universal 8D oblique
  hyperplane projection barrier for the 24 Peres rays in (Z^9, G_9):

  For EVERY nonzero traceless symmetric normal vector m in Z^9 (dotG9 m m > 0),
  the coordinate orthogonal tetrad (0, 1, 2, 3) yields an orthogonal edge (u, v)
  whose projected squared distance satisfies BOTH:
    * 5 * projNumG9 m u v >= 144 * dotG9 m m > 120 * dotG9 m m   (28.8 > 24)
    * 9 * projNumG9 m u v >= 256 * dotG9 m m > 216 * dotG9 m m   (256/9 > 24)
  Since every non-orthogonal pair among the 24 Peres rays has squared distance
  at most 24 in 9D (and orthogonal projection never increases distance), NO
  oblique projection R^9 -> R^8 can promote any non-orthogonal pair into the
  8D diameter graph. Hence the fixed 5-coloring of Peres-24 remains valid for
  every diameter graph of every oblique 8D projection (chi <= 5 <= 9).

  Note: BorsukProjectorSeparation.lean remains completely unmodified (frozen).
  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- 1. Squared distance and scaled 8D orthogonal projection numerator in (Z^9, G_9)
-- ===========================================================================

def dist2G9 (u w : Vec9Z) : Int :=
  dotG9 (sub9 u w) (sub9 u w)

def projNumG9 (m : Vec9Z) (i j : Nat) : Int :=
  let dv := dotG9 (getPt9 i) m - dotG9 (getPt9 j) m
  dotG9 m m * dist2G9 (getPt9 i) (getPt9 j) - dv * dv

-- ===========================================================================
-- 2. Universal algebraic sum-of-squares bound on any sorted 4-tuple
-- ===========================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem dotG9_nonneg (m : Vec9Z) : 0 ≤ dotG9 m m := by
  unfold dotG9
  have h0 := sq_nonneg_int m.c0
  have h1 := sq_nonneg_int m.c1
  have h2 := sq_nonneg_int m.c2
  have h3 := sq_nonneg_int m.c3
  have h4 := sq_nonneg_int m.c4
  have h5 := sq_nonneg_int m.c5
  have h6 := sq_nonneg_int m.c6
  have h7 := sq_nonneg_int m.c7
  have h8 := sq_nonneg_int m.c8
  omega

private theorem lagrange_4_identity (a b c d : Int) :
    4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d) =
      (b - a) * (b - a) + (c - b) * (c - b) + (d - c) * (d - c) +
      (c - a) * (c - a) + (d - b) * (d - b) + (d - a) * (d - a) := by
  grind

private theorem six_gaps_sos_identity (μ r1 r2 r3 : Int) :
    (μ + r1) * (μ + r1) + (μ + r2) * (μ + r2) + (μ + r3) * (μ + r3) +
    (2 * μ + r1 + r2) * (2 * μ + r1 + r2) +
    (2 * μ + r2 + r3) * (2 * μ + r2 + r3) +
    (3 * μ + r1 + r2 + r3) * (3 * μ + r1 + r2 + r3) -
    20 * (μ * μ) =
      12 * (μ * r1) + 16 * (μ * r2) + 12 * (μ * r3) +
      r1 * r1 + r2 * r2 + r3 * r3 +
      (r1 + r2) * (r1 + r2) + (r2 + r3) * (r2 + r3) +
      (r1 + r2 + r3) * (r1 + r2 + r3) := by
  grind

theorem tetrad_sorted_min_gap_bound (a b c d μ : Int)
    (_hab : a ≤ b) (_hbc : b ≤ c) (_hcd : c ≤ d)
    (hμ0 : 0 ≤ μ) (h1 : μ ≤ b - a) (h2 : μ ≤ c - b) (h3 : μ ≤ d - c) :
    20 * (μ * μ) ≤
      4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d) := by
  let r1 : Int := b - a - μ
  let r2 : Int := c - b - μ
  let r3 : Int := d - c - μ
  have hr1 : 0 ≤ r1 := by omega
  have hr2 : 0 ≤ r2 := by omega
  have hr3 : 0 ≤ r3 := by omega
  have hba : b - a = μ + r1 := by omega
  have hcb : c - b = μ + r2 := by omega
  have hdc : d - c = μ + r3 := by omega
  have hca : c - a = 2 * μ + r1 + r2 := by omega
  have hdb : d - b = 2 * μ + r2 + r3 := by omega
  have hda : d - a = 3 * μ + r1 + r2 + r3 := by omega
  have hLag := lagrange_4_identity a b c d
  have hSos := six_gaps_sos_identity μ r1 r2 r3
  have hm1 : 0 ≤ μ * r1 := Int.mul_nonneg hμ0 hr1
  have hm2 : 0 ≤ μ * r2 := Int.mul_nonneg hμ0 hr2
  have hm3 : 0 ≤ μ * r3 := Int.mul_nonneg hμ0 hr3
  have hs1 := sq_nonneg_int r1
  have hs2 := sq_nonneg_int r2
  have hs3 := sq_nonneg_int r3
  have hs12 := sq_nonneg_int (r1 + r2)
  have hs23 := sq_nonneg_int (r2 + r3)
  have hs123 := sq_nonneg_int (r1 + r2 + r3)
  rw [hLag, hba, hcb, hdc, hca, hdb, hda]
  omega

-- ===========================================================================
-- 3. Coordinate orthogonal tetrad (0, 1, 2, 3) Gram identity in (Z^9, G_9)
-- ===========================================================================

private theorem pt0_eq : getPt9 0 = ⟨2, 2, 2, 0, 0, 0, 0, 0, 0⟩ := by decide
private theorem pt1_eq : getPt9 1 = ⟨2, -2, -2, 0, 0, 0, 0, 0, 0⟩ := by decide
private theorem pt2_eq : getPt9 2 = ⟨-2, 2, -2, 0, 0, 0, 0, 0, 0⟩ := by decide
private theorem pt3_eq : getPt9 3 = ⟨-2, -2, 2, 0, 0, 0, 0, 0, 0⟩ := by decide

private theorem peres_coord_tetrad_sum_zero (m : Vec9Z) :
    dotG9 (getPt9 0) m + dotG9 (getPt9 1) m +
    dotG9 (getPt9 2) m + dotG9 (getPt9 3) m = 0 := by
  rw [pt0_eq, pt1_eq, pt2_eq, pt3_eq]
  simp only [dotG9]
  omega

private theorem peres_coord_tetrad_gram_bound (m : Vec9Z) :
    dotG9 (getPt9 0) m * dotG9 (getPt9 0) m +
    dotG9 (getPt9 1) m * dotG9 (getPt9 1) m +
    dotG9 (getPt9 2) m * dotG9 (getPt9 2) m +
    dotG9 (getPt9 3) m * dotG9 (getPt9 3) m ≤ 16 * dotG9 m m := by
  rw [pt0_eq, pt1_eq, pt2_eq, pt3_eq]
  unfold dotG9
  have hDiff :
      16 * (m.c0 * m.c0 + m.c1 * m.c1 + m.c2 * m.c2 +
            2 * (m.c3 * m.c3 + m.c4 * m.c4 + m.c5 * m.c5 +
                 m.c6 * m.c6 + m.c7 * m.c7 + m.c8 * m.c8)) -
      ((2 * m.c0 + 2 * m.c1 + 2 * m.c2) * (2 * m.c0 + 2 * m.c1 + 2 * m.c2) +
       (2 * m.c0 - 2 * m.c1 - 2 * m.c2) * (2 * m.c0 - 2 * m.c1 - 2 * m.c2) +
       (-2 * m.c0 + 2 * m.c1 - 2 * m.c2) * (-2 * m.c0 + 2 * m.c1 - 2 * m.c2) +
       (-2 * m.c0 - 2 * m.c1 + 2 * m.c2) * (-2 * m.c0 - 2 * m.c1 + 2 * m.c2)) =
      32 * (m.c3 * m.c3 + m.c4 * m.c4 + m.c5 * m.c5 +
            m.c6 * m.c6 + m.c7 * m.c7 + m.c8 * m.c8) := by
    grind
  have h3 := sq_nonneg_int m.c3
  have h4 := sq_nonneg_int m.c4
  have h5 := sq_nonneg_int m.c5
  have h6 := sq_nonneg_int m.c6
  have h7 := sq_nonneg_int m.c7
  have h8 := sq_nonneg_int m.c8
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.neg_mul]
  grind

-- ===========================================================================
-- 4. 5-comparator sorting network selecting the tightest orthogonal tetrad edge
-- ===========================================================================

private def swapPair (x y : Nat × Int) : (Nat × Int) × (Nat × Int) :=
  if x.2 ≤ y.2 then (x, y) else (y, x)

private def sort4 (p0 p1 p2 p3 : Nat × Int) :
    (Nat × Int) × (Nat × Int) × (Nat × Int) × (Nat × Int) :=
  let (a0, a1) := swapPair p0 p1
  let (a2, a3) := swapPair p2 p3
  let (b0, b2) := swapPair a0 a2
  let (b1, b3) := swapPair a1 a3
  let (c1, c2) := swapPair b1 b2
  (b0, c1, c2, b3)

private theorem swapPair_le (x y : Nat × Int) :
    (swapPair x y).1.2 ≤ (swapPair x y).2.2 := by
  unfold swapPair
  by_cases h : x.2 ≤ y.2 <;> simp [h] <;> omega

private theorem swapPair_sum (x y : Nat × Int) :
    (swapPair x y).1.2 + (swapPair x y).2.2 = x.2 + y.2 := by
  unfold swapPair
  by_cases h : x.2 ≤ y.2 <;> simp [h] <;> omega

private theorem swapPair_sum_sq (x y : Nat × Int) :
    (swapPair x y).1.2 * (swapPair x y).1.2 + (swapPair x y).2.2 * (swapPair x y).2.2 =
      x.2 * x.2 + y.2 * y.2 := by
  unfold swapPair
  by_cases h : x.2 ≤ y.2 <;> simp [h] <;> omega

private theorem swapPair_mem (x y : Nat × Int) :
    ((swapPair x y).1 = x ∧ (swapPair x y).2 = y) ∨
    ((swapPair x y).1 = y ∧ (swapPair x y).2 = x) := by
  unfold swapPair
  by_cases h : x.2 ≤ y.2
  · left; simp [h]
  · right; simp [h]

private theorem sort4_sorted (p0 p1 p2 p3 : Nat × Int) :
    let (q0, q1, q2, q3) := sort4 p0 p1 p2 p3
    q0.2 ≤ q1.2 ∧ q1.2 ≤ q2.2 ∧ q2.2 ≤ q3.2 := by
  unfold sort4
  dsimp only
  have hA1 := swapPair_le p0 p1
  have hA2 := swapPair_le p2 p3
  have hB02 := swapPair_le (swapPair p0 p1).1 (swapPair p2 p3).1
  have hB13 := swapPair_le (swapPair p0 p1).2 (swapPair p2 p3).2
  have hC12 := swapPair_le (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                          (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
  have mB02 := swapPair_mem (swapPair p0 p1).1 (swapPair p2 p3).1
  have mB13 := swapPair_mem (swapPair p0 p1).2 (swapPair p2 p3).2
  have mC12 := swapPair_mem (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                          (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
  rcases mB02 with ⟨hb0, hb2⟩ | ⟨hb0, hb2⟩ <;>
  rcases mB13 with ⟨hb1, hb3⟩ | ⟨hb1, hb3⟩
  all_goals
    simp only [hb0, hb1, hb2, hb3] at mC12 hC12 hB02 hB13 ⊢
    rcases mC12 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
    simp only [hc1, hc2] at hC12 ⊢ <;> omega

private theorem sort4_sum (p0 p1 p2 p3 : Nat × Int) :
    let (q0, q1, q2, q3) := sort4 p0 p1 p2 p3
    q0.2 + q1.2 + q2.2 + q3.2 = p0.2 + p1.2 + p2.2 + p3.2 := by
  unfold sort4
  dsimp only
  have := swapPair_sum p0 p1
  have := swapPair_sum p2 p3
  have := swapPair_sum (swapPair p0 p1).1 (swapPair p2 p3).1
  have := swapPair_sum (swapPair p0 p1).2 (swapPair p2 p3).2
  have := swapPair_sum (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                       (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
  omega

private theorem sort4_sum_sq (p0 p1 p2 p3 : Nat × Int) :
    let (q0, q1, q2, q3) := sort4 p0 p1 p2 p3
    q0.2 * q0.2 + q1.2 * q1.2 + q2.2 * q2.2 + q3.2 * q3.2 =
      p0.2 * p0.2 + p1.2 * p1.2 + p2.2 * p2.2 + p3.2 * p3.2 := by
  unfold sort4
  dsimp only
  have := swapPair_sum_sq p0 p1
  have := swapPair_sum_sq p2 p3
  have := swapPair_sum_sq (swapPair p0 p1).1 (swapPair p2 p3).1
  have := swapPair_sum_sq (swapPair p0 p1).2 (swapPair p2 p3).2
  have := swapPair_sum_sq (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                          (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
  omega

private theorem sort4_all_prop (P : Nat × Int → Prop) (p0 p1 p2 p3 : Nat × Int)
    (h0 : P p0) (h1 : P p1) (h2 : P p2) (h3 : P p3) :
    let (q0, q1, q2, q3) := sort4 p0 p1 p2 p3
    P q0 ∧ P q1 ∧ P q2 ∧ P q3 := by
  unfold sort4
  dsimp only
  have sA1 : P (swapPair p0 p1).1 ∧ P (swapPair p0 p1).2 := by
    rcases swapPair_mem p0 p1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨h0, h1⟩
    · exact ⟨h1, h0⟩
  have sA2 : P (swapPair p2 p3).1 ∧ P (swapPair p2 p3).2 := by
    rcases swapPair_mem p2 p3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h2⟩
  have sB02 : P (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).1 ∧
              P (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2 := by
    rcases swapPair_mem (swapPair p0 p1).1 (swapPair p2 p3).1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨sA1.1, sA2.1⟩
    · exact ⟨sA2.1, sA1.1⟩
  have sB13 : P (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1 ∧
              P (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).2 := by
    rcases swapPair_mem (swapPair p0 p1).2 (swapPair p2 p3).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨sA1.2, sA2.2⟩
    · exact ⟨sA2.2, sA1.2⟩
  have sC12 : P (swapPair (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                          (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2).1 ∧
              P (swapPair (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                          (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2).2 := by
    rcases swapPair_mem (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
                        (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨sB13.1, sB02.2⟩
    · exact ⟨sB02.2, sB13.1⟩
  exact ⟨sB02.1, sC12.1, sC12.2, sB13.2⟩

private theorem swapPair_fst_ne (x y : Nat × Int) (h : x.1 ≠ y.1) :
    (swapPair x y).1.1 ≠ (swapPair x y).2.1 := by
  rcases swapPair_mem x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact h
  · exact fun heq => h heq.symm

private theorem swapPair_ne_other (x y z : Nat × Int) (hx : x.1 ≠ z.1) (hy : y.1 ≠ z.1) :
    (swapPair x y).1.1 ≠ z.1 ∧ (swapPair x y).2.1 ≠ z.1 := by
  rcases swapPair_mem x y with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

private theorem swapPair_pair_ne (a b c d : Nat × Int)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) :
    (swapPair a b).1.1 ≠ (swapPair c d).1.1 ∧
    (swapPair a b).1.1 ≠ (swapPair c d).2.1 ∧
    (swapPair a b).2.1 ≠ (swapPair c d).1.1 ∧
    (swapPair a b).2.1 ≠ (swapPair c d).2.1 := by
  have h1 := swapPair_ne_other a b c hac hbc
  have h2 := swapPair_ne_other a b d had hbd
  have h3 := swapPair_ne_other c d (swapPair a b).1 (fun e => h1.1 e.symm) (fun e => h2.1 e.symm)
  have h4 := swapPair_ne_other c d (swapPair a b).2 (fun e => h1.2 e.symm) (fun e => h2.2 e.symm)
  exact ⟨fun e => h3.1 e.symm, fun e => h3.2 e.symm, fun e => h4.1 e.symm, fun e => h4.2 e.symm⟩

private theorem sort4_nodup_idx (p0 p1 p2 p3 : Nat × Int)
    (h01 : p0.1 ≠ p1.1) (h02 : p0.1 ≠ p2.1) (h03 : p0.1 ≠ p3.1)
    (h12 : p1.1 ≠ p2.1) (h13 : p1.1 ≠ p3.1) (h23 : p2.1 ≠ p3.1) :
    let (q0, q1, q2, q3) := sort4 p0 p1 p2 p3
    q0.1 ≠ q1.1 ∧ q1.1 ≠ q2.1 ∧ q2.1 ≠ q3.1 := by
  unfold sort4
  dsimp only
  have hA1 := swapPair_fst_ne p0 p1 h01
  have hA2 := swapPair_fst_ne p2 p3 h23
  have hCross := swapPair_pair_ne p0 p1 p2 p3 h02 h03 h12 h13
  have hB02 := swapPair_fst_ne (swapPair p0 p1).1 (swapPair p2 p3).1 hCross.1
  have hB13 := swapPair_fst_ne (swapPair p0 p1).2 (swapPair p2 p3).2 hCross.2.2.2
  have hBC := swapPair_pair_ne
    (swapPair p0 p1).1 (swapPair p2 p3).1
    (swapPair p0 p1).2 (swapPair p2 p3).2
    hA1 hCross.2.1 (fun e => hCross.2.2.1 e.symm) hA2
  have hC12 := swapPair_fst_ne
    (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
    (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
    (fun e => hBC.2.2.1 e.symm)
  have hQ0 := swapPair_ne_other
    (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
    (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
    (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).1
    (fun e => hBC.1 e.symm) (fun e => hB02 e.symm)
  have hQ3 := swapPair_ne_other
    (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).1
    (swapPair (swapPair p0 p1).1 (swapPair p2 p3).1).2
    (swapPair (swapPair p0 p1).2 (swapPair p2 p3).2).2
    hB13 hBC.2.2.2
  exact ⟨fun e => hQ0.1 e.symm, hC12, hQ3.2⟩

def bestTetradEdge (m : Vec9Z) : Nat × Nat :=
  let (q0, q1, q2, q3) := sort4
    (0, dotG9 (getPt9 0) m)
    (1, dotG9 (getPt9 1) m)
    (2, dotG9 (getPt9 2) m)
    (3, dotG9 (getPt9 3) m)
  let g1 := q1.2 - q0.2
  let g2 := q2.2 - q1.2
  let g3 := q3.2 - q2.2
  if g1 ≤ g2 && g1 ≤ g3 then (q0.1, q1.1)
  else if g2 ≤ g3 then (q1.1, q2.1)
  else (q2.1, q3.1)

-- ===========================================================================
-- 5. Finite Peres-24 kernel helpers (non-orthogonal distance <= 24, tetrad = 32)
-- ===========================================================================

private theorem peres_tetrad_edge_props_bool :
    ((List.range 4).all fun u =>
      (List.range 4).all fun v =>
        if u != v then
          dot4 (getRay u) (getRay v) == 0 && dist2G9 (getPt9 u) (getPt9 v) == 32
        else true) = true := by
  decide

private theorem peres_tetrad_edge_props (u v : Nat) (hu : u < 4) (hv : v < 4) (hne : u ≠ v) :
    dot4 (getRay u) (getRay v) = 0 ∧ dist2G9 (getPt9 u) (getPt9 v) = 32 := by
  have hAll := peres_tetrad_edge_props_bool
  rw [List.all_eq_true] at hAll
  have hU := hAll u (List.mem_range.mpr hu)
  rw [List.all_eq_true] at hU
  have hV := hU v (List.mem_range.mpr hv)
  have hNeB : (u != v) = true := by simpa using hne
  simp only [hNeB, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hV
  exact hV

private theorem peres_non_orth_dist2_le_24_bool :
    ((List.range 24).all fun i =>
      (List.range 24).all fun j =>
        if dot4 (getRay i) (getRay j) != 0 then
          dist2G9 (getPt9 i) (getPt9 j) <= 24
        else true) = true := by
  decide

private theorem peres_non_orth_dist2_le_24 (i j : Nat) (hi : i < 24) (hj : j < 24)
    (hno : dot4 (getRay i) (getRay j) ≠ 0) :
    dist2G9 (getPt9 i) (getPt9 j) ≤ 24 := by
  have hAll := peres_non_orth_dist2_le_24_bool
  rw [List.all_eq_true] at hAll
  have hI := hAll i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hI
  have hJ := hI j (List.mem_range.mpr hj)
  have hNoB : (dot4 (getRay i) (getRay j) != 0) = true := by simpa using hno
  simp only [hNoB, ↓reduceIte, decide_eq_true_eq] at hJ
  exact hJ

private theorem peres_five_coloring_valid_bool :
    ((List.range 24).all fun i =>
      (List.range 24).all fun j =>
        if dot4 (getRay i) (getRay j) == 0 then
          getCol i != getCol j
        else true) = true := by
  decide

private theorem peres_five_coloring_valid (i j : Nat) (hi : i < 24) (hj : j < 24)
    (horth : dot4 (getRay i) (getRay j) = 0) :
    getCol i ≠ getCol j := by
  have hAll := peres_five_coloring_valid_bool
  rw [List.all_eq_true] at hAll
  have hI := hAll i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at hI
  have hJ := hI j (List.mem_range.mpr hj)
  have hOrthB : (dot4 (getRay i) (getRay j) == 0) = true := by simpa using horth
  simp only [hOrthB, ↓reduceIte, bne_iff_ne] at hJ
  exact hJ

-- ===========================================================================
-- 6. Theorem 7: Universal Oblique 8D Projection Barrier over ALL m != 0
-- ===========================================================================

theorem peres_8d_universal_oblique_projection_barrier (m : Vec9Z) (hpos : 0 < dotG9 m m) :
    let (u, v) := bestTetradEdge m
    u < 4 ∧ v < 4 ∧ u ≠ v ∧
    dot4 (getRay u) (getRay v) = 0 ∧
    dist2G9 (getPt9 u) (getPt9 v) = 32 ∧
    5 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
         (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 16 * dotG9 m m ∧
    9 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
         (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 32 * dotG9 m m ∧
    144 * dotG9 m m ≤ 5 * projNumG9 m u v ∧
    120 * dotG9 m m < 144 * dotG9 m m ∧
    256 * dotG9 m m ≤ 9 * projNumG9 m u v ∧
    216 * dotG9 m m < 256 * dotG9 m m ∧
    (∀ i j : Nat, i < 24 → j < 24 → dot4 (getRay i) (getRay j) ≠ 0 →
      projNumG9 m i j ≤ 24 * dotG9 m m ∧ projNumG9 m i j < projNumG9 m u v) ∧
    (∀ i j : Nat, i < 24 → j < 24 → projNumG9 m u v ≤ projNumG9 m i j →
      dot4 (getRay i) (getRay j) = 0 ∧ getCol i ≠ getCol j) := by
  let p0 : Nat × Int := (0, dotG9 (getPt9 0) m)
  let p1 : Nat × Int := (1, dotG9 (getPt9 1) m)
  let p2 : Nat × Int := (2, dotG9 (getPt9 2) m)
  let p3 : Nat × Int := (3, dotG9 (getPt9 3) m)
  have hSorted := sort4_sorted p0 p1 p2 p3
  have hSumEq := sort4_sum p0 p1 p2 p3
  have hSumSqEq := sort4_sum_sq p0 p1 p2 p3
  have hP := sort4_all_prop (fun x => x.1 < 4 ∧ x.2 = dotG9 (getPt9 x.1) m)
    p0 p1 p2 p3
    ⟨by simp [p0], rfl⟩ ⟨by simp [p1], rfl⟩ ⟨by simp [p2], rfl⟩ ⟨by simp [p3], rfl⟩
  have hNodup := sort4_nodup_idx p0 p1 p2 p3
    (by simp [p0, p1]) (by simp [p0, p2]) (by simp [p0, p3])
    (by simp [p1, p2]) (by simp [p1, p3]) (by simp [p2, p3])
  have hSum0 := peres_coord_tetrad_sum_zero m
  have hGram := peres_coord_tetrad_gram_bound m
  have hCore : ∀ (q0 q1 q2 q3 : Nat × Int),
      q0.2 ≤ q1.2 → q1.2 ≤ q2.2 → q2.2 ≤ q3.2 →
      q0.2 + q1.2 + q2.2 + q3.2 = 0 →
      q0.2 * q0.2 + q1.2 * q1.2 + q2.2 * q2.2 + q3.2 * q3.2 ≤ 16 * dotG9 m m →
      (q0.1 < 4 ∧ q0.2 = dotG9 (getPt9 q0.1) m) →
      (q1.1 < 4 ∧ q1.2 = dotG9 (getPt9 q1.1) m) →
      (q2.1 < 4 ∧ q2.2 = dotG9 (getPt9 q2.1) m) →
      (q3.1 < 4 ∧ q3.2 = dotG9 (getPt9 q3.1) m) →
      q0.1 ≠ q1.1 → q1.1 ≠ q2.1 → q2.1 ≠ q3.1 →
      let g1 := q1.2 - q0.2
      let g2 := q2.2 - q1.2
      let g3 := q3.2 - q2.2
      let uv := if g1 ≤ g2 && g1 ≤ g3 then (q0.1, q1.1)
                else if g2 ≤ g3 then (q1.1, q2.1)
                else (q2.1, q3.1)
      let u := uv.1
      let v := uv.2
      u < 4 ∧ v < 4 ∧ u ≠ v ∧
      dot4 (getRay u) (getRay v) = 0 ∧
      dist2G9 (getPt9 u) (getPt9 v) = 32 ∧
      5 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
           (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 16 * dotG9 m m ∧
      9 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
           (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 32 * dotG9 m m ∧
      144 * dotG9 m m ≤ 5 * projNumG9 m u v ∧
      120 * dotG9 m m < 144 * dotG9 m m ∧
      256 * dotG9 m m ≤ 9 * projNumG9 m u v ∧
      216 * dotG9 m m < 256 * dotG9 m m ∧
      (∀ i j : Nat, i < 24 → j < 24 → dot4 (getRay i) (getRay j) ≠ 0 →
        projNumG9 m i j ≤ 24 * dotG9 m m ∧ projNumG9 m i j < projNumG9 m u v) ∧
      (∀ i j : Nat, i < 24 → j < 24 → projNumG9 m u v ≤ projNumG9 m i j →
        dot4 (getRay i) (getRay j) = 0 ∧ getCol i ≠ getCol j) := by
    intro q0 q1 q2 q3 hs01 hs12 hs23 hq0 hqGram hp0 hp1 hp2 hp3 hn01 hn12 hn23
    have hPick : ∀ (u v : Nat) (μ : Int),
        u < 4 → v < 4 → u ≠ v →
        0 ≤ μ → μ ≤ q1.2 - q0.2 → μ ≤ q2.2 - q1.2 → μ ≤ q3.2 - q2.2 →
        (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
          (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) = μ * μ →
        u < 4 ∧ v < 4 ∧ u ≠ v ∧
        dot4 (getRay u) (getRay v) = 0 ∧
        dist2G9 (getPt9 u) (getPt9 v) = 32 ∧
        5 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
             (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 16 * dotG9 m m ∧
        9 * ((dotG9 (getPt9 u) m - dotG9 (getPt9 v) m) *
             (dotG9 (getPt9 u) m - dotG9 (getPt9 v) m)) ≤ 32 * dotG9 m m ∧
        144 * dotG9 m m ≤ 5 * projNumG9 m u v ∧
        120 * dotG9 m m < 144 * dotG9 m m ∧
        256 * dotG9 m m ≤ 9 * projNumG9 m u v ∧
        216 * dotG9 m m < 256 * dotG9 m m ∧
        (∀ i j : Nat, i < 24 → j < 24 → dot4 (getRay i) (getRay j) ≠ 0 →
          projNumG9 m i j ≤ 24 * dotG9 m m ∧ projNumG9 m i j < projNumG9 m u v) ∧
        (∀ i j : Nat, i < 24 → j < 24 → projNumG9 m u v ≤ projNumG9 m i j →
          dot4 (getRay i) (getRay j) = 0 ∧ getCol i ≠ getCol j) := by
      intro u v μ hu hv hne hμ0 hμ1 hμ2 hμ3 hdvSq
      have hEdge := peres_tetrad_edge_props u v hu hv hne
      have hGap := tetrad_sorted_min_gap_bound q0.2 q1.2 q2.2 q3.2 μ hs01 hs12 hs23 hμ0 hμ1 hμ2 hμ3
      have hμNonneg : 0 ≤ μ * μ := sq_nonneg_int μ
      have hBound5 : 5 * (μ * μ) ≤ 16 * dotG9 m m := by
        rw [hq0] at hGap
        omega
      have hBound9 : 9 * (μ * μ) ≤ 32 * dotG9 m m := by omega
      have hProj5 : 144 * dotG9 m m ≤ 5 * projNumG9 m u v := by
        unfold projNumG9
        dsimp only
        rw [hEdge.2, hdvSq]
        omega
      have hProj9 : 256 * dotG9 m m ≤ 9 * projNumG9 m u v := by
        unfold projNumG9
        dsimp only
        rw [hEdge.2, hdvSq]
        omega
      have hNoEdge : ∀ i j : Nat, i < 24 → j < 24 → dot4 (getRay i) (getRay j) ≠ 0 →
          projNumG9 m i j ≤ 24 * dotG9 m m ∧ projNumG9 m i j < projNumG9 m u v := by
        intro i j hi hj hno
        have hDist := peres_non_orth_dist2_le_24 i j hi hj hno
        have hMul : dotG9 m m * dist2G9 (getPt9 i) (getPt9 j) ≤ dotG9 m m * 24 :=
          Int.mul_le_mul_of_nonneg_left hDist (by omega)
        have hDv := sq_nonneg_int (dotG9 (getPt9 i) m - dotG9 (getPt9 j) m)
        have hLe24 : projNumG9 m i j ≤ 24 * dotG9 m m := by
          unfold projNumG9
          dsimp only
          omega
        exact ⟨hLe24, by omega⟩
      have hColor : ∀ i j : Nat, i < 24 → j < 24 → projNumG9 m u v ≤ projNumG9 m i j →
          dot4 (getRay i) (getRay j) = 0 ∧ getCol i ≠ getCol j := by
        intro i j hi hj hGe
        have horth : dot4 (getRay i) (getRay j) = 0 := by
          by_cases h : dot4 (getRay i) (getRay j) = 0
          · exact h
          · have hBad := (hNoEdge i j hi hj h).2
            omega
        exact ⟨horth, peres_five_coloring_valid i j hi hj horth⟩
      refine ⟨hu, hv, hne, hEdge.1, hEdge.2, ?_, ?_, hProj5, by omega, hProj9, by omega, hNoEdge, hColor⟩
      · rw [hdvSq]; exact hBound5
      · rw [hdvSq]; exact hBound9
    dsimp only
    split
    · rename_i hCond1
      have h12 : q1.2 - q0.2 ≤ q2.2 - q1.2 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond1
        exact hCond1.1
      have h13 : q1.2 - q0.2 ≤ q3.2 - q2.2 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond1
        exact hCond1.2
      apply hPick q0.1 q1.1 (q1.2 - q0.2) hp0.1 hp1.1 hn01 (by omega) (by omega) h12 h13
      rw [← hp0.2, ← hp1.2]
      grind
    · split
      · rename_i hCond1 hCond2
        have h21 : q2.2 - q1.2 ≤ q1.2 - q0.2 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond1
          omega
        apply hPick q1.1 q2.1 (q2.2 - q1.2) hp1.1 hp2.1 hn12 (by omega) h21 (by omega) hCond2
        rw [← hp1.2, ← hp2.2]
        grind
      · rename_i hCond1 hCond2
        have h31 : q3.2 - q2.2 ≤ q1.2 - q0.2 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond1
          omega
        have h32 : q3.2 - q2.2 ≤ q2.2 - q1.2 := by omega
        apply hPick q2.1 q3.1 (q3.2 - q2.2) hp2.1 hp3.1 hn23 (by omega) h31 h32 (by omega)
        rw [← hp2.2, ← hp3.2]
        grind
  unfold bestTetradEdge
  dsimp only
  have hS := sort4 p0 p1 p2 p3
  cases hs : sort4 p0 p1 p2 p3 with
  | mk q0 rest =>
    cases rest with
    | mk q1 rest2 =>
      cases rest2 with
      | mk q2 q3 =>
        simp only [hs] at hSorted hSumEq hSumSqEq hP hNodup
        exact hCore q0 q1 q2 q3
          hSorted.1 hSorted.2.1 hSorted.2.2
          (by rw [hSumEq]; exact hSum0)
          (by rw [hSumSqEq]; exact hGram)
          hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
          hNodup.1 hNodup.2.1 hNodup.2.2

#print axioms peres_8d_universal_oblique_projection_barrier
