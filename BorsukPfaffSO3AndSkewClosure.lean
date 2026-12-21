import BorsukGrunbaumMemoryAndSkew

/-
  BorsukPfaffSO3AndSkewClosure.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with five exact universal theorems:
    1. pfaff_so3_isotropic_isomorphism: Pfaffian 4D bivector split
       ||b_+||^2 - ||b_-||^2 = 4*Pf(F) and exact isotropic isomorphism
       X_4 ~= SO(3) in R^{3x3} (S(u)^T S(u) = ||u||^4 I_3, det S(u) = ||u||^6,
       Tr(S(u)^T S(v)) = 4*(u . v)^2 - ||u||^2 * ||v||^2, diameter edges
       <=> 180-degree half-turns).
    2. so3_hyperplane_svd_dictionary: exact linear identities linking
       SO(3) singular-value coordinates to Walsh, rank-2 (1,1,2),
       anisotropic skew H_kappa, Lorentz (3,1,0), and Hadamard cross Q_01 = 0.
    3. rank2_indefinite_1_1_2_eight_part_universal_barrier: universal
       8-part rational cover for ALL rank-2 indefinite (1,1,2) cones
       l1*y0^2 = m2*y1^2 (0 < l1 <= m2) and central cross slice Q_01 = 0
       (25 * ||y||^2 * ||y'||^2 <= 1521 * (y . y')^2).
    4. skew_h_kappa_ge2_eight_part_universal_barrier: universal 8-part
       rational cover for ALL anisotropic skew cones
       p*x0^2 + q*x1^2 = q*x2^2 + p*x3^2 with 0 < q and 2*q <= p
       (||u||^2 * ||v||^2 <= 1331200 * (u . v)^2).
    5. anisotropic_h_kappa_all_integers_nine_part_closure: complete closure
       of H_kappa = diag(kappa, 1, -1, -kappa) for all integers kappa >= 1
       in <= 9 parts (<= 8 for kappa >= 2), plus separation of H_4 and
       H_{m^2+2} witnesses (m >= 1).

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- Common Init-only integer helpers
-- ===========================================================================

private theorem sq_nonneg_p (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem dot4_nonneg (u : Vec4Z) : 0 ≤ dot4 u u := by
  unfold dot4
  have h0 := sq_nonneg_p u.x0
  have h1 := sq_nonneg_p u.x1
  have h2 := sq_nonneg_p u.x2
  have h3 := sq_nonneg_p u.x3
  omega

private theorem neg4_neg4 (u : Vec4Z) : neg4 (neg4 u) = u := by
  cases u; unfold neg4; dsimp only; congr 1 <;> grind

private theorem dot4_neg_neg (u v : Vec4Z) : dot4 (neg4 u) (neg4 v) = dot4 u v := by
  unfold dot4 neg4; grind

private theorem dot4_neg_left (u v : Vec4Z) : dot4 (neg4 u) v = -dot4 u v := by
  unfold dot4 neg4; grind

private theorem dot4_neg_right (u v : Vec4Z) : dot4 u (neg4 v) = -dot4 u v := by
  unfold dot4 neg4; grind

private theorem iabs_nonneg (a : Int) : 0 ≤ if 0 ≤ a then a else -a := by
  split <;> omega

private theorem iabs_sq (a : Int) :
    (if 0 ≤ a then a else -a) * (if 0 ≤ a then a else -a) = a * a := by
  split <;> grind

private theorem iabs_mul (a b : Int) :
    (if 0 ≤ a then a else -a) * (if 0 ≤ b then b else -b) =
    if 0 ≤ a * b then a * b else -(a * b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h : 0 ≤ a * b := Int.mul_nonneg ha hb
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left h]
  · have hbn : b ≤ 0 := by omega
    have h : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha hbn
    rw [ite_eq_left ha, ite_eq_right hb]
    by_cases hz : a * b = 0
    · rw [ite_eq_left (by omega : 0 ≤ a * b)]; grind
    · rw [ite_eq_right (by omega : ¬(0 ≤ a * b))]; grind
  · have han : a ≤ 0 := by omega
    have h : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg han hb
    rw [ite_eq_right ha, ite_eq_left hb]
    by_cases hz : a * b = 0
    · rw [ite_eq_left (by omega : 0 ≤ a * b)]; grind
    · rw [ite_eq_right (by omega : ¬(0 ≤ a * b))]; grind
  · have han : a ≤ 0 := by omega
    have hbn : b ≤ 0 := by omega
    have h : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos han hbn
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left h]; grind

private theorem nonneg_of_mul_nonneg_pos (k x : Int) (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  rcases Int.le_total 0 x with hge | hle
  · exact hge
  · rcases Int.lt_or_eq_of_le hle with hlt | heq
    · have := Int.mul_neg_of_pos_of_neg hk hlt; omega
    · omega

private theorem sq_le_imp_le_of_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  rcases Int.le_total a b with hle | hge
  · exact hle
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · have hdiff : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
      have heq' : (a - b) * (a + b) = a * a - b * b := by grind
      omega
    · omega

private theorem abs_le_of_sq_le (a b : Int) (ha : 0 ≤ a) (hsq : b * b ≤ a * a) :
    -a ≤ b ∧ b ≤ a := by
  have hb := sq_le_imp_le_of_nonneg (if 0 ≤ b then b else -b) a (iabs_nonneg b) ha (by
    rw [iabs_sq]; exact hsq)
  split at hb <;> omega

private theorem eq_of_sq_eq_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a = b * b) : a = b := by
  have h1 := sq_le_imp_le_of_nonneg a b ha hb (by omega)
  have h2 := sq_le_imp_le_of_nonneg b a hb ha (by omega)
  omega

private theorem sq_zero_imp_zero (x : Int) (h : x * x = 0) : x = 0 := by
  by_cases h0 : x = 0
  · exact h0
  · rcases Int.le_total 0 x with hp | hn
    · have := Int.mul_pos (by omega : 0 < x) (by omega : 0 < x); omega
    · have := Int.mul_pos_of_neg_of_neg (by omega : x < 0) (by omega : x < 0); omega

private theorem prod_nonneg_of_same_sign_nat (a b : Int)
    (h : (if 0 ≤ a then (0 : Nat) else 1) = (if 0 ≤ b then 0 else 1)) :
    0 ≤ a * b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact Int.mul_nonneg ha hb
  · rw [ite_eq_left ha, ite_eq_right hb] at h; omega
  · rw [ite_eq_right ha, ite_eq_left hb] at h; omega
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem prod_sq_diff_40 (x y : Int) :
    6400 * ((x * y) * (x * y)) =
    (40 * (x * x + y * y)) * (40 * (x * x + y * y)) -
    (40 * (x * x - y * y)) * (40 * (x * x - y * y)) := by
  grind

private theorem cauchy_schwarz_2 (x1 x2 y1 y2 : Int) :
    (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) ≤
    (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) := by
  have h := sq_nonneg_p (x1 * y2 - x2 * y1)
  have hid : (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) -
      (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) =
      (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) := by grind
  omega

-- ===========================================================================
-- 1. Pfaffian 4D bivector split & exact isotropic isomorphism X_4 ~= SO(3)
-- ===========================================================================

def ePlus1 (u : Vec4Z) : Vec4Z := ⟨u.x1, -u.x0,  u.x3, -u.x2⟩
def ePlus2 (u : Vec4Z) : Vec4Z := ⟨u.x2, -u.x3, -u.x0,  u.x1⟩
def ePlus3 (u : Vec4Z) : Vec4Z := ⟨u.x3,  u.x2, -u.x1, -u.x0⟩

def eMinus1 (u : Vec4Z) : Vec4Z := ⟨u.x1, -u.x0, -u.x3,  u.x2⟩
def eMinus2 (u : Vec4Z) : Vec4Z := ⟨u.x2,  u.x3, -u.x0, -u.x1⟩
def eMinus3 (u : Vec4Z) : Vec4Z := ⟨u.x3, -u.x2,  u.x1, -u.x0⟩

structure Mat3Z where
  r11 : Int
  r12 : Int
  r13 : Int
  r21 : Int
  r22 : Int
  r23 : Int
  r31 : Int
  r32 : Int
  r33 : Int
  deriving DecidableEq, Repr

def so3Map (u : Vec4Z) : Mat3Z :=
  { r11 := dot4 (ePlus1 u) (eMinus1 u)
    r12 := dot4 (ePlus1 u) (eMinus2 u)
    r13 := dot4 (ePlus1 u) (eMinus3 u)
    r21 := dot4 (ePlus2 u) (eMinus1 u)
    r22 := dot4 (ePlus2 u) (eMinus2 u)
    r23 := dot4 (ePlus2 u) (eMinus3 u)
    r31 := dot4 (ePlus3 u) (eMinus1 u)
    r32 := dot4 (ePlus3 u) (eMinus2 u)
    r33 := dot4 (ePlus3 u) (eMinus3 u) }

def det3 (M : Mat3Z) : Int :=
  M.r11 * (M.r22 * M.r33 - M.r23 * M.r32) -
  M.r12 * (M.r21 * M.r33 - M.r23 * M.r31) +
  M.r13 * (M.r21 * M.r32 - M.r22 * M.r31)

def trMulT3 (A B : Mat3Z) : Int :=
  A.r11 * B.r11 + A.r12 * B.r12 + A.r13 * B.r13 +
  A.r21 * B.r21 + A.r22 * B.r22 + A.r23 * B.r23 +
  A.r31 * B.r31 + A.r32 * B.r32 + A.r33 * B.r33

theorem pfaff_so3_isotropic_isomorphism
    (f01 f02 f03 f12 f13 f23 : Int) (u v : Vec4Z) :
    let R := so3Map u
    let nu := dot4 u u
    ((f01 + f23) * (f01 + f23) + (f02 - f13) * (f02 - f13) + (f03 + f12) * (f03 + f12) -
     ((f01 - f23) * (f01 - f23) + (f02 + f13) * (f02 + f13) + (f03 - f12) * (f03 - f12)) =
       4 * (f01 * f23 - f02 * f13 + f03 * f12)) ∧
    so3Map (neg4 u) = R ∧
    (R.r11 * R.r11 + R.r21 * R.r21 + R.r31 * R.r31 = nu * nu ∧
     R.r12 * R.r12 + R.r22 * R.r22 + R.r32 * R.r32 = nu * nu ∧
     R.r13 * R.r13 + R.r23 * R.r23 + R.r33 * R.r33 = nu * nu ∧
     R.r11 * R.r12 + R.r21 * R.r22 + R.r31 * R.r32 = 0 ∧
     R.r11 * R.r13 + R.r21 * R.r23 + R.r31 * R.r33 = 0 ∧
     R.r12 * R.r13 + R.r22 * R.r23 + R.r32 * R.r33 = 0) ∧
    det3 R = nu * nu * nu ∧
    trMulT3 R (so3Map v) = 4 * (dot4 u v * dot4 u v) - nu * dot4 v v ∧
    (dot4 u v = 0 → trMulT3 R (so3Map v) = -(nu * dot4 v v)) := by
  dsimp only
  refine ⟨by grind, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold so3Map neg4 ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 eMinus3 dot4
    congr 1 <;> grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus1 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus2 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus3 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus3 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus2 eMinus3 dot4; grind
  · unfold det3 so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 eMinus3 dot4; grind
  · unfold trMulT3 so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 eMinus3 dot4; grind
  · intro h0
    have htr : trMulT3 (so3Map u) (so3Map v) = 4 * (dot4 u v * dot4 u v) - dot4 u u * dot4 v v := by
      unfold trMulT3 so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 eMinus3 dot4; grind
    rw [htr, h0]; grind

-- ===========================================================================
-- 2. SO(3) SVD hyperplane dictionary & Hadamard similarity
-- ===========================================================================

def hadamard01_23 (u : Vec4Z) : Vec4Z :=
  ⟨u.x0 + u.x1, u.x0 - u.x1, u.x2 + u.x3, u.x2 - u.x3⟩

theorem so3_hyperplane_svd_dictionary (kappa : Int) (u v : Vec4Z) :
    (so3Map u).r11 = u.x0 * u.x0 + u.x1 * u.x1 - u.x2 * u.x2 - u.x3 * u.x3 ∧
    (so3Map u).r11 + (so3Map u).r22 = 2 * (u.x0 * u.x0 - u.x3 * u.x3) ∧
    (kappa + 1) * (so3Map u).r11 + (kappa - 1) * (so3Map u).r22 =
      2 * (kappa * (u.x0 * u.x0) + u.x1 * u.x1 - u.x2 * u.x2 - kappa * (u.x3 * u.x3)) ∧
    (so3Map u).r11 + (so3Map u).r22 - (so3Map u).r33 =
      u.x0 * u.x0 + u.x1 * u.x1 + u.x2 * u.x2 - 3 * (u.x3 * u.x3) ∧
    dot4 (hadamard01_23 u) (hadamard01_23 v) = 2 * dot4 u v ∧
    (hadamard01_23 u).x0 * (hadamard01_23 u).x0 - (hadamard01_23 u).x1 * (hadamard01_23 u).x1 =
      4 * (u.x0 * u.x1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold so3Map ePlus1 eMinus1 dot4; grind
  · unfold so3Map ePlus1 ePlus2 eMinus1 eMinus2 dot4; grind
  · unfold so3Map ePlus1 ePlus2 eMinus1 eMinus2 dot4; grind
  · unfold so3Map ePlus1 ePlus2 ePlus3 eMinus1 eMinus2 eMinus3 dot4; grind
  · unfold hadamard01_23 dot4; grind
  · unfold hadamard01_23; grind

-- ===========================================================================
-- 3. Universal 8-part cover for ALL rank-2 indefinite (1,1,2) cones
-- ===========================================================================

def upperHalf2 (a b : Int) : Bool :=
  (0 < b) || (b == 0 && 0 < a)

def eqAngle3 (a b : Int) : Nat :=
  if 0 < a && 2 * b ≤ 3 * a then 0
  else if 3 * a < 2 * b && -3 * a < 2 * b then 1
  else 2

def rank2IndefSector8 (y : Vec4Z) : Nat :=
  if 2 * dot4 y y < 3 * (y.x0 * y.x0 + y.x1 * y.x1) then
    if 0 ≤ y.x0 * y.x1 then 0 else 1
  else
    let w := if upperHalf2 y.x2 y.x3 then y else neg4 y
    2 + 2 * eqAngle3 w.x2 w.x3 + (if 0 ≤ w.x0 then 0 else 1)

def cross01Sector8 (u : Vec4Z) : Nat :=
  rank2IndefSector8 (hadamard01_23 u)

private theorem eqAngle3_lt_three (a b : Int) : eqAngle3 a b < 3 := by
  unfold eqAngle3
  split
  · omega
  · split <;> omega

private theorem upperHalf2_neg (a b : Int) (h : ¬(a = 0 ∧ b = 0)) :
    upperHalf2 (-a) (-b) = !(upperHalf2 a b) := by
  unfold upperHalf2
  by_cases hb1 : 0 < b
  · have h1 : decide (0 < b) = true := decide_eq_true hb1
    have h2 : decide (0 < -b) = false := decide_eq_false (by omega)
    have h3 : (-b == 0) = false := beq_false_of_ne (by omega)
    rw [h1, h2, h3]; rfl
  · by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a ≠ 0 := fun h0 => h ⟨h0, rfl⟩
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

private theorem rank2IndefSector8_lt_eight (y : Vec4Z) : rank2IndefSector8 y < 8 := by
  unfold rank2IndefSector8
  by_cases hcap : 2 * dot4 y y < 3 * (y.x0 * y.x0 + y.x1 * y.x1)
  · rw [ite_eq_left hcap]; split <;> omega
  · rw [ite_eq_right hcap]
    have h := eqAngle3_lt_three (if upperHalf2 y.x2 y.x3 then y else neg4 y).x2
      (if upperHalf2 y.x2 y.x3 then y else neg4 y).x3
    dsimp only
    by_cases h0 : 0 ≤ (if upperHalf2 y.x2 y.x3 then y else neg4 y).x0
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]; omega

private theorem rank2IndefSector8_neg (y : Vec4Z) :
    rank2IndefSector8 (neg4 y) = rank2IndefSector8 y := by
  unfold rank2IndefSector8
  have hdot : dot4 (neg4 y) (neg4 y) = dot4 y y := dot4_neg_neg y y
  have hsq : (neg4 y).x0 * (neg4 y).x0 + (neg4 y).x1 * (neg4 y).x1 =
      y.x0 * y.x0 + y.x1 * y.x1 := by unfold neg4; grind
  have hprod : (neg4 y).x0 * (neg4 y).x1 = y.x0 * y.x1 := by unfold neg4; grind
  rw [hdot, hsq, hprod]
  by_cases hcap : 2 * dot4 y y < 3 * (y.x0 * y.x0 + y.x1 * y.x1)
  · simp only [hcap, ↓reduceIte]
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    by_cases hzero : y.x2 = 0 ∧ y.x3 = 0
    · rcases hzero with ⟨hz2, hz3⟩
      have h0 : dot4 y y = y.x0 * y.x0 + y.x1 * y.x1 := by
        unfold dot4; rw [hz2, hz3]; omega
      have hs0 := sq_nonneg_p y.x0
      have hs1 := sq_nonneg_p y.x1
      have hx0 := sq_zero_imp_zero y.x0 (by omega)
      have hx1 := sq_zero_imp_zero y.x1 (by omega)
      have hny : neg4 y = y := by
        cases y; dsimp at hx0 hx1 hz2 hz3; subst hx0 hx1 hz2 hz3; rfl
      simp only [hny]
    · have hneg_uh : upperHalf2 (neg4 y).x2 (neg4 y).x3 = !(upperHalf2 y.x2 y.x3) := by
        unfold neg4; exact upperHalf2_neg y.x2 y.x3 hzero
      have hnn := neg4_neg4 y
      by_cases hu : upperHalf2 y.x2 y.x3 = true
      · have hnu : upperHalf2 (neg4 y).x2 (neg4 y).x3 = false := by rw [hneg_uh, hu]; rfl
        simp only [hu, hnu, hnn, ↓reduceIte, Bool.false_eq_true]
      · have huf : upperHalf2 y.x2 y.x3 = false := by cases hv : upperHalf2 y.x2 y.x3 <;> simp_all
        have hnu : upperHalf2 (neg4 y).x2 (neg4 y).x3 = true := by rw [hneg_uh, huf]; rfl
        simp only [huf, hnu, ↓reduceIte, Bool.false_eq_true]

private theorem eqAngle3_case0_bound (p2 p3 q2 q3 : Int)
    (hp2 : 0 < p2) (hp3 : 0 ≤ p3) (hpb : 2 * p3 ≤ 3 * p2)
    (hq2 : 0 < q2) (hq3 : 0 ≤ q3) (hqb : 2 * q3 ≤ 3 * q2) :
    0 < p2 * q2 + p3 * q3 ∧
    4 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3)) ≤
      13 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) := by
  refine ⟨by
    have h1 : 0 < p2 * q2 := Int.mul_pos hp2 hq2
    have h2 : 0 ≤ p3 * q3 := Int.mul_nonneg hp3 hq3
    omega, ?_⟩
  let a : Int := 3 * p2 - 2 * p3
  let b : Int := p3
  let c : Int := 3 * q2 - 2 * q3
  let d : Int := q3
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : 0 ≤ b := hp3
  have hc : 0 ≤ c := by dsimp [c]; omega
  have hd : 0 ≤ d := hq3
  have h1 : 0 ≤ 9 * ((a * c) * (a * c)) := Int.mul_nonneg (by omega) (sq_nonneg_p _)
  have h2 : 0 ≤ 1521 * ((b * d) * (b * d)) := Int.mul_nonneg (by omega) (sq_nonneg_p _)
  have h3 : 0 ≤ 36 * (a * a) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p a)) (Int.mul_nonneg hc hd)
  have h4 : 0 ≤ 36 * (c * c) * (a * b) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p c)) (Int.mul_nonneg ha hb)
  have h5 : 0 ≤ 468 * (b * b) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p b)) (Int.mul_nonneg hc hd)
  have h6 : 0 ≤ 468 * (d * d) * (a * b) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p d)) (Int.mul_nonneg ha hb)
  have h7 : 0 ≤ 378 * (a * b) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg ha hb)) (Int.mul_nonneg hc hd)
  have hident :
      13 * (((a + 2 * b) * (c + 2 * d) + 9 * b * d) *
            ((a + 2 * b) * (c + 2 * d) + 9 * b * d)) -
      4 * (((a + 2 * b) * (a + 2 * b) + 9 * b * b) *
           ((c + 2 * d) * (c + 2 * d) + 9 * d * d)) =
      9 * ((a * c) * (a * c)) + 1521 * ((b * d) * (b * d)) +
      36 * (a * a) * (c * d) + 36 * (c * c) * (a * b) +
      468 * (b * b) * (c * d) + 468 * (d * d) * (a * b) +
      378 * (a * b) * (c * d) := by grind
  have hscaled : 0 ≤ 81 * (13 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) -
      4 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3))) := by
    have heq : 81 * (13 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) -
        4 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3))) =
        13 * (((a + 2 * b) * (c + 2 * d) + 9 * b * d) *
              ((a + 2 * b) * (c + 2 * d) + 9 * b * d)) -
        4 * (((a + 2 * b) * (a + 2 * b) + 9 * b * b) *
             ((c + 2 * d) * (c + 2 * d) + 9 * d * d)) := by
      dsimp [a, b, c, d]; grind
    omega
  have := nonneg_of_mul_nonneg_pos 81 _ (by omega) hscaled
  omega

private theorem eqAngle3_case1_bound (p2 p3 q2 q3 : Int)
    (hpL : 3 * p2 < 2 * p3) (hpR : -3 * p2 < 2 * p3)
    (hqL : 3 * q2 < 2 * q3) (hqR : -3 * q2 < 2 * q3) :
    0 < p2 * q2 + p3 * q3 ∧
    25 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3)) ≤
      169 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) := by
  let a : Int := 2 * p3 + 3 * p2
  let b : Int := 2 * p3 - 3 * p2
  let c : Int := 2 * q3 + 3 * q2
  let d : Int := 2 * q3 - 3 * q2
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hdot_eq : 144 * (p2 * q2 + p3 * q3) = 13 * a * c + 5 * a * d + 5 * b * c + 13 * b * d := by
    dsimp [a, b, c, d]; grind
  have hdot_pos : 0 < p2 * q2 + p3 * q3 := by
    have : 0 < 13 * a * c := Int.mul_pos (Int.mul_pos (by omega) ha) hc
    have : 0 < 5 * a * d := Int.mul_pos (Int.mul_pos (by omega) ha) hd
    have : 0 < 5 * b * c := Int.mul_pos (Int.mul_pos (by omega) hb) hc
    have : 0 < 13 * b * d := Int.mul_pos (Int.mul_pos (by omega) hb) hd
    omega
  have h1 : 0 ≤ 169 * ((a * c) * (a * c)) := Int.mul_nonneg (by omega) (sq_nonneg_p _)
  have h2 : 0 ≤ 169 * ((b * d) * (b * d)) := Int.mul_nonneg (by omega) (sq_nonneg_p _)
  have h3 : 0 ≤ 130 * (a * a) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p a)) (Int.mul_nonneg (by omega) (by omega))
  have h4 : 0 ≤ 130 * (b * b) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p b)) (Int.mul_nonneg (by omega) (by omega))
  have h5 : 0 ≤ 130 * (a * b) * (c * c) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (sq_nonneg_p c)
  have h6 : 0 ≤ 130 * (a * b) * (d * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (sq_nonneg_p d)
  have h7 : 0 ≤ 438 * (a * b) * (c * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (Int.mul_nonneg (by omega) (by omega))
  have hident :
      169 * ((13 * a * c + 5 * a * d + 5 * b * c + 13 * b * d) *
             (13 * a * c + 5 * a * d + 5 * b * c + 13 * b * d)) -
      25 * ((13 * a * a + 10 * a * b + 13 * b * b) *
            (13 * c * c + 10 * c * d + 13 * d * d)) =
      144 * (169 * ((a * c) * (a * c)) + 169 * ((b * d) * (b * d)) +
             130 * (a * a) * (c * d) + 130 * (b * b) * (c * d) +
             130 * (a * b) * (c * c) + 130 * (a * b) * (d * d) +
             438 * (a * b) * (c * d)) := by grind
  have hscaled : 0 ≤ 20736 * (169 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) -
      25 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3))) := by
    have heq : 20736 * (169 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) -
        25 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3))) =
        169 * ((13 * a * c + 5 * a * d + 5 * b * c + 13 * b * d) *
               (13 * a * c + 5 * a * d + 5 * b * c + 13 * b * d)) -
        25 * ((13 * a * a + 10 * a * b + 13 * b * b) *
              (13 * c * c + 10 * c * d + 13 * d * d)) := by
      dsimp [a, b, c, d]; grind
    omega
  have := nonneg_of_mul_nonneg_pos 20736 _ (by omega) hscaled
  exact ⟨hdot_pos, by omega⟩

private theorem lift_4_13_to_25_169 (g i : Int) (hg : 0 ≤ g) (h : 4 * g ≤ 13 * i) :
    25 * g ≤ 169 * i := by
  have h1 := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ 13)
  have h2 := Int.mul_le_mul_of_nonneg_right (by omega : (25 : Int) ≤ 52) hg
  omega

private theorem eqAngle3_case2_extract (a b : Int) (hb : 0 ≤ b) (hnz : a ≠ 0 ∨ b ≠ 0)
    (h0 : ¬(0 < a ∧ 2 * b ≤ 3 * a)) (h1 : ¬(3 * a < 2 * b ∧ -3 * a < 2 * b)) :
    a < 0 ∧ 2 * b ≤ 3 * (-a) := by
  by_cases ha : 0 < a
  · have hnb : ¬(2 * b ≤ 3 * a) := fun h => h0 ⟨ha, h⟩
    have : 3 * a < 2 * b := by omega
    have : -3 * a < 2 * b := by omega
    exact False.elim (h1 ⟨by omega, by omega⟩)
  · by_cases haz : a = 0
    · subst haz
      have hbpos : 0 < b := by omega
      exact False.elim (h1 ⟨by omega, by omega⟩)
    · have han : a < 0 := by omega
      have hnb : ¬(-3 * a < 2 * b) := fun h => h1 ⟨by omega, h⟩
      exact ⟨han, by omega⟩

private theorem and_decide_false {p q : Prop} [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    (decide p && decide q) = false := by
  by_cases hp : p
  · have hq : ¬q := fun hq => h ⟨hp, hq⟩
    simp only [hp, hq, decide_true, decide_false, Bool.true_and]
  · simp only [hp, decide_false, Bool.false_and]

private theorem eqAngle3_cos_bound (p2 p3 q2 q3 : Int)
    (hpU : upperHalf2 p2 p3 = true) (hqU : upperHalf2 q2 q3 = true)
    (hSame : eqAngle3 p2 p3 = eqAngle3 q2 q3) :
    0 < p2 * q2 + p3 * q3 ∧
    25 * ((p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3)) ≤
      169 * ((p2 * q2 + p3 * q3) * (p2 * q2 + p3 * q3)) := by
  have hp3_ge : 0 ≤ p3 := by
    unfold upperHalf2 at hpU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpU; omega
  have hq3_ge : 0 ≤ q3 := by
    unfold upperHalf2 at hqU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqU; omega
  have hp_nz : p2 ≠ 0 ∨ p3 ≠ 0 := by
    unfold upperHalf2 at hpU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpU; omega
  have hq_nz : q2 ≠ 0 ∨ q3 ≠ 0 := by
    unfold upperHalf2 at hqU
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqU; omega
  have hgnn : 0 ≤ (p2 * p2 + p3 * p3) * (q2 * q2 + q3 * q3) :=
    Int.mul_nonneg (by have := sq_nonneg_p p2; have := sq_nonneg_p p3; omega)
      (by have := sq_nonneg_p q2; have := sq_nonneg_p q3; omega)
  unfold eqAngle3 at hSame
  by_cases hp0 : 0 < p2 ∧ 2 * p3 ≤ 3 * p2
  · have hp0b : (decide (0 < p2) && decide (2 * p3 ≤ 3 * p2)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hp0
    by_cases hq0 : 0 < q2 ∧ 2 * q3 ≤ 3 * q2
    · have h := eqAngle3_case0_bound p2 p3 q2 q3 hp0.1 hp3_ge hp0.2 hq0.1 hq3_ge hq0.2
      exact ⟨h.1, lift_4_13_to_25_169 _ _ hgnn h.2⟩
    · have hq0b := and_decide_false hq0
      simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> omega
  · have hp0b := and_decide_false hp0
    by_cases hq0 : 0 < q2 ∧ 2 * q3 ≤ 3 * q2
    · have hq0b : (decide (0 < q2) && decide (2 * q3 ≤ 3 * q2)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hq0
      simp only [hp0b, hq0b, ↓reduceIte, Bool.false_eq_true] at hSame
      split at hSame <;> omega
    · have hq0b := and_decide_false hq0
      simp only [hp0b, hq0b, Bool.false_eq_true, ↓reduceIte] at hSame
      by_cases hp1 : 3 * p2 < 2 * p3 ∧ -3 * p2 < 2 * p3
      · have hp1b : (decide (3 * p2 < 2 * p3) && decide (-3 * p2 < 2 * p3)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hp1
        by_cases hq1 : 3 * q2 < 2 * q3 ∧ -3 * q2 < 2 * q3
        · exact eqAngle3_case1_bound p2 p3 q2 q3 hp1.1 hp1.2 hq1.1 hq1.2
        · have hq1b := and_decide_false hq1
          simp only [hp1b, hq1b, ↓reduceIte, Bool.false_eq_true] at hSame; omega
      · have hp1b := and_decide_false hp1
        by_cases hq1 : 3 * q2 < 2 * q3 ∧ -3 * q2 < 2 * q3
        · have hq1b : (decide (3 * q2 < 2 * q3) && decide (-3 * q2 < 2 * q3)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hq1
          simp only [hp1b, hq1b, ↓reduceIte, Bool.false_eq_true] at hSame; omega
        · have hpn := eqAngle3_case2_extract p2 p3 hp3_ge hp_nz hp0 hp1
          have hqn := eqAngle3_case2_extract q2 q3 hq3_ge hq_nz hq0 hq1
          have h := eqAngle3_case0_bound (-p2) p3 (-q2) q3
            (by omega) hp3_ge hpn.2 (by omega) hq3_ge hqn.2
          have hdot_eq : (-p2) * (-q2) + p3 * q3 = p2 * q2 + p3 * q3 := by grind
          have hnp : (-p2) * (-p2) + p3 * p3 = p2 * p2 + p3 * p3 := by grind
          have hnq : (-q2) * (-q2) + q3 * q3 = q2 * q2 + q3 * q3 := by grind
          rw [hdot_eq, hnp, hnq] at h
          exact ⟨h.1, lift_4_13_to_25_169 _ _ hgnn h.2⟩

private theorem rank2_polar_cap_bound (l1 m2 : Int) (hl1 : 0 < l1) (hm2 : 0 < m2)
    (u v : Vec4Z)
    (hu_eq : l1 * (u.x0 * u.x0) = m2 * (u.x1 * u.x1))
    (hv_eq : l1 * (v.x0 * v.x0) = m2 * (v.x1 * v.x1))
    (hu_cap : 2 * dot4 u u < 3 * (u.x0 * u.x0 + u.x1 * u.x1))
    (hv_cap : 2 * dot4 v v < 3 * (v.x0 * v.x0 + v.x1 * v.x1))
    (hSameSign : (if 0 ≤ u.x0 * u.x1 then (0 : Nat) else 1) = (if 0 ≤ v.x0 * v.x1 then 0 else 1)) :
    dot4 u u * dot4 v v ≤ 9 * (dot4 u v * dot4 u v) := by
  let nu := dot4 u u
  let nv := dot4 v v
  let su := u.x0 * u.x0 + u.x1 * u.x1
  let sv := v.x0 * v.x0 + v.x1 * v.x1
  have hnu_nn : 0 ≤ nu := dot4_nonneg u
  have hnv_nn : 0 ≤ nv := dot4_nonneg v
  have hcross_sq : (u.x0 * v.x1) * (u.x0 * v.x1) = (u.x1 * v.x0) * (u.x1 * v.x0) := by
    have hmul : (l1 * m2) * ((u.x0 * v.x1) * (u.x0 * v.x1)) =
        (l1 * m2) * ((u.x1 * v.x0) * (u.x1 * v.x0)) := by
      calc (l1 * m2) * ((u.x0 * v.x1) * (u.x0 * v.x1))
          = (l1 * (u.x0 * u.x0)) * (m2 * (v.x1 * v.x1)) := by grind
        _ = (m2 * (u.x1 * u.x1)) * (l1 * (v.x0 * v.x0)) := by rw [hu_eq, hv_eq]
        _ = (l1 * m2) * ((u.x1 * v.x0) * (u.x1 * v.x0)) := by grind
    have hlm : 0 < l1 * m2 := Int.mul_pos hl1 hm2
    have h1 := nonneg_of_mul_nonneg_pos (l1 * m2)
      ((u.x0 * v.x1) * (u.x0 * v.x1) - (u.x1 * v.x0) * (u.x1 * v.x0)) hlm (by grind)
    have h2 := nonneg_of_mul_nonneg_pos (l1 * m2)
      ((u.x1 * v.x0) * (u.x1 * v.x0) - (u.x0 * v.x1) * (u.x0 * v.x1)) hlm (by grind)
    omega
  have hA_sq : (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1) = su * sv := by
    have hprod_ge : 0 ≤ (u.x0 * v.x1) * (u.x1 * v.x0) := by
      have heq : (u.x0 * v.x1) * (u.x1 * v.x0) = (u.x0 * u.x1) * (v.x0 * v.x1) := by grind
      rw [heq]; exact prod_nonneg_of_same_sign_nat _ _ hSameSign
    have hcross : u.x0 * v.x1 = u.x1 * v.x0 := by
      let p := u.x0 * v.x1
      let q := u.x1 * v.x0
      have hpq_sq : p * p = q * q := hcross_sq
      have hpq_nn : 0 ≤ p * q := hprod_ge
      rcases Int.le_total 0 p with hp | hp <;> rcases Int.le_total 0 q with hq | hq
      · exact eq_of_sq_eq_nonneg p q hp hq hpq_sq
      · have hle0 : p * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hp hq
        have hsq0 : p * p = 0 := by
          have hz0 : p * q = 0 := by omega
          have : (p * q) * (p * q) = 0 := by rw [hz0]; omega
          have : (p * p) * (p * p) = 0 := by
            calc (p * p) * (p * p) = (p * p) * (q * q) := by rw [hpq_sq]
              _ = (p * q) * (p * q) := by grind
              _ = 0 := this
          exact sq_zero_imp_zero (p * p) this
        have hp0 := sq_zero_imp_zero p hsq0
        have hq0 := sq_zero_imp_zero q (by rw [← hpq_sq, hsq0])
        omega
      · have hle0 : p * q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hp hq
        have hsq0 : p * p = 0 := by
          have hz0 : p * q = 0 := by omega
          have : (p * q) * (p * q) = 0 := by rw [hz0]; omega
          have : (p * p) * (p * p) = 0 := by
            calc (p * p) * (p * p) = (p * p) * (q * q) := by rw [hpq_sq]
              _ = (p * q) * (p * q) := by grind
              _ = 0 := this
          exact sq_zero_imp_zero (p * p) this
        have hp0 := sq_zero_imp_zero p hsq0
        have hq0 := sq_zero_imp_zero q (by rw [← hpq_sq, hsq0])
        omega
      · have := eq_of_sq_eq_nonneg (-p) (-q) (by omega) (by omega) (by grind)
        omega
    have hlag : su * sv = (u.x0 * v.x0 + u.x1 * v.x1) * (u.x0 * v.x0 + u.x1 * v.x1) +
        (u.x0 * v.x1 - u.x1 * v.x0) * (u.x0 * v.x1 - u.x1 * v.x0) := by dsimp [su, sv]; grind
    rw [hcross] at hlag; grind
  let A : Int := if 0 ≤ u.x0 * v.x0 + u.x1 * v.x1 then u.x0 * v.x0 + u.x1 * v.x1 else -(u.x0 * v.x0 + u.x1 * v.x1)
  let B : Int := u.x2 * v.x2 + u.x3 * v.x3
  have hA_ge : 0 ≤ A := iabs_nonneg _
  have hA2 : 4 * (nu * nv) ≤ 9 * (A * A) := by
    have h1 : 2 * nu ≤ 3 * su := by omega
    have h2 : 2 * nv ≤ 3 * sv := by omega
    have hm := Int.mul_le_mul h1 h2 (by omega) (by
      have := sq_nonneg_p u.x0; have := sq_nonneg_p u.x1; dsimp [su]; omega)
    have hAA : A * A = su * sv := by dsimp [A]; rw [iabs_sq, hA_sq]
    have hlhs : (2 * nu) * (2 * nv) = 4 * (nu * nv) := by grind
    have hrhs : (3 * su) * (3 * sv) = 9 * (A * A) := by rw [hAA]; grind
    rw [hlhs, hrhs] at hm; exact hm
  have hB2 : 9 * (B * B) ≤ nu * nv := by
    have hcs := cauchy_schwarz_2 u.x2 u.x3 v.x2 v.x3
    have h1 : 3 * (u.x2 * u.x2 + u.x3 * u.x3) ≤ nu := by dsimp [nu] at hu_cap ⊢; unfold dot4 at hu_cap ⊢; omega
    have h2 : 3 * (v.x2 * v.x2 + v.x3 * v.x3) ≤ nv := by dsimp [nv] at hv_cap ⊢; unfold dot4 at hv_cap ⊢; omega
    have hnn1 : 0 ≤ u.x2 * u.x2 + u.x3 * u.x3 := by have := sq_nonneg_p u.x2; have := sq_nonneg_p u.x3; omega
    have hnn2 : 0 ≤ v.x2 * v.x2 + v.x3 * v.x3 := by have := sq_nonneg_p v.x2; have := sq_nonneg_p v.x3; omega
    have hm := Int.mul_le_mul h1 h2 (by omega) hnu_nn
    have h9 : 9 * (B * B) ≤ 9 * ((u.x2 * u.x2 + u.x3 * u.x3) * (v.x2 * v.x2 + v.x3 * v.x3)) :=
      Int.mul_le_mul_of_nonneg_left hcs (by omega)
    have hr : (3 * (u.x2 * u.x2 + u.x3 * u.x3)) * (3 * (v.x2 * v.x2 + v.x3 * v.x3)) =
        9 * ((u.x2 * u.x2 + u.x3 * u.x3) * (v.x2 * v.x2 + v.x3 * v.x3)) := by grind
    omega
  have h2B_sq : (2 * B) * (2 * B) ≤ A * A := by
    have h1 : 9 * ((2 * B) * (2 * B)) = 4 * (9 * (B * B)) := by grind
    have h2 : 4 * (9 * (B * B)) ≤ 4 * (nu * nv) := Int.mul_le_mul_of_nonneg_left hB2 (by omega)
    have h3 : 9 * ((2 * B) * (2 * B)) ≤ 9 * (A * A) := by omega
    have := nonneg_of_mul_nonneg_pos 9 (A * A - (2 * B) * (2 * B)) (by omega) (by grind)
    omega
  have hAB := abs_le_of_sq_le A (2 * B) hA_ge h2B_sq
  have hdot_abs : A ≤ 2 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) := by
    have hdot_eq : dot4 u v = (u.x0 * v.x0 + u.x1 * v.x1) + B := by unfold dot4; dsimp [B]; omega
    by_cases hp : 0 ≤ u.x0 * v.x0 + u.x1 * v.x1
    · have hAe : A = u.x0 * v.x0 + u.x1 * v.x1 := by dsimp [A]; rw [ite_eq_left hp]
      have hd_ge : A ≤ 2 * dot4 u v := by omega
      split <;> omega
    · have hAe : A = -(u.x0 * v.x0 + u.x1 * v.x1) := by dsimp [A]; rw [ite_eq_right hp]
      have hd_le : 2 * dot4 u v ≤ -A := by omega
      split <;> omega
  have hsq_fin := Int.mul_le_mul hdot_abs hdot_abs hA_ge (Int.mul_nonneg (by omega) (iabs_nonneg _))
  have hd_sq := iabs_sq (dot4 u v)
  have h4d : (2 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) *
      (2 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) = 4 * (dot4 u v * dot4 u v) := by
    calc _ = 4 * ((if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) *
                  (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) := by grind
      _ = 4 * (dot4 u v * dot4 u v) := by rw [hd_sq]
  rw [h4d] at hsq_fin
  have h9 := Int.mul_le_mul_of_nonneg_left hsq_fin (by omega : (0 : Int) ≤ 9)
  have hfin : 4 * (nu * nv) ≤ 4 * (9 * (dot4 u v * dot4 u v)) := by
    have : 9 * (4 * (dot4 u v * dot4 u v)) = 4 * (9 * (dot4 u v * dot4 u v)) := by grind
    omega
  have := nonneg_of_mul_nonneg_pos 4 (9 * (dot4 u v * dot4 u v) - nu * nv) (by omega) (by grind)
  change nu * nv ≤ 9 * (dot4 u v * dot4 u v)
  omega

private theorem rank2_eq_sector_split (y : Vec4Z)
    (hcap : ¬(2 * dot4 y y < 3 * (y.x0 * y.x0 + y.x1 * y.x1))) :
    rank2IndefSector8 y =
    2 + 2 * eqAngle3 (if upperHalf2 y.x2 y.x3 then y else neg4 y).x2
      (if upperHalf2 y.x2 y.x3 then y else neg4 y).x3 +
    (if 0 ≤ (if upperHalf2 y.x2 y.x3 then y else neg4 y).x0 then 0 else 1) := by
  unfold rank2IndefSector8; rw [ite_eq_right hcap]

private theorem rank2_main_aux (l1 m2 : Int) (a b : Vec4Z)
    (hl1 : 0 < l1) (hle : l1 ≤ m2)
    (ha_eq : l1 * (a.x0 * a.x0) = m2 * (a.x1 * a.x1))
    (hb_eq : l1 * (b.x0 * b.x0) = m2 * (b.x1 * b.x1))
    (hSec : rank2IndefSector8 a = rank2IndefSector8 b) :
    25 * (dot4 a a * dot4 b b) ≤ 1521 * (dot4 a b * dot4 a b) := by
  have hm2 : 0 < m2 := by omega
  by_cases ha_cap : 2 * dot4 a a < 3 * (a.x0 * a.x0 + a.x1 * a.x1)
  · by_cases hb_cap : 2 * dot4 b b < 3 * (b.x0 * b.x0 + b.x1 * b.x1)
    · have hsgn : (if 0 ≤ a.x0 * a.x1 then (0 : Nat) else 1) = (if 0 ≤ b.x0 * b.x1 then 0 else 1) := by
        unfold rank2IndefSector8 at hSec; rw [ite_eq_left ha_cap, ite_eq_left hb_cap] at hSec; exact hSec
      have h := rank2_polar_cap_bound l1 m2 hl1 hm2 a b ha_eq hb_eq ha_cap hb_cap hsgn
      have h1 := Int.mul_le_mul_of_nonneg_left h (by omega : (0 : Int) ≤ 25)
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : (225 : Int) ≤ 1521) (sq_nonneg_p (dot4 a b))
      omega
    · have ha_lt : rank2IndefSector8 a < 2 := by
        unfold rank2IndefSector8; rw [ite_eq_left ha_cap]; split <;> omega
      have hb_ge : 2 ≤ rank2IndefSector8 b := by rw [rank2_eq_sector_split b hb_cap]; omega
      omega
  · by_cases hb_cap : 2 * dot4 b b < 3 * (b.x0 * b.x0 + b.x1 * b.x1)
    · have ha_ge : 2 ≤ rank2IndefSector8 a := by rw [rank2_eq_sector_split a ha_cap]; omega
      have hb_lt : rank2IndefSector8 b < 2 := by
        unfold rank2IndefSector8; rw [ite_eq_left hb_cap]; split <;> omega
      omega
    · by_cases haz : dot4 a a = 0
      · rw [haz]; have := sq_nonneg_p (dot4 a b); omega
      by_cases hbz : dot4 b b = 0
      · rw [hbz]; have := sq_nonneg_p (dot4 a b); omega
      have ha_pos : 0 < dot4 a a := by have := dot4_nonneg a; omega
      have hb_pos : 0 < dot4 b b := by have := dot4_nonneg b; omega
      have ha_p23 : 0 < a.x2 * a.x2 + a.x3 * a.x3 := by
        have : dot4 a a = (a.x0 * a.x0 + a.x1 * a.x1) + (a.x2 * a.x2 + a.x3 * a.x3) := by unfold dot4; omega
        omega
      have hb_p23 : 0 < b.x2 * b.x2 + b.x3 * b.x3 := by
        have : dot4 b b = (b.x0 * b.x0 + b.x1 * b.x1) + (b.x2 * b.x2 + b.x3 * b.x3) := by unfold dot4; omega
        omega
      let wa := if upperHalf2 a.x2 a.x3 then a else neg4 a
      let wb := if upperHalf2 b.x2 b.x3 then b else neg4 b
      have hsec_eq : 2 + 2 * eqAngle3 wa.x2 wa.x3 + (if 0 ≤ wa.x0 then 0 else 1) =
          2 + 2 * eqAngle3 wb.x2 wb.x3 + (if 0 ≤ wb.x0 then 0 else 1) := by
        rw [rank2_eq_sector_split a ha_cap, rank2_eq_sector_split b hb_cap] at hSec; exact hSec
      have hwa_u : upperHalf2 wa.x2 wa.x3 = true := by
        dsimp [wa]; by_cases hu : upperHalf2 a.x2 a.x3 = true
        · rw [ite_eq_left hu]; exact hu
        · rw [ite_eq_right hu]; unfold neg4
          rw [upperHalf2_neg a.x2 a.x3 (by intro ⟨h2, h3⟩; rw [h2, h3] at ha_p23; omega)]
          cases hv : upperHalf2 a.x2 a.x3 <;> simp_all
      have hwb_u : upperHalf2 wb.x2 wb.x3 = true := by
        dsimp [wb]; by_cases hu : upperHalf2 b.x2 b.x3 = true
        · rw [ite_eq_left hu]; exact hu
        · rw [ite_eq_right hu]; unfold neg4
          rw [upperHalf2_neg b.x2 b.x3 (by intro ⟨h2, h3⟩; rw [h2, h3] at hb_p23; omega)]
          cases hv : upperHalf2 b.x2 b.x3 <;> simp_all
      have hbit_a : (if 0 ≤ wa.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      have hbit_b : (if 0 ≤ wb.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      have hang_eq : eqAngle3 wa.x2 wa.x3 = eqAngle3 wb.x2 wb.x3 := by omega
      have hsgn_eq : (if 0 ≤ wa.x0 then (0 : Nat) else 1) = (if 0 ≤ wb.x0 then 0 else 1) := by omega
      have hwa_eq : l1 * (wa.x0 * wa.x0) = m2 * (wa.x1 * wa.x1) := by
        dsimp [wa]; by_cases hu : upperHalf2 a.x2 a.x3 = true
        · rw [ite_eq_left hu]; exact ha_eq
        · rw [ite_eq_right hu]; unfold neg4; grind
      have hwb_eq : l1 * (wb.x0 * wb.x0) = m2 * (wb.x1 * wb.x1) := by
        dsimp [wb]; by_cases hu : upperHalf2 b.x2 b.x3 = true
        · rw [ite_eq_left hu]; exact hb_eq
        · rw [ite_eq_right hu]; unfold neg4; grind
      have hwa1_le : wa.x1 * wa.x1 ≤ wa.x0 * wa.x0 := by
        have : l1 * (wa.x1 * wa.x1) ≤ m2 * (wa.x1 * wa.x1) :=
          Int.mul_le_mul_of_nonneg_right hle (sq_nonneg_p wa.x1)
        have := nonneg_of_mul_nonneg_pos l1 (wa.x0 * wa.x0 - wa.x1 * wa.x1) hl1 (by grind)
        omega
      have hwb1_le : wb.x1 * wb.x1 ≤ wb.x0 * wb.x0 := by
        have : l1 * (wb.x1 * wb.x1) ≤ m2 * (wb.x1 * wb.x1) :=
          Int.mul_le_mul_of_nonneg_right hle (sq_nonneg_p wb.x1)
        have := nonneg_of_mul_nonneg_pos l1 (wb.x0 * wb.x0 - wb.x1 * wb.x1) hl1 (by grind)
        omega
      have h0_nn : 0 ≤ wa.x0 * wb.x0 := prod_nonneg_of_same_sign_nat wa.x0 wb.x0 hsgn_eq
      have h01_nn : 0 ≤ wa.x0 * wb.x0 + wa.x1 * wb.x1 := by
        have hsq1 : (wa.x1 * wb.x1) * (wa.x1 * wb.x1) ≤ (wa.x0 * wb.x0) * (wa.x0 * wb.x0) := by
          have hm := Int.mul_le_mul hwa1_le hwb1_le (sq_nonneg_p wb.x1) (sq_nonneg_p wa.x0)
          grind
        have hb := abs_le_of_sq_le (wa.x0 * wb.x0) (wa.x1 * wb.x1) h0_nn hsq1
        omega
      have h23 := eqAngle3_cos_bound wa.x2 wa.x3 wb.x2 wb.x3 hwa_u hwb_u hang_eq
      have hna_eq : dot4 wa wa = dot4 a a := by
        dsimp [wa]; split
        · rfl
        · exact dot4_neg_neg a a
      have hnb_eq : dot4 wb wb = dot4 b b := by
        dsimp [wb]; split
        · rfl
        · exact dot4_neg_neg b b
      have hdot_sq : dot4 wa wb * dot4 wa wb = dot4 a b * dot4 a b := by
        dsimp [wa, wb]; split <;> split
        · rfl
        · rw [dot4_neg_right]; grind
        · rw [dot4_neg_left]; grind
        · rw [dot4_neg_neg]
      have hna_bd : dot4 wa wa ≤ 3 * (wa.x2 * wa.x2 + wa.x3 * wa.x3) := by
        have h23_eq : wa.x2 * wa.x2 + wa.x3 * wa.x3 = a.x2 * a.x2 + a.x3 * a.x3 := by
          dsimp [wa]; split
          · rfl
          · unfold neg4; grind
        rw [hna_eq, h23_eq]; unfold dot4 at ha_cap ⊢; omega
      have hnb_bd : dot4 wb wb ≤ 3 * (wb.x2 * wb.x2 + wb.x3 * wb.x3) := by
        have h23_eq : wb.x2 * wb.x2 + wb.x3 * wb.x3 = b.x2 * b.x2 + b.x3 * b.x3 := by
          dsimp [wb]; split
          · rfl
          · unfold neg4; grind
        rw [hnb_eq, h23_eq]; unfold dot4 at hb_cap ⊢; omega
      have hnm := Int.mul_le_mul hna_bd hnb_bd (dot4_nonneg wb) (by
        have := sq_nonneg_p wa.x2; have := sq_nonneg_p wa.x3; omega)
      have hge : wa.x2 * wb.x2 + wa.x3 * wb.x3 ≤ dot4 wa wb := by unfold dot4; omega
      have hd_sq : (wa.x2 * wb.x2 + wa.x3 * wb.x3) * (wa.x2 * wb.x2 + wa.x3 * wb.x3) ≤
          dot4 wa wb * dot4 wa wb :=
        Int.mul_le_mul hge hge (by omega) (by omega)
      rw [← hna_eq, ← hnb_eq, ← hdot_sq]
      have h1 := Int.mul_le_mul_of_nonneg_left hnm (by omega : (0 : Int) ≤ 25)
      have h2 := Int.mul_le_mul_of_nonneg_left h23.2 (by omega : (0 : Int) ≤ 9)
      have h3 := Int.mul_le_mul_of_nonneg_left hd_sq (by omega : (0 : Int) ≤ 1521)
      have hr : (3 * (wa.x2 * wa.x2 + wa.x3 * wa.x3)) * (3 * (wb.x2 * wb.x2 + wb.x3 * wb.x3)) =
          9 * ((wa.x2 * wa.x2 + wa.x3 * wa.x3) * (wb.x2 * wb.x2 + wb.x3 * wb.x3)) := by grind
      have ha1 : 25 * (9 * ((wa.x2 * wa.x2 + wa.x3 * wa.x3) * (wb.x2 * wb.x2 + wb.x3 * wb.x3))) =
          9 * (25 * ((wa.x2 * wa.x2 + wa.x3 * wa.x3) * (wb.x2 * wb.x2 + wb.x3 * wb.x3))) := by grind
      have ha2 : 9 * (169 * ((wa.x2 * wb.x2 + wa.x3 * wb.x3) * (wa.x2 * wb.x2 + wa.x3 * wb.x3))) =
          1521 * ((wa.x2 * wb.x2 + wa.x3 * wb.x3) * (wa.x2 * wb.x2 + wa.x3 * wb.x3)) := by grind
      omega

theorem rank2_indefinite_1_1_2_eight_part_universal_barrier (l1 m2 : Int) (u v : Vec4Z) :
    rank2IndefSector8 u < 8 ∧
    rank2IndefSector8 (neg4 u) = rank2IndefSector8 u ∧
    ((0 < l1 ∧ l1 ≤ m2 ∧
      l1 * (u.x0 * u.x0) = m2 * (u.x1 * u.x1) ∧
      l1 * (v.x0 * v.x0) = m2 * (v.x1 * v.x1) ∧
      rank2IndefSector8 u = rank2IndefSector8 v) →
      25 * (dot4 u u * dot4 v v) ≤ 1521 * (dot4 u v * dot4 u v)) ∧
    ((u.x0 * u.x1 = 0 ∧ v.x0 * v.x1 = 0 ∧ cross01Sector8 u = cross01Sector8 v) →
      25 * (dot4 u u * dot4 v v) ≤ 1521 * (dot4 u v * dot4 u v)) := by
  refine ⟨rank2IndefSector8_lt_eight u, rank2IndefSector8_neg u, ?_, ?_⟩
  · intro ⟨hl1, hle, hu, hv, hSec⟩
    exact rank2_main_aux l1 m2 u v hl1 hle hu hv hSec
  · intro ⟨hu01, hv01, hSec⟩
    have huH : 1 * ((hadamard01_23 u).x0 * (hadamard01_23 u).x0) =
        1 * ((hadamard01_23 u).x1 * (hadamard01_23 u).x1) := by
      unfold hadamard01_23; grind
    have hvH : 1 * ((hadamard01_23 v).x0 * (hadamard01_23 v).x0) =
        1 * ((hadamard01_23 v).x1 * (hadamard01_23 v).x1) := by
      unfold hadamard01_23; grind
    have h0 := rank2_main_aux 1 1 (hadamard01_23 u) (hadamard01_23 v)
      (by omega) (by omega) huH hvH hSec
    have hnu : dot4 (hadamard01_23 u) (hadamard01_23 u) = 2 * dot4 u u := by
      unfold hadamard01_23 dot4; grind
    have hnv : dot4 (hadamard01_23 v) (hadamard01_23 v) = 2 * dot4 v v := by
      unfold hadamard01_23 dot4; grind
    have hdot : dot4 (hadamard01_23 u) (hadamard01_23 v) = 2 * dot4 u v := by
      unfold hadamard01_23 dot4; grind
    rw [hnu, hnv, hdot] at h0
    have h4 := nonneg_of_mul_nonneg_pos 4
      (1521 * (dot4 u v * dot4 u v) - 25 * (dot4 u u * dot4 v v)) (by omega) (by grind)
    omega

-- ===========================================================================
-- 4. Universal 8-part cover for ALL anisotropic skew H_{p/q} (p >= 2q > 0)
-- ===========================================================================

def skewGe2Sector8 (u : Vec4Z) : Nat :=
  if 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3) then
    if 0 ≤ u.x0 * u.x3 then 0 else 1
  else
    let w := if upperHalf2 u.x1 u.x2 then u else neg4 u
    2 + 2 * eqAngle3 w.x1 w.x2 + (if 0 ≤ w.x0 then 0 else 1)

private theorem skewGe2Sector8_lt_eight (u : Vec4Z) : skewGe2Sector8 u < 8 := by
  unfold skewGe2Sector8
  by_cases hcap : 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3)
  · rw [ite_eq_left hcap]; split <;> omega
  · rw [ite_eq_right hcap]
    have h := eqAngle3_lt_three (if upperHalf2 u.x1 u.x2 then u else neg4 u).x1
      (if upperHalf2 u.x1 u.x2 then u else neg4 u).x2
    dsimp only
    by_cases h0 : 0 ≤ (if upperHalf2 u.x1 u.x2 then u else neg4 u).x0
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]; omega

private theorem skewGe2Sector8_neg (u : Vec4Z) : skewGe2Sector8 (neg4 u) = skewGe2Sector8 u := by
  unfold skewGe2Sector8
  have hdot : dot4 (neg4 u) (neg4 u) = dot4 u u := dot4_neg_neg u u
  have hsq : (neg4 u).x0 * (neg4 u).x0 + (neg4 u).x3 * (neg4 u).x3 =
      u.x0 * u.x0 + u.x3 * u.x3 := by unfold neg4; grind
  have hprod : (neg4 u).x0 * (neg4 u).x3 = u.x0 * u.x3 := by unfold neg4; grind
  rw [hdot, hsq, hprod]
  by_cases hcap : 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3)
  · simp only [hcap, ↓reduceIte]
  · rw [ite_eq_right hcap, ite_eq_right hcap]
    by_cases hzero : u.x1 = 0 ∧ u.x2 = 0
    · rcases hzero with ⟨hz1, hz2⟩
      have h0 : dot4 u u = u.x0 * u.x0 + u.x3 * u.x3 := by
        unfold dot4; rw [hz1, hz2]; omega
      have hs0 := sq_nonneg_p u.x0
      have hs3 := sq_nonneg_p u.x3
      have hx0 := sq_zero_imp_zero u.x0 (by omega)
      have hx3 := sq_zero_imp_zero u.x3 (by omega)
      have hnu : neg4 u = u := by
        cases u; dsimp at hx0 hx3 hz1 hz2; subst hx0 hx3 hz1 hz2; rfl
      simp only [hnu]
    · have hneg_uh : upperHalf2 (neg4 u).x1 (neg4 u).x2 = !(upperHalf2 u.x1 u.x2) := by
        unfold neg4; exact upperHalf2_neg u.x1 u.x2 hzero
      have hnn := neg4_neg4 u
      by_cases hu : upperHalf2 u.x1 u.x2 = true
      · have hnu : upperHalf2 (neg4 u).x1 (neg4 u).x2 = false := by rw [hneg_uh, hu]; rfl
        simp only [hu, hnu, hnn, ↓reduceIte, Bool.false_eq_true]
      · have huf : upperHalf2 u.x1 u.x2 = false := by cases hv : upperHalf2 u.x1 u.x2 <;> simp_all
        have hnu : upperHalf2 (neg4 u).x1 (neg4 u).x2 = true := by rw [hneg_uh, huf]; rfl
        simp only [huf, hnu, ↓reduceIte, Bool.false_eq_true]

private theorem skew_eq_sector_split (u : Vec4Z)
    (hcap : ¬(11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3))) :
    skewGe2Sector8 u =
    2 + 2 * eqAngle3 (if upperHalf2 u.x1 u.x2 then u else neg4 u).x1
      (if upperHalf2 u.x1 u.x2 then u else neg4 u).x2 +
    (if 0 ≤ (if upperHalf2 u.x1 u.x2 then u else neg4 u).x0 then 0 else 1) := by
  unfold skewGe2Sector8; rw [ite_eq_right hcap]

private theorem skew_polar_single_bound (p q : Int) (hq : 0 < q) (hpq : 2 * q ≤ p) (u : Vec4Z)
    (hu_eq : p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3))
    (hu_cap : 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3)) :
    dot4 u u ≤ 4 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) := by
  let nu := dot4 u u
  let su := u.x0 * u.x0 + u.x3 * u.x3
  let lu := u.x1 * u.x1 + u.x2 * u.x2
  let du := u.x0 * u.x0 - u.x3 * u.x3
  have hnu_eq : nu = su + lu := by dsimp [nu, su, lu]; unfold dot4; omega
  have hlu_nn : 0 ≤ lu := by have := sq_nonneg_p u.x1; have := sq_nonneg_p u.x2; dsimp [lu]; omega
  have hsu_nn : 0 ≤ su := by have := sq_nonneg_p u.x0; have := sq_nonneg_p u.x3; dsimp [su]; omega
  have hnu_nn : 0 ≤ nu := dot4_nonneg u
  have hlu_bd : 20 * lu ≤ 9 * nu := by omega
  have hsu_bd : 11 * nu ≤ 20 * su := by omega
  have hdu_le_lu : -lu ≤ 2 * du ∧ 2 * du ≤ lu := by
    have hp_pos : 0 < p := by omega
    have h1 : p * (lu - 2 * du) = (p - 2 * q) * lu + 4 * q * (u.x1 * u.x1) := by
      dsimp [lu, du]; grind
    have h2 : p * (lu + 2 * du) = (p - 2 * q) * lu + 4 * q * (u.x2 * u.x2) := by
      dsimp [lu, du]; grind
    have hnn1 : 0 ≤ (p - 2 * q) * lu + 4 * q * (u.x1 * u.x1) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hlu_nn) (Int.mul_nonneg (by omega) (sq_nonneg_p u.x1))
    have hnn2 : 0 ≤ (p - 2 * q) * lu + 4 * q * (u.x2 * u.x2) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) hlu_nn) (Int.mul_nonneg (by omega) (sq_nonneg_p u.x2))
    have ha := nonneg_of_mul_nonneg_pos p (lu - 2 * du) hp_pos (by rw [h1]; exact hnn1)
    have hb := nonneg_of_mul_nonneg_pos p (lu + 2 * du) hp_pos (by rw [h2]; exact hnn2)
    omega
  have hdu_bd : -9 * nu ≤ 40 * du ∧ 40 * du ≤ 9 * nu := by omega
  have hdu_sq : (40 * du) * (40 * du) ≤ (9 * nu) * (9 * nu) := by
    by_cases h0 : 0 ≤ 40 * du
    · exact Int.mul_le_mul hdu_bd.2 hdu_bd.2 h0 (by omega)
    · have := Int.mul_le_mul (by omega : -(40 * du) ≤ 9 * nu) (by omega : -(40 * du) ≤ 9 * nu) (by omega) (by omega)
      grind
  have hsu_sq : (22 * nu) * (22 * nu) ≤ (40 * su) * (40 * su) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hid := prod_sq_diff_40 u.x0 u.x3
  change 6400 * ((u.x0 * u.x3) * (u.x0 * u.x3)) = (40 * su) * (40 * su) - (40 * du) * (40 * du) at hid
  have h403 : 403 * (nu * nu) ≤ 6400 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by
    have h22 : (22 * nu) * (22 * nu) = 484 * (nu * nu) := by grind
    have h9 : (9 * nu) * (9 * nu) = 81 * (nu * nu) := by grind
    omega
  have h400 : 400 * (nu * nu) ≤ 403 * (nu * nu) := Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg_p nu)
  have hprod_sq : nu * nu ≤ 16 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by
    have := nonneg_of_mul_nonneg_pos 400 (16 * ((u.x0 * u.x3) * (u.x0 * u.x3)) - nu * nu) (by omega) (by grind)
    omega
  have h4sq : (4 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
      (4 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) =
      16 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by
    calc _ = 16 * ((if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
                   (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) := by grind
      _ = 16 * ((u.x0 * u.x3) * (u.x0 * u.x3)) := by rw [iabs_sq]
  exact sq_le_imp_le_of_nonneg nu _ hnu_nn (Int.mul_nonneg (by omega) (iabs_nonneg _)) (by rw [h4sq]; exact hprod_sq)

private theorem skew_polar_cap_bound (p q : Int) (hq : 0 < q) (hpq : 2 * q ≤ p)
    (u v : Vec4Z)
    (hu_eq : p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3))
    (hv_eq : p * (v.x0 * v.x0) + q * (v.x1 * v.x1) = q * (v.x2 * v.x2) + p * (v.x3 * v.x3))
    (hu_cap : 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3))
    (hv_cap : 11 * dot4 v v < 20 * (v.x0 * v.x0 + v.x3 * v.x3))
    (hSameSign : (if 0 ≤ u.x0 * u.x3 then (0 : Nat) else 1) = (if 0 ≤ v.x0 * v.x3 then 0 else 1)) :
    dot4 u u * dot4 v v ≤ 1331200 * (dot4 u v * dot4 u v) := by
  let nu := dot4 u u
  let nv := dot4 v v
  let lu := u.x1 * u.x1 + u.x2 * u.x2
  let lv := v.x1 * v.x1 + v.x2 * v.x2
  have hnu_nn : 0 ≤ nu := dot4_nonneg u
  have hnv_nn : 0 ≤ nv := dot4_nonneg v
  have hlu_bd : 20 * lu ≤ 9 * nu := by
    have : nu = (u.x0 * u.x0 + u.x3 * u.x3) + lu := by dsimp [nu, lu]; unfold dot4; omega
    omega
  have hlv_bd : 20 * lv ≤ 9 * nv := by
    have : nv = (v.x0 * v.x0 + v.x3 * v.x3) + lv := by dsimp [nv, lv]; unfold dot4; omega
    omega
  have hu03_bd := skew_polar_single_bound p q hq hpq u hu_eq hu_cap
  have hv03_bd := skew_polar_single_bound p q hq hpq v hv_eq hv_cap
  have hcross_nn : 0 ≤ (u.x0 * v.x0) * (u.x3 * v.x3) := by
    have heq : (u.x0 * v.x0) * (u.x3 * v.x3) = (u.x0 * u.x3) * (v.x0 * v.x3) := by grind
    rw [heq]; exact prod_nonneg_of_same_sign_nat _ _ hSameSign
  let A : Int := if 0 ≤ u.x0 * v.x0 + u.x3 * v.x3 then u.x0 * v.x0 + u.x3 * v.x3 else -(u.x0 * v.x0 + u.x3 * v.x3)
  let B : Int := u.x1 * v.x1 + u.x2 * v.x2
  have hA_ge : 0 ≤ A := iabs_nonneg _
  have hA2 : nu * nv ≤ 4 * (A * A) := by
    have hm := Int.mul_le_mul hu03_bd hv03_bd hnv_nn (Int.mul_nonneg (by omega) (iabs_nonneg _))
    have hprod_eq : (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3)) *
        (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3)) = (u.x0 * u.x3) * (v.x0 * v.x3) := by
      rw [iabs_mul]
      have hnn : 0 ≤ (u.x0 * u.x3) * (v.x0 * v.x3) := by
        have : (u.x0 * u.x3) * (v.x0 * v.x3) = (u.x0 * v.x0) * (u.x3 * v.x3) := by grind
        omega
      rw [ite_eq_left hnn]
    have h16 : nu * nv ≤ 16 * ((u.x0 * v.x0) * (u.x3 * v.x3)) := by
      calc nu * nv ≤ (4 * (if 0 ≤ u.x0 * u.x3 then u.x0 * u.x3 else -(u.x0 * u.x3))) *
                     (4 * (if 0 ≤ v.x0 * v.x3 then v.x0 * v.x3 else -(v.x0 * v.x3))) := hm
        _ = 16 * ((u.x0 * u.x3) * (v.x0 * v.x3)) := by rw [← hprod_eq]; grind
        _ = 16 * ((u.x0 * v.x0) * (u.x3 * v.x3)) := by grind
    have hamgm : 4 * ((u.x0 * v.x0) * (u.x3 * v.x3)) ≤
        (u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3) := by
      have := sq_nonneg_p (u.x0 * v.x0 - u.x3 * v.x3); grind
    have hAA : A * A = (u.x0 * v.x0 + u.x3 * v.x3) * (u.x0 * v.x0 + u.x3 * v.x3) := iabs_sq _
    omega
  have hB2 : 400 * (B * B) ≤ 81 * (nu * nv) := by
    have hcs := cauchy_schwarz_2 u.x1 u.x2 v.x1 v.x2
    have hm := Int.mul_le_mul hlu_bd hlv_bd (by
      have := sq_nonneg_p v.x1; have := sq_nonneg_p v.x2; dsimp [lv]; omega)
      (Int.mul_nonneg (by omega) hnu_nn)
    have h400 : 400 * (B * B) ≤ 400 * (lu * lv) := Int.mul_le_mul_of_nonneg_left hcs (by omega)
    have hl : (20 * lu) * (20 * lv) = 400 * (lu * lv) := by grind
    have hr : (9 * nu) * (9 * nv) = 81 * (nu * nv) := by grind
    rw [hl, hr] at hm; omega
  have hB_sq_le : (19 * B) * (19 * B) ≤ (18 * A) * (18 * A) := by
    have h1 : 400 * ((19 * B) * (19 * B)) = 361 * (400 * (B * B)) := by grind
    have h2 : 361 * (400 * (B * B)) ≤ 361 * (81 * (nu * nv)) := Int.mul_le_mul_of_nonneg_left hB2 (by omega)
    have h3 : 29241 * (nu * nv) ≤ 32400 * (nu * nv) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hnu_nn hnv_nn)
    have h4 : 32400 * (nu * nv) ≤ 32400 * (4 * (A * A)) := Int.mul_le_mul_of_nonneg_left hA2 (by omega)
    have h5 : 400 * ((18 * A) * (18 * A)) = 32400 * (4 * (A * A)) := by grind
    have := nonneg_of_mul_nonneg_pos 400 ((18 * A) * (18 * A) - (19 * B) * (19 * B)) (by omega) (by omega)
    omega
  have h19B := abs_le_of_sq_le (18 * A) (19 * B) (by omega) hB_sq_le
  have hdot_abs : A ≤ 19 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) := by
    have hdot_eq : dot4 u v = (u.x0 * v.x0 + u.x3 * v.x3) + B := by unfold dot4; dsimp [B]; omega
    by_cases hp : 0 ≤ u.x0 * v.x0 + u.x3 * v.x3
    · have hAe : A = u.x0 * v.x0 + u.x3 * v.x3 := by dsimp [A]; rw [ite_eq_left hp]
      have hd_ge : A ≤ 19 * dot4 u v := by omega
      split <;> omega
    · have hAe : A = -(u.x0 * v.x0 + u.x3 * v.x3) := by dsimp [A]; rw [ite_eq_right hp]
      have hd_le : 19 * dot4 u v ≤ -A := by omega
      split <;> omega
  have hsq_fin := Int.mul_le_mul hdot_abs hdot_abs hA_ge (Int.mul_nonneg (by omega) (iabs_nonneg _))
  have hd_sq := iabs_sq (dot4 u v)
  have hr : (19 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) *
      (19 * (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) = 361 * (dot4 u v * dot4 u v) := by
    calc _ = 361 * ((if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v)) *
                    (if 0 ≤ dot4 u v then dot4 u v else -(dot4 u v))) := by grind
      _ = 361 * (dot4 u v * dot4 u v) := by rw [hd_sq]
  rw [hr] at hsq_fin
  have h4 := Int.mul_le_mul_of_nonneg_left hsq_fin (by omega : (0 : Int) ≤ 4)
  have h1444 : 1444 * (dot4 u v * dot4 u v) ≤ 1331200 * (dot4 u v * dot4 u v) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg_p (dot4 u v))
  change nu * nv ≤ 1331200 * (dot4 u v * dot4 u v)
  omega

private theorem skew_side_b_bound (p q : Int) (hq : 0 < q) (hpq : 2 * q ≤ p) (w : Vec4Z)
    (hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3))
    (hw_eqb : 20 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w)
    (hw1 : 0 < w.x1) (hw2_ge : 0 ≤ w.x2) (hw_ang : 2 * w.x2 ≤ 3 * w.x1) :
    72 * (w.x3 * w.x3) ≤ 143 * (w.x1 * w.x1) ∧
    2 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ w.x1 * w.x1 := by
  have hsw : 9 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * (w.x1 * w.x1 + w.x2 * w.x2) := by
    unfold dot4 at hw_eqb; omega
  have hw2_sq : 4 * (w.x2 * w.x2) ≤ 9 * (w.x1 * w.x1) := by
    have hm := Int.mul_le_mul hw_ang hw_ang (by omega) (by omega)
    have hl : (2 * w.x2) * (2 * w.x2) = 4 * (w.x2 * w.x2) := by grind
    have hr : (3 * w.x1) * (3 * w.x1) = 9 * (w.x1 * w.x1) := by grind
    rw [hl, hr] at hm; exact hm
  have hdiff_bd : 2 * (w.x3 * w.x3 - w.x0 * w.x0) ≤ w.x1 * w.x1 := by
    have hp_pos : 0 < p := by omega
    have hsub : p * (w.x1 * w.x1 - 2 * (w.x3 * w.x3 - w.x0 * w.x0)) =
        (p - 2 * q) * (w.x1 * w.x1) + 2 * q * (w.x2 * w.x2) := by grind
    have hnn : 0 ≤ (p - 2 * q) * (w.x1 * w.x1) + 2 * q * (w.x2 * w.x2) :=
      Int.add_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_p w.x1)) (Int.mul_nonneg (by omega) (sq_nonneg_p w.x2))
    have := nonneg_of_mul_nonneg_pos p _ hp_pos (by rw [hsub]; exact hnn)
    omega
  refine ⟨?_, hdiff_bd⟩
  rcases Int.le_total (w.x2 * w.x2) (w.x1 * w.x1) with h12 | h21
  · have h36 : 36 * (w.x3 * w.x3) ≤ 31 * (w.x1 * w.x1) + 13 * (w.x2 * w.x2) := by
      have hp_pos : 0 < p := by omega
      have hsub : p * ((w.x1 * w.x1 - w.x2 * w.x2) - 2 * (w.x3 * w.x3 - w.x0 * w.x0)) =
          (p - 2 * q) * (w.x1 * w.x1 - w.x2 * w.x2) := by grind
      have hnn := Int.mul_nonneg (by omega : 0 ≤ p - 2 * q) (by omega : 0 ≤ w.x1 * w.x1 - w.x2 * w.x2)
      have := nonneg_of_mul_nonneg_pos p _ hp_pos (by rw [hsub]; exact hnn)
      omega
    have := sq_nonneg_p w.x1
    have := sq_nonneg_p w.x3
    omega
  · have hle30 : w.x3 * w.x3 ≤ w.x0 * w.x0 := by
      have hp_pos : 0 < p := by omega
      have hsub : p * (w.x0 * w.x0 - w.x3 * w.x3) = q * (w.x2 * w.x2 - w.x1 * w.x1) := by grind
      have := nonneg_of_mul_nonneg_pos p _ hp_pos (by
        rw [hsub]; exact Int.mul_nonneg (by omega) (by omega))
      omega
    have := sq_nonneg_p w.x1
    omega

private theorem skew_side_key_lemma (Ku Kv a b c d : Int)
    (hKu : 0 < Ku) (hKv : 0 < Kv)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hBA : 2 * (b * b - a * a) ≤ Ku) (hDC : 2 * (d * d - c * c) ≤ Kv)
    (hBbd : 72 * (b * b) ≤ 143 * Ku) (hDbd : 72 * (d * d) ≤ 143 * Kv)
    (hpos : a * c ≤ b * d) :
    144 * ((b * d - a * c) * (b * d - a * c)) ≤ 143 * (Ku * Kv) := by
  let A2 : Int := 2 * (a * a)
  let B2 : Int := 2 * (b * b)
  let C2 : Int := 2 * (c * c)
  let D2 : Int := 2 * (d * d)
  let M : Int := Ku * Kv
  have hM_pos : 0 < M := Int.mul_pos hKu hKv
  have hB2_nn : 0 ≤ B2 := Int.mul_nonneg (by omega) (sq_nonneg_p b)
  have hD2_nn : 0 ≤ D2 := Int.mul_nonneg (by omega) (sq_nonneg_p d)
  have hBbd' : 36 * B2 ≤ 143 * Ku := by dsimp [B2]; omega
  have hDbd' : 36 * D2 ≤ 143 * Kv := by dsimp [D2]; omega
  by_cases hBsmall : B2 ≤ Ku
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd)
      grind
    have h2 : 144 * ((b * b) * (d * d)) = 36 * (B2 * D2) := by dsimp [B2, D2]; grind
    have hm := Int.mul_le_mul hBsmall hDbd' (Int.mul_nonneg (by omega) hD2_nn) (by omega)
    have h3 : B2 * (36 * D2) = 36 * (B2 * D2) := by grind
    have h4 : Ku * (143 * Kv) = 143 * M := by dsimp [M]; grind
    omega
  by_cases hDsmall : D2 ≤ Kv
  · have h1 : (b * d - a * c) * (b * d - a * c) ≤ (b * b) * (d * d) := by
      have hle : b * d - a * c ≤ b * d := by have := Int.mul_nonneg ha hc; omega
      have := Int.mul_le_mul hle hle (by omega) (Int.mul_nonneg hb hd)
      grind
    have h2 : 144 * ((b * b) * (d * d)) = 36 * (B2 * D2) := by dsimp [B2, D2]; grind
    have hm := Int.mul_le_mul hBbd' hDsmall hD2_nn (by omega)
    have h3 : (36 * B2) * D2 = 36 * (B2 * D2) := by grind
    have h4 : (143 * Ku) * Kv = 143 * M := by dsimp [M]; grind
    omega
  let Q : Int := B2 * D2
  let P : Int := A2 * C2
  let tu : Int := 36 * (B2 - Ku)
  let tv : Int := 36 * (D2 - Kv)
  let A0 : Int := Ku * tv
  let B0 : Int := Kv * tu
  let W : Int := tu * tv
  let qs : Int := 1296 * Q
  let ps : Int := 1296 * P
  have hQ_ge_M : M ≤ Q := by
    have := Int.mul_le_mul (by omega : Ku ≤ B2) (by omega : Kv ≤ D2) (by omega) hB2_nn
    grind
  have hP_le_Q : P ≤ Q := by
    have hsq : (a * c) * (a * c) ≤ (b * d) * (b * d) :=
      Int.mul_le_mul hpos hpos (Int.mul_nonneg ha hc) (Int.mul_nonneg hb hd)
    dsimp [P, Q, A2, B2, C2, D2]; grind
  have htu_bds : 0 ≤ tu ∧ tu ≤ 107 * Ku := by dsimp [tu]; omega
  have htv_bds : 0 ≤ tv ∧ tv ≤ 107 * Kv := by dsimp [tv]; omega
  have hA0_bds : 0 ≤ A0 ∧ A0 ≤ 107 * M := by
    constructor
    · exact Int.mul_nonneg (by omega) htv_bds.1
    · have := Int.mul_le_mul_of_nonneg_left htv_bds.2 (by omega : 0 ≤ Ku); dsimp [A0, M]; grind
  have hB0_bds : 0 ≤ B0 ∧ B0 ≤ 107 * M := by
    constructor
    · exact Int.mul_nonneg (by omega) htu_bds.1
    · have := Int.mul_le_mul_of_nonneg_left htu_bds.2 (by omega : 0 ≤ Kv); dsimp [B0, M]; grind
  have hW_le_ps : W ≤ ps := by
    have h1 : tu ≤ 36 * A2 := by dsimp [tu, A2, B2]; omega
    have h2 : tv ≤ 36 * C2 := by dsimp [tv, C2, D2]; omega
    have := Int.mul_le_mul h1 h2 htv_bds.1 (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg_p a)))
    dsimp [W, ps, P]; grind
  have hqs_eq : qs = 1296 * M + 36 * (A0 + B0) + W := by
    dsimp [qs, Q, M, A0, B0, W, tu, tv]; grind
  have hMW_eq : M * W = A0 * B0 := by
    dsimp [M, W, A0, B0]; grind
  have hlin : 144 * ((b * d - a * c) * (b * d - a * c)) =
      36 * Q + 36 * P - 288 * (a * b * c * d) := by
    dsimp [Q, P, A2, B2, C2, D2]; grind
  by_cases hX : 36 * Q + 36 * P - 143 * M ≤ 0
  · have habcd : 0 ≤ a * b * c * d :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd
    omega
  · let Fbig (x : Int) : Int := 4 * qs * x - (qs + x - 5148 * M) * (qs + x - 5148 * M)
    have hF_qs : 0 ≤ Fbig qs := by
      have hid : Fbig qs = 5148 * M * (4 * qs - 5148 * M) := by dsimp [Fbig]; grind
      rw [hid]
      exact Int.mul_nonneg (by omega) (by dsimp [qs]; omega)
    have hconc : ∀ p0 : Int, p0 ≤ ps → 0 ≤ Fbig p0 → 0 ≤ Fbig ps := by
      intro p0 hp0 hFp0
      by_cases hpeq : p0 = qs
      · have hps_eq : ps = qs := by dsimp [ps, qs] at hpeq ⊢; omega
        rw [hps_eq]; exact hF_qs
      · have hpos_span : 0 < qs - p0 := by dsimp [ps, qs] at hp0 ⊢; omega
        have hid : (qs - p0) * Fbig ps =
            (qs - ps) * Fbig p0 + (ps - p0) * Fbig qs +
            (qs - p0) * (ps - p0) * (qs - ps) := by dsimp [Fbig]; grind
        have h1 : 0 ≤ (qs - ps) * Fbig p0 := Int.mul_nonneg (by dsimp [ps, qs]; omega) hFp0
        have h2 : 0 ≤ (ps - p0) * Fbig qs := Int.mul_nonneg (by omega) hF_qs
        have h3 : 0 ≤ (qs - p0) * (ps - p0) * (qs - ps) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by dsimp [ps, qs]; omega)
        exact nonneg_of_mul_nonneg_pos (qs - p0) (Fbig ps) hpos_span (by omega)
    have hF_ps : 0 ≤ Fbig ps := by
      by_cases hS : 0 ≤ 18 * (A0 + B0) + W - 1926 * M
      · apply hconc W hW_le_ps
        have hid : Fbig W = 4 * (3852 * M * (18 * (A0 + B0) + W - 1926 * M) +
            324 * (A0 + 107 * M - B0) * (B0 + 107 * M - A0)) := by
          dsimp [Fbig]
          rw [hqs_eq]
          have hstep : (1296 * M + 36 * (A0 + B0) + W) * W -
              (18 * (A0 + B0) + W - 1926 * M) * (18 * (A0 + B0) + W - 1926 * M) =
              1296 * (M * W) - 324 * (A0 + B0) * (A0 + B0) +
              3852 * M * (18 * (A0 + B0) + W - 1926 * M) +
              324 * (107 * M) * (107 * M) := by grind
          have hsub : 1296 * (M * W) - 324 * (A0 + B0) * (A0 + B0) +
              324 * (107 * M) * (107 * M) =
              324 * (A0 + 107 * M - B0) * (B0 + 107 * M - A0) := by
            rw [hMW_eq]; grind
          grind
        rw [hid]
        exact Int.mul_nonneg (by omega) (Int.add_nonneg
          (Int.mul_nonneg (by omega) hS)
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)))
      · let p1 : Int := 5148 * M - qs
        have hp1_le : p1 ≤ ps := by
          have h36 : 36 * (143 * M) ≤ 36 * (36 * Q + 36 * P) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h36a : 36 * (143 * M) = 5148 * M := by grind
          have h36b : 36 * (36 * Q + 36 * P) = 1296 * Q + 1296 * P := by grind
          dsimp only [p1, qs, ps]; omega
        have hp1_nn : 0 ≤ p1 := by
          have hW_nn : 0 ≤ W := Int.mul_nonneg htu_bds.1 htv_bds.1
          dsimp [p1]; rw [hqs_eq]; omega
        apply hconc p1 hp1_le
        have hid : Fbig p1 = 4 * qs * p1 := by dsimp [Fbig, p1]; grind
        rw [hid]
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by dsimp [qs]; omega)) hp1_nn
    have hF_orig : (36 * Q + 36 * P - 143 * M) * (36 * Q + 36 * P - 143 * M) ≤
        5184 * (Q * P) := by
      have hid : Fbig ps = 1296 * (5184 * (Q * P) -
          (36 * Q + 36 * P - 143 * M) * (36 * Q + 36 * P - 143 * M)) := by
        dsimp [Fbig, qs, ps]; grind
      have := nonneg_of_mul_nonneg_pos 1296 _ (by omega) (by rw [← hid]; exact hF_ps)
      omega
    have h72_sq : 5184 * (Q * P) = (288 * (a * b * c * d)) * (288 * (a * b * c * d)) := by
      dsimp [Q, P, A2, B2, C2, D2]; grind
    have hlin_bd : 36 * Q + 36 * P - 143 * M ≤ 288 * (a * b * c * d) :=
      sq_le_imp_le_of_nonneg _ _ (by omega)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd))
        (by rw [← h72_sq]; exact hF_orig)
    omega

private theorem skew_side_pair_bound (p q : Int) (hq : 0 < q) (hpq : 2 * q ≤ p)
    (w z : Vec4Z)
    (hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3))
    (hz_eq : p * (z.x0 * z.x0) + q * (z.x1 * z.x1) = q * (z.x2 * z.x2) + p * (z.x3 * z.x3))
    (hw_eqb : 20 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w)
    (hz_eqb : 20 * (z.x0 * z.x0 + z.x3 * z.x3) ≤ 11 * dot4 z z)
    (hw1 : 0 < w.x1) (hw2_ge : 0 ≤ w.x2) (hw_ang : 2 * w.x2 ≤ 3 * w.x1)
    (hz1 : 0 < z.x1) (hz2_ge : 0 ≤ z.x2) (hz_ang : 2 * z.x2 ≤ 3 * z.x1)
    (h0_nn : 0 ≤ w.x0 * z.x0) :
    dot4 w w * dot4 z z ≤ 1331200 * (dot4 w z * dot4 w z) := by
  have hw_b := skew_side_b_bound p q hq hpq w hw_eq hw_eqb hw1 hw2_ge hw_ang
  have hz_b := skew_side_b_bound p q hq hpq z hz_eq hz_eqb hz1 hz2_ge hz_ang
  have h12 := eqAngle3_case0_bound w.x1 w.x2 z.x1 z.x2 hw1 hw2_ge hw_ang hz1 hz2_ge hz_ang
  let E : Int := w.x1 * z.x1 + w.x2 * z.x2
  let C : Int := w.x0 * z.x0 + w.x3 * z.x3
  have hE_ge_prod : w.x1 * z.x1 ≤ E := by
    have := Int.mul_nonneg hw2_ge hz2_ge; dsimp [E]; omega
  have hE_pos : 0 < E := by
    have := Int.mul_pos hw1 hz1; omega
  have hE_le_288 : E ≤ 288 * dot4 w z := by
    have hdot_eq : dot4 w z = C + E := by unfold dot4; dsimp [C, E]; omega
    by_cases hC_nn : 0 ≤ C
    · omega
    · let a : Int := if 0 ≤ w.x0 then w.x0 else -w.x0
      let b : Int := if 0 ≤ w.x3 then w.x3 else -w.x3
      let c : Int := if 0 ≤ z.x0 then z.x0 else -z.x0
      let d : Int := if 0 ≤ z.x3 then z.x3 else -z.x3
      have hac : a * c = w.x0 * z.x0 := by
        dsimp [a, c]; rw [iabs_mul, ite_eq_left h0_nn]
      have h3_neg : w.x3 * z.x3 < 0 := by dsimp [C] at hC_nn; omega
      have hbd : b * d = -(w.x3 * z.x3) := by
        dsimp [b, d]; rw [iabs_mul, ite_eq_right (by omega : ¬(0 ≤ w.x3 * z.x3))]
      have hpos : a * c ≤ b * d := by omega
      have hkey := skew_side_key_lemma (w.x1 * w.x1) (z.x1 * z.x1) a b c d
        (Int.mul_pos hw1 hw1) (Int.mul_pos hz1 hz1)
        (iabs_nonneg w.x0) (iabs_nonneg w.x3) (iabs_nonneg z.x0) (iabs_nonneg z.x3)
        (by dsimp [a, b]; rw [iabs_sq, iabs_sq]; exact hw_b.2)
        (by dsimp [c, d]; rw [iabs_sq, iabs_sq]; exact hz_b.2)
        (by dsimp [b]; rw [iabs_sq]; exact hw_b.1)
        (by dsimp [d]; rw [iabs_sq]; exact hz_b.1)
        hpos
      have hC_sq : C * C = (b * d - a * c) * (b * d - a * c) := by
        have : -C = b * d - a * c := by dsimp [C]; omega
        rw [← this]; grind
      have hE_sq : (w.x1 * w.x1) * (z.x1 * z.x1) ≤ E * E := by
        have := Int.mul_le_mul hE_ge_prod hE_ge_prod (Int.mul_nonneg (by omega) (by omega)) (by omega)
        grind
      have h288 : (288 * (-C)) * (288 * (-C)) ≤ (287 * E) * (287 * E) := by
        have h1 : 144 * (C * C) ≤ 143 * (E * E) := by
          have := Int.mul_le_mul_of_nonneg_left hE_sq (by omega : (0 : Int) ≤ 143)
          rw [hC_sq]; omega
        have h2 : 576 * (144 * (C * C)) ≤ 576 * (143 * (E * E)) :=
          Int.mul_le_mul_of_nonneg_left h1 (by omega)
        have h3 : 82368 * (E * E) ≤ 82369 * (E * E) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg_p E)
        have hl : (288 * (-C)) * (288 * (-C)) = 576 * (144 * (C * C)) := by grind
        have hr : (287 * E) * (287 * E) = 82369 * (E * E) := by grind
        have hm : 576 * (143 * (E * E)) = 82368 * (E * E) := by grind
        omega
      have hlin := sq_le_imp_le_of_nonneg (288 * (-C)) (287 * E) (by omega) (by omega) h288
      omega
  have hnw_bd : 9 * dot4 w w ≤ 20 * (w.x1 * w.x1 + w.x2 * w.x2) := by
    unfold dot4 at hw_eqb ⊢; omega
  have hnz_bd : 9 * dot4 z z ≤ 20 * (z.x1 * z.x1 + z.x2 * z.x2) := by
    unfold dot4 at hz_eqb ⊢; omega
  have hnm := Int.mul_le_mul hnw_bd hnz_bd
    (Int.mul_nonneg (by omega) (dot4_nonneg z))
    (Int.mul_nonneg (by omega) (by have := sq_nonneg_p w.x1; have := sq_nonneg_p w.x2; omega))
  have hd_sq := Int.mul_le_mul hE_le_288 hE_le_288 (by omega) (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left h12.2 (by omega : (0 : Int) ≤ 100)
  have h2 := Int.mul_le_mul_of_nonneg_left hd_sq (by omega : (0 : Int) ≤ 1300)
  have h81_l : 81 * (dot4 w w * dot4 z z) = (9 * dot4 w w) * (9 * dot4 z z) := by grind
  have h400 : 100 * (4 * ((w.x1 * w.x1 + w.x2 * w.x2) * (z.x1 * z.x1 + z.x2 * z.x2))) =
      (20 * (w.x1 * w.x1 + w.x2 * w.x2)) * (20 * (z.x1 * z.x1 + z.x2 * z.x2)) := by grind
  have h1300 : 100 * (13 * ((w.x1 * z.x1 + w.x2 * z.x2) * (w.x1 * z.x1 + w.x2 * z.x2))) =
      1300 * (E * E) := by dsimp [E]; grind
  have hfin_r : 1300 * ((288 * dot4 w z) * (288 * dot4 w z)) =
      81 * (1331200 * (dot4 w z * dot4 w z)) := by grind
  have h81 : 81 * (dot4 w w * dot4 z z) ≤ 81 * (1331200 * (dot4 w z * dot4 w z)) := by omega
  have := nonneg_of_mul_nonneg_pos 81
    (1331200 * (dot4 w z * dot4 w z) - dot4 w w * dot4 z z) (by omega) (by grind)
  omega

theorem skew_h_kappa_ge2_eight_part_universal_barrier (p q : Int) (u v : Vec4Z) :
    skewGe2Sector8 u < 8 ∧
    skewGe2Sector8 (neg4 u) = skewGe2Sector8 u ∧
    ((0 < q ∧ 2 * q ≤ p ∧
      p * (u.x0 * u.x0) + q * (u.x1 * u.x1) = q * (u.x2 * u.x2) + p * (u.x3 * u.x3) ∧
      p * (v.x0 * v.x0) + q * (v.x1 * v.x1) = q * (v.x2 * v.x2) + p * (v.x3 * v.x3) ∧
      skewGe2Sector8 u = skewGe2Sector8 v) →
      dot4 u u * dot4 v v ≤ 1331200 * (dot4 u v * dot4 u v)) := by
  refine ⟨skewGe2Sector8_lt_eight u, skewGe2Sector8_neg u, ?_⟩
  intro ⟨hq, hpq, hu_eq, hv_eq, hSec⟩
  by_cases hu_cap : 11 * dot4 u u < 20 * (u.x0 * u.x0 + u.x3 * u.x3)
  · by_cases hv_cap : 11 * dot4 v v < 20 * (v.x0 * v.x0 + v.x3 * v.x3)
    · have hsgn : (if 0 ≤ u.x0 * u.x3 then (0 : Nat) else 1) = (if 0 ≤ v.x0 * v.x3 then 0 else 1) := by
        unfold skewGe2Sector8 at hSec; rw [ite_eq_left hu_cap, ite_eq_left hv_cap] at hSec; exact hSec
      exact skew_polar_cap_bound p q hq hpq u v hu_eq hv_eq hu_cap hv_cap hsgn
    · have hu_lt : skewGe2Sector8 u < 2 := by
        unfold skewGe2Sector8; rw [ite_eq_left hu_cap]; split <;> omega
      have hv_ge : 2 ≤ skewGe2Sector8 v := by rw [skew_eq_sector_split v hv_cap]; omega
      omega
  · by_cases hv_cap : 11 * dot4 v v < 20 * (v.x0 * v.x0 + v.x3 * v.x3)
    · have hu_ge : 2 ≤ skewGe2Sector8 u := by rw [skew_eq_sector_split u hu_cap]; omega
      have hv_lt : skewGe2Sector8 v < 2 := by
        unfold skewGe2Sector8; rw [ite_eq_left hv_cap]; split <;> omega
      omega
    · by_cases huz : dot4 u u = 0
      · rw [huz]; have := sq_nonneg_p (dot4 u v); omega
      by_cases hvz : dot4 v v = 0
      · rw [hvz]; have := sq_nonneg_p (dot4 u v); omega
      have hu_pos : 0 < dot4 u u := by have := dot4_nonneg u; omega
      have hv_pos : 0 < dot4 v v := by have := dot4_nonneg v; omega
      have hu_p12 : 0 < u.x1 * u.x1 + u.x2 * u.x2 := by
        have : dot4 u u = (u.x0 * u.x0 + u.x3 * u.x3) + (u.x1 * u.x1 + u.x2 * u.x2) := by unfold dot4; omega
        omega
      have hv_p12 : 0 < v.x1 * v.x1 + v.x2 * v.x2 := by
        have : dot4 v v = (v.x0 * v.x0 + v.x3 * v.x3) + (v.x1 * v.x1 + v.x2 * v.x2) := by unfold dot4; omega
        omega
      let w := if upperHalf2 u.x1 u.x2 then u else neg4 u
      let z := if upperHalf2 v.x1 v.x2 then v else neg4 v
      have hsec_eq : 2 + 2 * eqAngle3 w.x1 w.x2 + (if 0 ≤ w.x0 then 0 else 1) =
          2 + 2 * eqAngle3 z.x1 z.x2 + (if 0 ≤ z.x0 then 0 else 1) := by
        rw [skew_eq_sector_split u hu_cap, skew_eq_sector_split v hv_cap] at hSec; exact hSec
      have hw_u : upperHalf2 w.x1 w.x2 = true := by
        dsimp [w]; by_cases hu : upperHalf2 u.x1 u.x2 = true
        · rw [ite_eq_left hu]; exact hu
        · rw [ite_eq_right hu]; unfold neg4
          rw [upperHalf2_neg u.x1 u.x2 (by intro ⟨h1, h2⟩; rw [h1, h2] at hu_p12; omega)]
          cases hv : upperHalf2 u.x1 u.x2 <;> simp_all
      have hz_u : upperHalf2 z.x1 z.x2 = true := by
        dsimp [z]; by_cases hu : upperHalf2 v.x1 v.x2 = true
        · rw [ite_eq_left hu]; exact hu
        · rw [ite_eq_right hu]; unfold neg4
          rw [upperHalf2_neg v.x1 v.x2 (by intro ⟨h1, h2⟩; rw [h1, h2] at hv_p12; omega)]
          cases hv : upperHalf2 v.x1 v.x2 <;> simp_all
      have hw_eq : p * (w.x0 * w.x0) + q * (w.x1 * w.x1) = q * (w.x2 * w.x2) + p * (w.x3 * w.x3) := by
        dsimp [w]; by_cases hu : upperHalf2 u.x1 u.x2 = true
        · rw [ite_eq_left hu]; exact hu_eq
        · rw [ite_eq_right hu]; unfold neg4; grind
      have hz_eq : p * (z.x0 * z.x0) + q * (z.x1 * z.x1) = q * (z.x2 * z.x2) + p * (z.x3 * z.x3) := by
        dsimp [z]; by_cases hu : upperHalf2 v.x1 v.x2 = true
        · rw [ite_eq_left hu]; exact hv_eq
        · rw [ite_eq_right hu]; unfold neg4; grind
      have hnw_eq : dot4 w w = dot4 u u := by
        dsimp [w]; split
        · rfl
        · exact dot4_neg_neg u u
      have hnz_eq : dot4 z z = dot4 v v := by
        dsimp [z]; split
        · rfl
        · exact dot4_neg_neg v v
      have hdot_sq : dot4 w z * dot4 w z = dot4 u v * dot4 u v := by
        dsimp [w, z]; split <;> split
        · rfl
        · rw [dot4_neg_right]; grind
        · rw [dot4_neg_left]; grind
        · rw [dot4_neg_neg]
      have hw_eqb : 20 * (w.x0 * w.x0 + w.x3 * w.x3) ≤ 11 * dot4 w w := by
        have h03 : w.x0 * w.x0 + w.x3 * w.x3 = u.x0 * u.x0 + u.x3 * u.x3 := by
          dsimp [w]; split
          · rfl
          · unfold neg4; grind
        rw [hnw_eq, h03]; omega
      have hz_eqb : 20 * (z.x0 * z.x0 + z.x3 * z.x3) ≤ 11 * dot4 z z := by
        have h03 : z.x0 * z.x0 + z.x3 * z.x3 = v.x0 * v.x0 + v.x3 * v.x3 := by
          dsimp [z]; split
          · rfl
          · unfold neg4; grind
        rw [hnz_eq, h03]; omega
      have hbit_w : (if 0 ≤ w.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      have hbit_z : (if 0 ≤ z.x0 then (0 : Nat) else 1) < 2 := by split <;> omega
      have hang_eq : eqAngle3 w.x1 w.x2 = eqAngle3 z.x1 z.x2 := by omega
      have hsgn_eq : (if 0 ≤ w.x0 then (0 : Nat) else 1) = (if 0 ≤ z.x0 then 0 else 1) := by omega
      have h0_nn : 0 ≤ w.x0 * z.x0 := prod_nonneg_of_same_sign_nat w.x0 z.x0 hsgn_eq
      have hw2_ge : 0 ≤ w.x2 := by
        unfold upperHalf2 at hw_u
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw_u; omega
      have hz2_ge : 0 ≤ z.x2 := by
        unfold upperHalf2 at hz_u
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz_u; omega
      have hw_nz : w.x1 ≠ 0 ∨ w.x2 ≠ 0 := by
        unfold upperHalf2 at hw_u
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw_u; omega
      have hz_nz : z.x1 ≠ 0 ∨ z.x2 ≠ 0 := by
        unfold upperHalf2 at hz_u
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz_u; omega
      rw [← hnw_eq, ← hnz_eq, ← hdot_sq]
      unfold eqAngle3 at hang_eq
      by_cases hw0 : 0 < w.x1 ∧ 2 * w.x2 ≤ 3 * w.x1
      · have hw0b : (decide (0 < w.x1) && decide (2 * w.x2 ≤ 3 * w.x1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hw0
        by_cases hz0 : 0 < z.x1 ∧ 2 * z.x2 ≤ 3 * z.x1
        · exact skew_side_pair_bound p q hq hpq w z hw_eq hz_eq hw_eqb hz_eqb
            hw0.1 hw2_ge hw0.2 hz0.1 hz2_ge hz0.2 h0_nn
        · have hz0b := and_decide_false hz0
          simp only [hw0b, hz0b, ↓reduceIte, Bool.false_eq_true] at hang_eq
          split at hang_eq <;> omega
      · have hw0b := and_decide_false hw0
        by_cases hz0 : 0 < z.x1 ∧ 2 * z.x2 ≤ 3 * z.x1
        · have hz0b : (decide (0 < z.x1) && decide (2 * z.x2 ≤ 3 * z.x1)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hz0
          simp only [hw0b, hz0b, ↓reduceIte, Bool.false_eq_true] at hang_eq
          split at hang_eq <;> omega
        · have hz0b := and_decide_false hz0
          simp only [hw0b, hz0b, Bool.false_eq_true, ↓reduceIte] at hang_eq
          by_cases hw1 : 3 * w.x1 < 2 * w.x2 ∧ -3 * w.x1 < 2 * w.x2
          · have hw1b : (decide (3 * w.x1 < 2 * w.x2) && decide (-3 * w.x1 < 2 * w.x2)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hw1
            by_cases hz1 : 3 * z.x1 < 2 * z.x2 ∧ -3 * z.x1 < 2 * z.x2
            · have h12 := eqAngle3_case1_bound w.x1 w.x2 z.x1 z.x2 hw1.1 hw1.2 hz1.1 hz1.2
              have hw1_lt_w2 : w.x1 * w.x1 ≤ w.x2 * w.x2 := by
                have h1 : 3 * (if 0 ≤ w.x1 then w.x1 else -w.x1) ≤ 2 * w.x2 := by split <;> omega
                have hm := Int.mul_le_mul h1 h1 (Int.mul_nonneg (by omega) (iabs_nonneg _)) (by omega)
                have h9 : 9 * (w.x1 * w.x1) = (3 * (if 0 ≤ w.x1 then w.x1 else -w.x1)) *
                    (3 * (if 0 ≤ w.x1 then w.x1 else -w.x1)) := by
                  calc _ = 9 * ((if 0 ≤ w.x1 then w.x1 else -w.x1) * (if 0 ≤ w.x1 then w.x1 else -w.x1)) := by rw [iabs_sq]
                    _ = _ := by grind
                have h4 : (2 * w.x2) * (2 * w.x2) = 4 * (w.x2 * w.x2) := by grind
                have := sq_nonneg_p w.x1; omega
              have hz1_lt_z2 : z.x1 * z.x1 ≤ z.x2 * z.x2 := by
                have h1 : 3 * (if 0 ≤ z.x1 then z.x1 else -z.x1) ≤ 2 * z.x2 := by split <;> omega
                have hm := Int.mul_le_mul h1 h1 (Int.mul_nonneg (by omega) (iabs_nonneg _)) (by omega)
                have h9 : 9 * (z.x1 * z.x1) = (3 * (if 0 ≤ z.x1 then z.x1 else -z.x1)) *
                    (3 * (if 0 ≤ z.x1 then z.x1 else -z.x1)) := by
                  calc _ = 9 * ((if 0 ≤ z.x1 then z.x1 else -z.x1) * (if 0 ≤ z.x1 then z.x1 else -z.x1)) := by rw [iabs_sq]
                    _ = _ := by grind
                have h4 : (2 * z.x2) * (2 * z.x2) = 4 * (z.x2 * z.x2) := by grind
                have := sq_nonneg_p z.x1; omega
              have hw3_le : w.x3 * w.x3 ≤ w.x0 * w.x0 := by
                have hsub : p * (w.x0 * w.x0 - w.x3 * w.x3) = q * (w.x2 * w.x2 - w.x1 * w.x1) := by grind
                have := nonneg_of_mul_nonneg_pos p (w.x0 * w.x0 - w.x3 * w.x3) (by omega)
                  (by rw [hsub]; exact Int.mul_nonneg (by omega) (by omega))
                omega
              have hz3_le : z.x3 * z.x3 ≤ z.x0 * z.x0 := by
                have hsub : p * (z.x0 * z.x0 - z.x3 * z.x3) = q * (z.x2 * z.x2 - z.x1 * z.x1) := by grind
                have := nonneg_of_mul_nonneg_pos p (z.x0 * z.x0 - z.x3 * z.x3) (by omega)
                  (by rw [hsub]; exact Int.mul_nonneg (by omega) (by omega))
                omega
              have h03_nn : 0 ≤ w.x0 * z.x0 + w.x3 * z.x3 := by
                have hsq3 : (w.x3 * z.x3) * (w.x3 * z.x3) ≤ (w.x0 * z.x0) * (w.x0 * z.x0) := by
                  have := Int.mul_le_mul hw3_le hz3_le (sq_nonneg_p z.x3) (sq_nonneg_p w.x0); grind
                have hb := abs_le_of_sq_le (w.x0 * z.x0) (w.x3 * z.x3) h0_nn hsq3
                omega
              have hge : w.x1 * z.x1 + w.x2 * z.x2 ≤ dot4 w z := by unfold dot4; omega
              have hdsq := Int.mul_le_mul hge hge (by omega) (by omega)
              have hnw_bd : 9 * dot4 w w ≤ 20 * (w.x1 * w.x1 + w.x2 * w.x2) := by unfold dot4 at hw_eqb ⊢; omega
              have hnz_bd : 9 * dot4 z z ≤ 20 * (z.x1 * z.x1 + z.x2 * z.x2) := by unfold dot4 at hz_eqb ⊢; omega
              have hnm := Int.mul_le_mul hnw_bd hnz_bd
                (Int.mul_nonneg (by omega) (dot4_nonneg z))
                (Int.mul_nonneg (by omega) (by have := sq_nonneg_p w.x1; have := sq_nonneg_p w.x2; omega))
              have hl : (9 * dot4 w w) * (9 * dot4 z z) = 81 * (dot4 w w * dot4 z z) := by grind
              have hr : (20 * (w.x1 * w.x1 + w.x2 * w.x2)) * (20 * (z.x1 * z.x1 + z.x2 * z.x2)) =
                  400 * ((w.x1 * w.x1 + w.x2 * w.x2) * (z.x1 * z.x1 + z.x2 * z.x2)) := by grind
              have h1 := Int.mul_le_mul_of_nonneg_left hnm (by omega : (0 : Int) ≤ 25)
              have h2 := Int.mul_le_mul_of_nonneg_left h12.2 (by omega : (0 : Int) ≤ 400)
              have h3 := Int.mul_le_mul_of_nonneg_left hdsq (by omega : (0 : Int) ≤ 67600)
              have h2025 : 2025 * (dot4 w w * dot4 z z) ≤ 67600 * (dot4 w z * dot4 w z) := by omega
              have hnn_d := sq_nonneg_p (dot4 w z)
              have := nonneg_of_mul_nonneg_pos 2025
                (1331200 * (dot4 w z * dot4 w z) - dot4 w w * dot4 z z) (by omega) (by omega)
              omega
            · have hz1b := and_decide_false hz1
              simp only [hw1b, hz1b, ↓reduceIte, Bool.false_eq_true] at hang_eq; omega
          · have hw1b := and_decide_false hw1
            by_cases hz1 : 3 * z.x1 < 2 * z.x2 ∧ -3 * z.x1 < 2 * z.x2
            · have hz1b : (decide (3 * z.x1 < 2 * z.x2) && decide (-3 * z.x1 < 2 * z.x2)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hz1
              simp only [hw1b, hz1b, ↓reduceIte, Bool.false_eq_true] at hang_eq; omega
            · have hwn := eqAngle3_case2_extract w.x1 w.x2 hw2_ge hw_nz hw0 hw1
              have hzn := eqAngle3_case2_extract z.x1 z.x2 hz2_ge hz_nz hz0 hz1
              let wf : Vec4Z := ⟨w.x0, -w.x1, w.x2, w.x3⟩
              let zf : Vec4Z := ⟨z.x0, -z.x1, z.x2, z.x3⟩
              have h := skew_side_pair_bound p q hq hpq wf zf
                (by dsimp [wf]; grind) (by dsimp [zf]; grind)
                (by dsimp [wf]; unfold dot4 at hw_eqb ⊢; grind)
                (by dsimp [zf]; unfold dot4 at hz_eqb ⊢; grind)
                (by dsimp [wf]; omega) hw2_ge (by dsimp [wf]; omega)
                (by dsimp [zf]; omega) hz2_ge (by dsimp [zf]; omega) h0_nn
              have hnw' : dot4 wf wf = dot4 w w := by dsimp [wf]; unfold dot4; grind
              have hnz' : dot4 zf zf = dot4 z z := by dsimp [zf]; unfold dot4; grind
              have hd' : dot4 wf zf = dot4 w z := by dsimp [wf, zf]; unfold dot4; grind
              rw [hnw', hnz', hd'] at h
              exact h

-- ===========================================================================
-- 5. Complete closure of H_kappa = diag(kappa, 1, -1, -kappa) for all kappa >= 1
-- ===========================================================================

def hKappaSector9 (kappa : Int) (u : Vec4Z) : Nat :=
  if kappa ≤ 1 then cliffordSector9 u else skewGe2Sector8 u

private theorem skew_witnesses_separated :
    skewGe2Sector8 uSkew4 ≠ skewGe2Sector8 vSkew4 ∧
    (∀ m : Int, 1 ≤ m → skewGe2Sector8 (uSkewM m) ≠ skewGe2Sector8 (vSkewM m)) := by
  constructor
  · decide
  · intro m hm heq
    have hu_eq : (m * m + 2) * ((uSkewM m).x0 * (uSkewM m).x0) +
        1 * ((uSkewM m).x1 * (uSkewM m).x1) =
        1 * ((uSkewM m).x2 * (uSkewM m).x2) + (m * m + 2) * ((uSkewM m).x3 * (uSkewM m).x3) := by
      dsimp [uSkewM]; grind
    have hv_eq : (m * m + 2) * ((vSkewM m).x0 * (vSkewM m).x0) +
        1 * ((vSkewM m).x1 * (vSkewM m).x1) =
        1 * ((vSkewM m).x2 * (vSkewM m).x2) + (m * m + 2) * ((vSkewM m).x3 * (vSkewM m).x3) := by
      dsimp [vSkewM]; grind
    have hbd := (skew_h_kappa_ge2_eight_part_universal_barrier (m * m + 2) 1 (uSkewM m) (vSkewM m)).2.2
      ⟨by omega, by have := Int.mul_le_mul hm hm (by omega) (by omega); omega, hu_eq, hv_eq, heq⟩
    have horth : dot4 (uSkewM m) (vSkewM m) = 0 := by unfold dot4 uSkewM vSkewM; grind
    have hnu_pos : 0 < dot4 (uSkewM m) (uSkewM m) := by
      change 0 < 0 * 0 + (m * m + 1) * (m * m + 1) + (-1) * (-1) + m * m
      have := sq_nonneg_p m; have := sq_nonneg_p (m * m + 1); omega
    have hnv_pos : 0 < dot4 (vSkewM m) (vSkewM m) := by
      change 0 < m * m + (-1) * (-1) + (-1) * (-1) + m * m
      have := sq_nonneg_p m; omega
    have hprod := Int.mul_pos hnu_pos hnv_pos
    rw [horth] at hbd; omega

theorem anisotropic_h_kappa_all_integers_nine_part_closure (kappa : Int) (u v : Vec4Z) :
    hKappaSector9 kappa u < 9 ∧
    hKappaSector9 kappa (neg4 u) = hKappaSector9 kappa u ∧
    ((1 ≤ kappa ∧
      kappa * (u.x0 * u.x0) + u.x1 * u.x1 = u.x2 * u.x2 + kappa * (u.x3 * u.x3) ∧
      kappa * (v.x0 * v.x0) + v.x1 * v.x1 = v.x2 * v.x2 + kappa * (v.x3 * v.x3) ∧
      hKappaSector9 kappa u = hKappaSector9 kappa v) →
      dot4 u u * dot4 v v ≤ 1331200 * (dot4 u v * dot4 u v)) ∧
    skewGe2Sector8 uSkew4 ≠ skewGe2Sector8 vSkew4 ∧
    (∀ m : Int, 1 ≤ m → skewGe2Sector8 (uSkewM m) ≠ skewGe2Sector8 (vSkewM m)) := by
  refine ⟨?_, ?_, ?_, skew_witnesses_separated.1, skew_witnesses_separated.2⟩
  · unfold hKappaSector9
    split
    · exact (clifford_pythagorean_nine_sector_universal_barrier u v 0 0).1
    · have := skewGe2Sector8_lt_eight u; omega
  · unfold hKappaSector9
    split
    · exact (clifford_pythagorean_nine_sector_universal_barrier u v 0 0).2.1
    · exact skewGe2Sector8_neg u
  · intro ⟨hk1, hu, hv, hSec⟩
    by_cases hk : kappa ≤ 1
    · have hkeq : kappa = 1 := by omega
      subst hkeq
      have hSec' : cliffordSector9 u = cliffordSector9 v := by
        unfold hKappaSector9 at hSec; simpa using hSec
      have hu1 : u.x0 * u.x0 + u.x1 * u.x1 = u.x2 * u.x2 + u.x3 * u.x3 := by omega
      have hv1 : v.x0 * v.x0 + v.x1 * v.x1 = v.x2 * v.x2 + v.x3 * v.x3 := by omega
      have h25 := ((clifford_pythagorean_nine_sector_universal_barrier u v
        (u.x0 * u.x0 + u.x1 * u.x1) (v.x0 * v.x0 + v.x1 * v.x1)).2.2
        ⟨rfl, hu1.symm, rfl, hv1.symm⟩).2 hSec'
      have hnn := sq_nonneg_p (dot4 u v)
      omega
    · have hSec' : skewGe2Sector8 u = skewGe2Sector8 v := by
        unfold hKappaSector9 at hSec; simpa [hk] using hSec
      exact (skew_h_kappa_ge2_eight_part_universal_barrier kappa 1 u v).2.2
        ⟨by omega, by omega, by grind, by grind, hSec'⟩

#print axioms pfaff_so3_isotropic_isomorphism
#print axioms so3_hyperplane_svd_dictionary
#print axioms rank2_indefinite_1_1_2_eight_part_universal_barrier
#print axioms skew_h_kappa_ge2_eight_part_universal_barrier
#print axioms anisotropic_h_kappa_all_integers_nine_part_closure
