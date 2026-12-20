import BorsukProjectorSeparation

/-
  BorsukDualCapsAndWalshSlice.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with:
    1. veronese_walsh_inner_identity: exact denominator-free polynomial identity
       <w_tilde(n), w_tilde(u)>_G9 = 4*(n.u)^2 - ||n||^2*||u||^2 for all n, u in Z^4.
    2. peres_9d_five_linear_caps_and_dead_zone: bijective linear half-space
       separation of all 24 Peres rays into 5 strict <45-degree caps in (Z^9, G_9),
       plus exact dead-zone witness u_* = (2, 2, -2, -1) -> [22, -74, -55, 66, 9].
    3. peres_8d_all_nine_coordinate_slices_verified: complete classification of all
       9 coordinate hyperplane slices z_k = 0 (3 Walsh slices: V=16, E=56, K4=12,
       stress>=4, chi<=4; 6 off-diagonal slices: V=14, E=39, K4=8, stress>=2,
       alpha=4, chi=4).
    4. walsh_8d_segre_nine_sector_universal_barrier: universal integer proof that
       the Segre parameterization of the continuous central 8D Walsh cone h_1 = 0
       partitions into 3 x 3 = 9 closed sectors with NO orthogonal pairs
       (||u||^2 * ||u'||^2 <= 25 * (u . u')^2, i.e. d_F^2 <= 48/25 < 2).

  Note: BorsukProjectorSeparation.lean remains completely unmodified (frozen).
  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- 1. Unnormalized Veronese-Walsh embedding w_tilde : Z^4 -> Z^9
-- ===========================================================================

def wTilde9 (u : Vec4Z) : Vec9Z :=
  let s0 := u.x0 * u.x0
  let s1 := u.x1 * u.x1
  let s2 := u.x2 * u.x2
  let s3 := u.x3 * u.x3
  { c0 := s0 + s1 - s2 - s3
    c1 := s0 - s1 + s2 - s3
    c2 := s0 - s1 - s2 + s3
    c3 := 2 * u.x0 * u.x1
    c4 := 2 * u.x0 * u.x2
    c5 := 2 * u.x0 * u.x3
    c6 := 2 * u.x1 * u.x2
    c7 := 2 * u.x1 * u.x3
    c8 := 2 * u.x2 * u.x3 }

theorem veronese_walsh_inner_identity (n u : Vec4Z) :
    dotG9 (wTilde9 n) (wTilde9 u) =
      4 * (dot4 n u) * (dot4 n u) - (dot4 n n) * (dot4 u u) := by
  unfold dotG9 wTilde9 dot4
  grind

-- ===========================================================================
-- 2. Five linear half-space caps on Peres-24 and dead-zone ray u_*
-- ===========================================================================

def capAnchors5 : List (Vec4Z × Int) :=
  [ (⟨ 2,  1,  0,  1⟩, 20),  -- C1: ||n||^2 = 6, 45-deg > 12, d_F^2 <= 16/9
    (⟨-1,  2,  0,  1⟩, 20),  -- C2: ||n||^2 = 6, 45-deg > 12, d_F^2 <= 16/9
    (⟨-1,  1,  2, -1⟩, 18),  -- C3: ||n||^2 = 7, 45-deg > 14, d_F^2 <= 96/49
    (⟨-1, -1,  0,  2⟩, 20),  -- C4: ||n||^2 = 6, 45-deg > 12, d_F^2 <= 16/9
    (⟨ 1, -1,  2,  1⟩, 20) ] -- C5: ||n||^2 = 7, 45-deg > 14, d_F^2 <= 187/98

def uDead : Vec4Z := ⟨2, 2, -2, -1⟩

theorem peres_9d_five_linear_caps_and_dead_zone :
    -- Every cap threshold sits strictly inside the <45-degree cone (T_c > 2 * ||n||^2)
    (capAnchors5.all fun nc => nc.2 > 2 * dot4 nc.1 nc.1) &&
    -- Exact bijective linear half-space separation of all 24 Peres rays
    (idx24.all fun i =>
      let hits := (List.range 5).filter fun c =>
        let nc := capAnchors5[c]!
        dotG9 (wTilde9 nc.1) (getPt9 i) >= nc.2
      hits == [getCol i - 1]) &&
    -- Exact dead-zone inner products [22, -74, -55, 66, 9] strictly below [78, 78, 91, 78, 91]
    (capAnchors5.map (fun nc => dotG9 (wTilde9 nc.1) (wTilde9 uDead)) ==
      [22, -74, -55, 66, 9]) &&
    (capAnchors5.all fun nc =>
      dotG9 (wTilde9 nc.1) (wTilde9 uDead) < dot4 nc.1 nc.1 * dot4 uDead uDead) &&
    -- Sharp C5 continuous cap bound 187/98 < 96/49 < 2
    (187 * 49 < 96 * 98) && (96 < 2 * 49) && (16 < 2 * 9) = true := by
  decide

-- ===========================================================================
-- 3. Complete classification of all 9 coordinate slices z_k = 0 into d = 8
-- ===========================================================================

def getCoord9 (k : Nat) (z : Vec9Z) : Int :=
  match k with
  | 0 => z.c0
  | 1 => z.c1
  | 2 => z.c2
  | 3 => z.c3
  | 4 => z.c4
  | 5 => z.c5
  | 6 => z.c6
  | 7 => z.c7
  | _ => z.c8

def sliceByAxis (k : Nat) : List Nat :=
  idx24.filter fun i => getCoord9 k (getPt9 i) == 0

def edgeCountOn (vs : List Nat) : Nat :=
  vs.foldl (fun acc i =>
    acc + (vs.filter fun j => i < j && dot4 (getRay i) (getRay j) == 0).length) 0

def k4CountOn (vs : List Nat) : Nat :=
  let orth (a b : Nat) : Bool := dot4 (getRay a) (getRay b) == 0
  vs.foldl (fun acc a =>
    let bs := vs.filter fun b => a < b && orth a b
    acc + bs.foldl (fun acc2 b =>
      let cs := bs.filter fun c => b < c && orth b c
      acc2 + cs.foldl (fun acc3 c =>
        acc3 + (cs.filter fun d => c < d && orth c d).length) 0) 0) 0

def isIndepSet (s : List Nat) : Bool :=
  s.all fun u => s.all fun v => if u == v then true else dot4 (getRay u) (getRay v) != 0

def isCliqueSet (s : List Nat) : Bool :=
  s.all fun u => s.all fun v => if u == v then true else dot4 (getRay u) (getRay v) == 0

def isExactPartition (vs : List Nat) (parts : List (List Nat)) : Bool :=
  let flat := parts.foldl (fun acc p => acc ++ p) []
  flat.length == vs.length &&
  flat.all (fun x => vs.elem x) &&
  vs.all (fun x => flat.elem x)

def checkWalshSlice (k : Nat) (stressIdxs : List Nat) (cols : List (List Nat)) : Bool :=
  let vs := sliceByAxis k
  vs.length == 16 &&
  edgeCountOn vs == 56 &&
  k4CountOn vs == 12 &&
  (vs.all fun i => (vs.filter fun j => dot4 (getRay i) (getRay j) == 0).length == 7) &&
  stressIdxs.length == 4 &&
  (stressIdxs.all fun si => equilibriumOnSubset vs (stressCycles9[si]!)) &&
  cols.length == 4 &&
  isExactPartition vs cols &&
  (cols.all isIndepSet)

def checkCrossSlice (k : Nat) (stressIdxs : List Nat) (ind4 : List Nat)
    (ccov : List (List Nat)) (cols : List (List Nat)) : Bool :=
  let vs := sliceByAxis k
  vs.length == 14 &&
  edgeCountOn vs == 39 &&
  k4CountOn vs == 8 &&
  stressIdxs.length == 2 &&
  (stressIdxs.all fun si => equilibriumOnSubset vs (stressCycles9[si]!)) &&
  ind4.length == 4 && (ind4.all fun x => vs.elem x) && isIndepSet ind4 &&
  ccov.length == 4 && isExactPartition vs ccov && (ccov.all isCliqueSet) &&
  cols.length == 4 && isExactPartition vs cols && (cols.all isIndepSet)

theorem peres_8d_all_nine_coordinate_slices_verified :
    -- 3 Walsh slices: h_1 = 0, h_2 = 0, h_3 = 0 (V=16, E=56, K4=12, stress>=4, chi<=4)
    checkWalshSlice 0 [4, 5, 7, 8]
      [[4, 8, 16, 22], [5, 9, 17, 23], [6, 11, 18, 21], [7, 10, 19, 20]] &&
    checkWalshSlice 1 [3, 5, 6, 8]
      [[4, 8, 12, 22], [5, 11, 14, 21], [6, 9, 15, 23], [7, 10, 13, 20]] &&
    checkWalshSlice 2 [3, 4, 6, 7]
      [[4, 8, 12, 16], [5, 10, 14, 19], [6, 9, 15, 18], [7, 11, 13, 17]] &&
    -- 6 off-diagonal slices: Q_12..Q_34 = 0 (V=14, E=39, K4=8, stress>=2, alpha=4, chi=4)
    checkCrossSlice 3 [1, 2] [2, 14, 16, 22]
      [[16, 17, 18, 19], [20, 21, 22, 23], [0, 1, 2, 3], [14, 15]]
      [[0, 16, 20], [1, 18, 22], [2, 14, 17, 23], [3, 15, 19, 21]] &&
    checkCrossSlice 4 [0, 2] [1, 12, 18, 22]
      [[12, 13, 14, 15], [20, 21, 22, 23], [0, 1, 2, 3], [18, 19]]
      [[0, 12, 20], [1, 13, 18, 22], [2, 14, 23], [3, 15, 19, 21]] &&
    checkCrossSlice 5 [0, 1] [1, 12, 18, 22]
      [[12, 13, 14, 15], [16, 17, 18, 19], [0, 1, 2, 3], [22, 23]]
      [[0, 12, 16], [1, 13, 18, 22], [2, 14, 17, 23], [3, 15, 19]] &&
    checkCrossSlice 6 [0, 1] [0, 12, 16, 20]
      [[12, 13, 14, 15], [16, 17, 18, 19], [0, 1, 2, 3], [20, 21]]
      [[0, 12, 16, 20], [1, 13, 18], [2, 14, 17], [3, 15, 19, 21]] &&
    checkCrossSlice 7 [0, 2] [0, 12, 16, 20]
      [[12, 13, 14, 15], [20, 21, 22, 23], [0, 1, 2, 3], [16, 17]]
      [[0, 12, 16, 20], [1, 13, 22], [2, 14, 17, 23], [3, 15, 21]] &&
    checkCrossSlice 8 [1, 2] [0, 12, 16, 20]
      [[16, 17, 18, 19], [20, 21, 22, 23], [0, 1, 2, 3], [12, 13]]
      [[0, 12, 16, 20], [1, 13, 18, 22], [2, 17, 23], [3, 19, 21]] = true := by
  decide

-- ===========================================================================
-- 4. Universal continuous 8D Walsh cone (h_1 = 0) 9-sector Segre barrier
-- ===========================================================================

structure Vec2Z where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def dot2 (p q : Vec2Z) : Int := p.x * q.x + p.y * q.y
def norm2 (p : Vec2Z) : Int := p.x * p.x + p.y * p.y

def segre4 (p q : Vec2Z) : Vec4Z :=
  { x0 := p.x * q.x - p.y * q.y
    x1 := p.x * q.y + p.y * q.x
    x2 := p.x * q.x + p.y * q.y
    x3 := p.x * q.y - p.y * q.x }

def sector2 (p : Vec2Z) : Nat :=
  if 4 * (p.y * p.y) ≤ p.x * p.x then 0
  else if 0 ≤ p.x * p.y then 1
  else 2

def sector9 (p q : Vec2Z) : Nat :=
  3 * sector2 p + sector2 q

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem abs_bounds_of_sq_le (a b : Int) (ha : 0 ≤ a) (hsq : b * b ≤ a * a) :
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

private theorem sector2_zero_bound (p q : Vec2Z)
    (hp : 4 * (p.y * p.y) ≤ p.x * p.x) (hq : 4 * (q.y * q.y) ≤ q.x * q.x) :
    norm2 p * norm2 q ≤ 5 * (dot2 p q * dot2 p q) := by
  let x1 : Int := if 0 ≤ p.x then p.x else -p.x
  let y1 : Int := if 0 ≤ p.x then p.y else -p.y
  let x2 : Int := if 0 ≤ q.x then q.x else -q.x
  let y2 : Int := if 0 ≤ q.x then q.y else -q.y
  have hx1 : 0 ≤ x1 := by dsimp [x1]; split <;> omega
  have hx2 : 0 ≤ x2 := by dsimp [x2]; split <;> omega
  have hs1 : (2 * y1) * (2 * y1) ≤ x1 * x1 := by
    dsimp [x1, y1]; split <;> grind
  have hs2 : (2 * y2) * (2 * y2) ≤ x2 * x2 := by
    dsimp [x2, y2]; split <;> grind
  have hb1 := abs_bounds_of_sq_le x1 (2 * y1) hx1 hs1
  have hb2 := abs_bounds_of_sq_le x2 (2 * y2) hx2 hs2
  have ht1 : 0 ≤ (x1 + 2 * y1) * (x2 + 2 * y2) := Int.mul_nonneg hb1.1 hb2.1
  have ht2 : 0 ≤ (x1 - 2 * y1) * (x2 - 2 * y2) := Int.mul_nonneg hb1.2 hb2.2
  have hsum : 0 ≤ x1 * x2 + 4 * y1 * y2 := by
    have : (x1 + 2 * y1) * (x2 + 2 * y2) + (x1 - 2 * y1) * (x2 - 2 * y2) =
        2 * (x1 * x2 + 4 * y1 * y2) := by grind
    omega
  have hx1x2 : 0 ≤ x1 * x2 := Int.mul_nonneg hx1 hx2
  have hdp_lo : 3 * (x1 * x2) ≤ 4 * (x1 * x2 + y1 * y2) := by grind
  have hdp_sq : (3 * (x1 * x2)) * (3 * (x1 * x2)) ≤
      (4 * (x1 * x2 + y1 * y2)) * (4 * (x1 * x2 + y1 * y2)) :=
    Int.mul_le_mul hdp_lo hdp_lo (by omega) (by omega)
  have hdp_sq' : 9 * ((x1 * x2) * (x1 * x2)) ≤ 16 * ((x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2)) := by
    grind
  have hn1 : 4 * (x1 * x1 + y1 * y1) ≤ 5 * (x1 * x1) := by grind
  have hn2 : 4 * (x2 * x2 + y2 * y2) ≤ 5 * (x2 * x2) := by grind
  have hnn : (4 * (x1 * x1 + y1 * y1)) * (4 * (x2 * x2 + y2 * y2)) ≤
      (5 * (x1 * x1)) * (5 * (x2 * x2)) :=
    Int.mul_le_mul hn1 hn2 (by have := sq_nonneg x2; have := sq_nonneg y2; omega)
      (by have := sq_nonneg x1; omega)
  have hnn' : 16 * ((x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2)) ≤
      25 * ((x1 * x2) * (x1 * x2)) := by grind
  have hmain : 9 * ((x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2)) ≤
      25 * ((x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2)) := by omega
  have heq_n : norm2 p * norm2 q = (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
    unfold norm2; dsimp [x1, y1, x2, y2]; split <;> split <;> grind
  have heq_d : dot2 p q * dot2 p q = (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) := by
    unfold dot2; dsimp [x1, y1, x2, y2]; split <;> split <;> grind
  have hnn_nonneg : 0 ≤ (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) :=
    Int.mul_nonneg (by have := sq_nonneg x1; have := sq_nonneg y1; omega)
      (by have := sq_nonneg x2; have := sq_nonneg y2; omega)
  omega

private theorem sector2_one_bound (p q : Vec2Z)
    (hp : p.x * p.x < 4 * (p.y * p.y)) (hpxy : 0 ≤ p.x * p.y)
    (hq : q.x * q.x < 4 * (q.y * q.y)) (hqxy : 0 ≤ q.x * q.y) :
    norm2 p * norm2 q ≤ 5 * (dot2 p q * dot2 p q) := by
  let x1 : Int := if 0 ≤ p.y then p.x else -p.x
  let y1 : Int := if 0 ≤ p.y then p.y else -p.y
  let x2 : Int := if 0 ≤ q.y then q.x else -q.x
  let y2 : Int := if 0 ≤ q.y then q.y else -q.y
  have hy1_pos : 0 < y1 := by
    have hsq : 0 < 4 * (y1 * y1) := by
      have h0 : 0 ≤ p.x * p.x := sq_nonneg p.x
      dsimp [y1]; split <;> grind
    have hy1_ge : 0 ≤ y1 := by dsimp [y1]; split <;> omega
    rcases Int.lt_or_eq_of_le hy1_ge with hpos | heq
    · exact hpos
    · have hz : y1 = 0 := heq.symm
      rw [hz] at hsq; omega
  have hy2_pos : 0 < y2 := by
    have hsq : 0 < 4 * (y2 * y2) := by
      have h0 : 0 ≤ q.x * q.x := sq_nonneg q.x
      dsimp [y2]; split <;> grind
    have hy2_ge : 0 ≤ y2 := by dsimp [y2]; split <;> omega
    rcases Int.lt_or_eq_of_le hy2_ge with hpos | heq
    · exact hpos
    · have hz : y2 = 0 := heq.symm
      rw [hz] at hsq; omega
  have hx1_ge : 0 ≤ x1 := by
    have hxy : 0 ≤ x1 * y1 := by dsimp [x1, y1]; split <;> grind
    rcases Int.le_total 0 x1 with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hmul : x1 * y1 < 0 := Int.mul_neg_of_neg_of_pos hlt hy1_pos
        exact absurd hxy (Int.not_le_of_gt hmul)
      · exact heq.symm ▸ Int.le_refl 0
  have hx2_ge : 0 ≤ x2 := by
    have hxy : 0 ≤ x2 * y2 := by dsimp [x2, y2]; split <;> grind
    rcases Int.le_total 0 x2 with hge | hle
    · exact hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · have hmul : x2 * y2 < 0 := Int.mul_neg_of_neg_of_pos hlt hy2_pos
        exact absurd hxy (Int.not_le_of_gt hmul)
      · exact heq.symm ▸ Int.le_refl 0
  have hd1 : 0 ≤ 4 * (y1 * y1) - x1 * x1 := by dsimp [x1, y1]; split <;> grind
  have hd2 : 0 ≤ 4 * (y2 * y2) - x2 * x2 := by dsimp [x2, y2]; split <;> grind
  have hprod_d : 0 ≤ (4 * (y1 * y1) - x1 * x1) * (4 * (y2 * y2) - x2 * x2) :=
    Int.mul_nonneg hd1 hd2
  have hx1x2 : 0 ≤ x1 * x2 := Int.mul_nonneg hx1_ge hx2_ge
  have hy1y2 : 0 ≤ y1 * y2 := Int.mul_nonneg (by omega) (by omega)
  have hsqx : 0 ≤ (x1 * x2) * (x1 * x2) := sq_nonneg (x1 * x2)
  have hxy_prod : 0 ≤ (x1 * x2) * (y1 * y2) := Int.mul_nonneg hx1x2 hy1y2
  have hident :
      4 * (5 * ((x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2)) -
           (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2)) =
        (4 * (y1 * y1) - x1 * x1) * (4 * (y2 * y2) - x2 * x2) +
        15 * ((x1 * x2) * (x1 * x2)) +
        40 * ((x1 * x2) * (y1 * y2)) := by
    grind
  have heq_n : norm2 p * norm2 q = (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
    unfold norm2; dsimp [x1, y1, x2, y2]; split <;> split <;> grind
  have heq_d : dot2 p q * dot2 p q = (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) := by
    unfold dot2; dsimp [x1, y1, x2, y2]; split <;> split <;> grind
  omega

private theorem sector2_cosine_fifth_bound (p q : Vec2Z) (hSame : sector2 p = sector2 q) :
    norm2 p * norm2 q ≤ 5 * (dot2 p q * dot2 p q) := by
  unfold sector2 at hSame
  split at hSame
  · rename_i hp
    split at hSame
    · rename_i hq; exact sector2_zero_bound p q hp hq
    · split at hSame <;> omega
  · split at hSame
    · rename_i hp hpxy
      split at hSame
      · omega
      · split at hSame
        · rename_i hq hqxy; exact sector2_one_bound p q (by omega) hpxy (by omega) hqxy
        · omega
    · rename_i hp hpxy
      split at hSame
      · omega
      · split at hSame
        · omega
        · rename_i hq hqxy
          have hbound := sector2_one_bound ⟨p.x, -p.y⟩ ⟨q.x, -q.y⟩
            (by dsimp; grind) (by dsimp; grind) (by dsimp; grind) (by dsimp; grind)
          unfold norm2 dot2 at hbound ⊢
          grind

private theorem sector2_lt_three (p : Vec2Z) : sector2 p < 3 := by
  unfold sector2
  split
  · omega
  · split <;> omega

theorem walsh_8d_segre_nine_sector_universal_barrier (p q p' q' : Vec2Z) :
    sector9 p q < 9 ∧
    ((segre4 p q).x0 * (segre4 p q).x0 + (segre4 p q).x1 * (segre4 p q).x1 =
     (segre4 p q).x2 * (segre4 p q).x2 + (segre4 p q).x3 * (segre4 p q).x3) ∧
    (sector9 p q = sector9 p' q' →
      dot4 (segre4 p q) (segre4 p q) * dot4 (segre4 p' q') (segre4 p' q') ≤
        25 * (dot4 (segre4 p q) (segre4 p' q') * dot4 (segre4 p q) (segre4 p' q'))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sector9
    have hp_lt := sector2_lt_three p
    have hq_lt := sector2_lt_three q
    omega
  · unfold segre4
    grind
  · intro hSec
    have hPair : sector2 p = sector2 p' ∧ sector2 q = sector2 q' := by
      unfold sector9 at hSec
      have hp_lt := sector2_lt_three p
      have hq_lt := sector2_lt_three q
      have hp'_lt := sector2_lt_three p'
      have hq'_lt := sector2_lt_three q'
      omega
    have h1 := sector2_cosine_fifth_bound p p' hPair.1
    have h2 := sector2_cosine_fifth_bound q q' hPair.2
    have hnp_nonneg : 0 ≤ norm2 p * norm2 p' :=
      Int.mul_nonneg (by unfold norm2; have := sq_nonneg p.x; have := sq_nonneg p.y; omega)
        (by unfold norm2; have := sq_nonneg p'.x; have := sq_nonneg p'.y; omega)
    have hnq_nonneg : 0 ≤ norm2 q * norm2 q' :=
      Int.mul_nonneg (by unfold norm2; have := sq_nonneg q.x; have := sq_nonneg q.y; omega)
        (by unfold norm2; have := sq_nonneg q'.x; have := sq_nonneg q'.y; omega)
    have hmul : (norm2 p * norm2 p') * (norm2 q * norm2 q') ≤
        (5 * (dot2 p p' * dot2 p p')) * (5 * (dot2 q q' * dot2 q q')) :=
      Int.mul_le_mul h1 h2 hnq_nonneg (by have := sq_nonneg (dot2 p p'); omega)
    have hNorm : dot4 (segre4 p q) (segre4 p q) = 2 * norm2 p * norm2 q := by
      unfold dot4 segre4 norm2; grind
    have hNorm' : dot4 (segre4 p' q') (segre4 p' q') = 2 * norm2 p' * norm2 q' := by
      unfold dot4 segre4 norm2; grind
    have hDot : dot4 (segre4 p q) (segre4 p' q') = 2 * dot2 p p' * dot2 q q' := by
      unfold dot4 segre4 dot2; grind
    rw [hNorm, hNorm', hDot]
    grind

#print axioms veronese_walsh_inner_identity
#print axioms peres_9d_five_linear_caps_and_dead_zone
#print axioms peres_8d_all_nine_coordinate_slices_verified
#print axioms walsh_8d_segre_nine_sector_universal_barrier
