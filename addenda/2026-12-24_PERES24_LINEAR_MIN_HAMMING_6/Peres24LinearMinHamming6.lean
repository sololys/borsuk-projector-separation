/-
  Peres24LinearMinHamming6.lean
  Standalone zero-Mathlib Lean 4.37.1 kernel proof (0 sorry, 0 native_decide).
  Formalizes for the 24 Peres rays in (Z^9, G_9) under the ROX-90 tetrad order
  (A, Be, Bo, C2, C1, C3) and linear rule a = (2, 1, 0, 1, 2, -2, -1, 2, -1) mod 5:
    1. Exact G_9 norm = 12 and 108 diameter edges (dist^2_{G_9} = 32 <-> u . v = 0).
    2. Exact clique partition into six disjoint K_4 tetrads and 64-triple F_4
       obstruction proving universally alpha(Peres-24) <= 5 for EVERY independent set.
    3. Exact characterization of cLin: track 0 (5) is empty, and all 4 conflict pairs
       lie on a vertex-disjoint matching between adjacent tetrads Bo and C2 at d^2 = 32.
    4. Universal lower bound: for EVERY proper 5-coloring c : Fin 24 -> Fin 5,
       6 <= hammingDist cLin c (by pigeonhole |c^{-1}(0)| >= 4, clique cap <= 2 on
       Bo u C2 forcing >= 2 changes outside, plus >= 4 changes on the 4 conflict pairs).
    5. Exact attainment: explicit proper 5-coloring cValid with hammingDist cLin cValid = 6.
    6. Exact 60-grid ROX-90 unimodular torus bijection (x = (2u - r) mod 60,
       r = (2u - x) mod 60) with 24/24 distinct torus points for both cLin and cValid.
-/

namespace Peres24MinHamming

abbrev V4 := Int × Int × Int × Int
abbrev V9 := Int × Int × Int × Int × Int × Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def ray4 (i : Fin 24) : V4 :=
  match i.val with
  -- Block 0: A
  | 0  => (1, 0, 0, 0)
  | 1  => (0, 1, 0, 0)
  | 2  => (0, 0, 1, 0)
  | 3  => (0, 0, 0, 1)
  -- Block 1: Be
  | 4  => (1, 1, 1, 1)
  | 5  => (1, 1, -1, -1)
  | 6  => (1, -1, 1, -1)
  | 7  => (1, -1, -1, 1)
  -- Block 2: Bo
  | 8  => (1, 1, 1, -1)
  | 9  => (1, 1, -1, 1)
  | 10 => (1, -1, 1, 1)
  | 11 => (-1, 1, 1, 1)
  -- Block 3: C2
  | 12 => (1, 0, 1, 0)
  | 13 => (1, 0, -1, 0)
  | 14 => (0, 1, 0, 1)
  | 15 => (0, 1, 0, -1)
  -- Block 4: C1
  | 16 => (1, 1, 0, 0)
  | 17 => (1, -1, 0, 0)
  | 18 => (0, 0, 1, 1)
  | 19 => (0, 0, 1, -1)
  -- Block 5: C3
  | 20 => (1, 0, 0, 1)
  | 21 => (1, 0, 0, -1)
  | 22 => (0, 1, 1, 0)
  | _  => (0, 1, -1, 0)

def scaleOf (v : V4) : Int :=
  match dot4 v v with
  | 1 => 4
  | 2 => 2
  | _ => 1

def z9Of (v : V4) : V9 :=
  let s := scaleOf v
  let q00 := s * v.1 * v.1 - 1
  let q11 := s * v.2.1 * v.2.1 - 1
  let q22 := s * v.2.2.1 * v.2.2.1 - 1
  let q33 := s * v.2.2.2 * v.2.2.2 - 1
  let h1 := q00 + q11
  let h2 := q00 + q22
  let h3 := q00 + q33
  let q01 := s * v.1 * v.2.1
  let q02 := s * v.1 * v.2.2.1
  let q03 := s * v.1 * v.2.2.2
  let q12 := s * v.2.1 * v.2.2.1
  let q13 := s * v.2.1 * v.2.2.2
  let q23 := s * v.2.2.1 * v.2.2.2
  (h1, h2, h3, q01, q02, q03, q12, q13, q23)

def z9 (i : Fin 24) : V9 := z9Of (ray4 i)

def dotG9 (a b : V9) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 +
  2 * (a.2.2.2.1 * b.2.2.2.1 + a.2.2.2.2.1 * b.2.2.2.2.1 +
       a.2.2.2.2.2.1 * b.2.2.2.2.2.1 + a.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.1 +
       a.2.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.2.1 + a.2.2.2.2.2.2.2.2 * b.2.2.2.2.2.2.2.2)

def subV9 (a b : V9) : V9 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1,
   a.2.2.2.1 - b.2.2.2.1, a.2.2.2.2.1 - b.2.2.2.2.1,
   a.2.2.2.2.2.1 - b.2.2.2.2.2.1, a.2.2.2.2.2.2.1 - b.2.2.2.2.2.2.1,
   a.2.2.2.2.2.2.2.1 - b.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2 - b.2.2.2.2.2.2.2.2)

def dist2G9 (a b : V9) : Int :=
  let d := subV9 a b
  dotG9 d d

def adj (i j : Fin 24) : Bool :=
  decide (dot4 (ray4 i) (ray4 j) = 0)

def allFin24 : List (Fin 24) :=
  List.finRange 24

def blockIdx (b : Fin 6) (k : Fin 4) : Fin 24 :=
  ⟨4 * b.val + k.val, by omega⟩

-- Linear rule a = (2, 1, 0, 1, 2, -2, -1, 2, -1) mod 5 (track 0 = unused fifth color)
def aDotZ (z : V9) : Int :=
  2 * z.1 + z.2.1 + 0 * z.2.2.1 + z.2.2.2.1 + 2 * z.2.2.2.2.1 -
  2 * z.2.2.2.2.2.1 - z.2.2.2.2.2.2.1 + 2 * z.2.2.2.2.2.2.2.1 - z.2.2.2.2.2.2.2.2

def mod5Fin (x : Int) : Fin 5 :=
  let m := x.emod 5
  have h0 : 0 ≤ m := Int.emod_nonneg x (by decide)
  have h5 : m < 5 := Int.emod_lt_of_pos x (by decide)
  ⟨m.toNat, by omega⟩

def cLin (i : Fin 24) : Fin 5 :=
  mod5Fin (aDotZ (z9 i))

-- Valid 5-coloring attaining exact Hamming distance 6 from cLin
def cValid (i : Fin 24) : Fin 5 :=
  match i.val with
  | 1  => 0
  | 4  => 0
  | 11 => 0
  | 12 => 2
  | 13 => 1
  | 14 => 0
  | _  => cLin i

def ProperColoring (c : Fin 24 → Fin 5) : Prop :=
  ∀ i j : Fin 24, adj i j = true → c i ≠ c j

def IsIndep (P : Fin 24 → Bool) : Prop :=
  ∀ i j : Fin 24, P i = true → P j = true → adj i j = false

def b2n (b : Bool) : Nat := if b then 1 else 0

def blockCount (P : Fin 24 → Bool) (b : Fin 6) : Nat :=
  b2n (P (blockIdx b 0)) +
  b2n (P (blockIdx b 1)) +
  b2n (P (blockIdx b 2)) +
  b2n (P (blockIdx b 3))

def countTrue (P : Fin 24 → Bool) : Nat :=
  blockCount P 0 + blockCount P 1 +
  blockCount P 2 + blockCount P 3 +
  blockCount P 4 + blockCount P 5

def hammingDist (f g : Fin 24 → Fin 5) : Nat :=
  countTrue (fun i => decide (f i ≠ g i))

-- ============================================================================
-- Theorem 1: Exact Peres-24 geometry in (Z^9, G_9)
-- ============================================================================

theorem peres24_norm_and_diam_edges :
    (∀ i : Fin 24, dotG9 (z9 i) (z9 i) = 12) ∧
    (∀ i j : Fin 24, dist2G9 (z9 i) (z9 j) = 32 ↔ adj i j = true) ∧
    ((allFin24.foldl (fun acc i =>
        acc + (allFin24.filter (fun j => i.val < j.val && adj i j)).length) 0) = 108) := by
  decide

-- ============================================================================
-- Theorem 2: Six disjoint K_4 tetrads and 64-triple obstruction (alpha <= 5)
-- ============================================================================

theorem six_tetrads_are_cliques :
    ∀ b : Fin 6, ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      adj (blockIdx b k1) (blockIdx b k2) = true := by
  decide

theorem triple_wipes_one_C_tetrad :
    ∀ i0 i1 i2 : Fin 4,
      (∀ k : Fin 4,
        adj (blockIdx 0 i0) (blockIdx 3 k) = true ∨
        adj (blockIdx 1 i1) (blockIdx 3 k) = true ∨
        adj (blockIdx 2 i2) (blockIdx 3 k) = true) ∨
      (∀ k : Fin 4,
        adj (blockIdx 0 i0) (blockIdx 4 k) = true ∨
        adj (blockIdx 1 i1) (blockIdx 4 k) = true ∨
        adj (blockIdx 2 i2) (blockIdx 4 k) = true) ∨
      (∀ k : Fin 4,
        adj (blockIdx 0 i0) (blockIdx 5 k) = true ∨
        adj (blockIdx 1 i1) (blockIdx 5 k) = true ∨
        adj (blockIdx 2 i2) (blockIdx 5 k) = true) := by
  decide

private theorem blockCount_le_one_of_indep (P : Fin 24 → Bool) (hI : IsIndep P) (b : Fin 6) :
    blockCount P b ≤ 1 := by
  unfold blockCount b2n
  have h01 : ¬(P (blockIdx b 0) = true ∧ P (blockIdx b 1) = true) := by
    intro ⟨h0, h1⟩
    have ha := six_tetrads_are_cliques b 0 1 (by decide)
    have hf := hI _ _ h0 h1
    rw [ha] at hf; cases hf
  have h02 : ¬(P (blockIdx b 0) = true ∧ P (blockIdx b 2) = true) := by
    intro ⟨h0, h2⟩
    have ha := six_tetrads_are_cliques b 0 2 (by decide)
    have hf := hI _ _ h0 h2
    rw [ha] at hf; cases hf
  have h03 : ¬(P (blockIdx b 0) = true ∧ P (blockIdx b 3) = true) := by
    intro ⟨h0, h3⟩
    have ha := six_tetrads_are_cliques b 0 3 (by decide)
    have hf := hI _ _ h0 h3
    rw [ha] at hf; cases hf
  have h12 : ¬(P (blockIdx b 1) = true ∧ P (blockIdx b 2) = true) := by
    intro ⟨h1, h2⟩
    have ha := six_tetrads_are_cliques b 1 2 (by decide)
    have hf := hI _ _ h1 h2
    rw [ha] at hf; cases hf
  have h13 : ¬(P (blockIdx b 1) = true ∧ P (blockIdx b 3) = true) := by
    intro ⟨h1, h3⟩
    have ha := six_tetrads_are_cliques b 1 3 (by decide)
    have hf := hI _ _ h1 h3
    rw [ha] at hf; cases hf
  have h23 : ¬(P (blockIdx b 2) = true ∧ P (blockIdx b 3) = true) := by
    intro ⟨h2, h3⟩
    have ha := six_tetrads_are_cliques b 2 3 (by decide)
    have hf := hI _ _ h2 h3
    rw [ha] at hf; cases hf
  cases hp0 : P (blockIdx b 0) <;>
  cases hp1 : P (blockIdx b 1) <;>
  cases hp2 : P (blockIdx b 2) <;>
  cases hp3 : P (blockIdx b 3) <;>
  simp_all

private theorem exists_in_block_of_ge_one (P : Fin 24 → Bool) (b : Fin 6)
    (h : 1 ≤ blockCount P b) : ∃ k : Fin 4, P (blockIdx b k) = true := by
  unfold blockCount b2n at h
  cases hp0 : P (blockIdx b 0)
  · cases hp1 : P (blockIdx b 1)
    · cases hp2 : P (blockIdx b 2)
      · cases hp3 : P (blockIdx b 3)
        · rw [hp0, hp1, hp2, hp3] at h; simp at h
        · exact ⟨3, hp3⟩
      · exact ⟨2, hp2⟩
    · exact ⟨1, hp1⟩
  · exact ⟨0, hp0⟩

theorem peres24_alpha_le_5 (P : Fin 24 → Bool) (hI : IsIndep P) :
    countTrue P ≤ 5 := by
  have h0 := blockCount_le_one_of_indep P hI 0
  have h1 := blockCount_le_one_of_indep P hI 1
  have h2 := blockCount_le_one_of_indep P hI 2
  have h3 := blockCount_le_one_of_indep P hI 3
  have h4 := blockCount_le_one_of_indep P hI 4
  have h5 := blockCount_le_one_of_indep P hI 5
  unfold countTrue
  by_cases hsix :
      blockCount P 0 + blockCount P 1 + blockCount P 2 +
      blockCount P 3 + blockCount P 4 + blockCount P 5 ≤ 5
  · exact hsix
  · exfalso
    have g0 : 1 ≤ blockCount P 0 := by omega
    have g1 : 1 ≤ blockCount P 1 := by omega
    have g2 : 1 ≤ blockCount P 2 := by omega
    have g3 : 1 ≤ blockCount P 3 := by omega
    have g4 : 1 ≤ blockCount P 4 := by omega
    have g5 : 1 ≤ blockCount P 5 := by omega
    rcases exists_in_block_of_ge_one P 0 g0 with ⟨i0, hi0⟩
    rcases exists_in_block_of_ge_one P 1 g1 with ⟨i1, hi1⟩
    rcases exists_in_block_of_ge_one P 2 g2 with ⟨i2, hi2⟩
    rcases exists_in_block_of_ge_one P 3 g3 with ⟨i3, hi3⟩
    rcases exists_in_block_of_ge_one P 4 g4 with ⟨i4, hi4⟩
    rcases exists_in_block_of_ge_one P 5 g5 with ⟨i5, hi5⟩
    rcases triple_wipes_one_C_tetrad i0 i1 i2 with w3 | w4 | w5
    · rcases w3 i3 with ha | ha | ha
      · have hf := hI _ _ hi0 hi3; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi1 hi3; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi2 hi3; rw [ha] at hf; cases hf
    · rcases w4 i4 with ha | ha | ha
      · have hf := hI _ _ hi0 hi4; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi1 hi4; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi2 hi4; rw [ha] at hf; cases hf
    · rcases w5 i5 with ha | ha | ha
      · have hf := hI _ _ hi0 hi5; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi1 hi5; rw [ha] at hf; cases hf
      · have hf := hI _ _ hi2 hi5; rw [ha] at hf; cases hf

-- ============================================================================
-- Theorem 3: Exact structure of cLin (empty track 0 + 4 adjacent Bo-C2 conflicts)
-- ============================================================================

theorem cLin_structure :
    (∀ i : Fin 24, cLin i ≠ 0) ∧
    (adj 8 13 = true ∧ cLin 8 = cLin 13) ∧
    (adj 9 12 = true ∧ cLin 9 = cLin 12) ∧
    (adj 10 14 = true ∧ cLin 10 = cLin 14) ∧
    (adj 11 15 = true ∧ cLin 11 = cLin 15) ∧
    ((allFin24.foldl (fun acc i =>
        acc + (allFin24.filter (fun j => i.val < j.val && adj i j && decide (cLin i = cLin j))).length) 0) = 4) := by
  decide

-- ============================================================================
-- Theorem 4: Universal lower bound min d_H(cLin, c) >= 6 over ALL 5-colorings
-- ============================================================================

private theorem b2n_color_partition (x : Fin 5) :
    b2n (decide (x = 0)) + b2n (decide (x = 1)) +
    b2n (decide (x = 2)) + b2n (decide (x = 3)) +
    b2n (decide (x = 4)) = 1 := by
  have hall : ∀ y : Fin 5,
      b2n (decide (y = 0)) + b2n (decide (y = 1)) +
      b2n (decide (y = 2)) + b2n (decide (y = 3)) +
      b2n (decide (y = 4)) = 1 := by decide
  exact hall x

private theorem block_color_partition (c : Fin 24 → Fin 5) (b : Fin 6) :
    blockCount (fun i => decide (c i = 0)) b +
    blockCount (fun i => decide (c i = 1)) b +
    blockCount (fun i => decide (c i = 2)) b +
    blockCount (fun i => decide (c i = 3)) b +
    blockCount (fun i => decide (c i = 4)) b = 4 := by
  unfold blockCount
  dsimp only
  have p0 := b2n_color_partition (c (blockIdx b 0))
  have p1 := b2n_color_partition (c (blockIdx b 1))
  have p2 := b2n_color_partition (c (blockIdx b 2))
  have p3 := b2n_color_partition (c (blockIdx b 3))
  omega

private theorem count_color_partition (c : Fin 24 → Fin 5) :
    countTrue (fun i => decide (c i = 0)) +
    countTrue (fun i => decide (c i = 1)) +
    countTrue (fun i => decide (c i = 2)) +
    countTrue (fun i => decide (c i = 3)) +
    countTrue (fun i => decide (c i = 4)) = 24 := by
  unfold countTrue
  have s0 := block_color_partition c 0
  have s1 := block_color_partition c 1
  have s2 := block_color_partition c 2
  have s3 := block_color_partition c 3
  have s4 := block_color_partition c 4
  have s5 := block_color_partition c 5
  omega

private theorem color_class_is_indep (c : Fin 24 → Fin 5) (hprop : ProperColoring c) (k : Fin 5) :
    IsIndep (fun i => decide (c i = k)) := by
  intro i j hi hj
  have hci : c i = k := of_decide_eq_true hi
  have hcj : c j = k := of_decide_eq_true hj
  cases ha : adj i j
  · rfl
  · exfalso
    have hne := hprop i j ha
    exact hne (hci.trans hcj.symm)

private theorem b2n_mono {p q : Bool} (h : p = true → q = true) : b2n p ≤ b2n q := by
  cases p
  · simp [b2n]
  · have hq := h rfl; simp [b2n, hq]

private theorem blockCount_zero_le_diff (c : Fin 24 → Fin 5) (b : Fin 6) :
    blockCount (fun i => decide (c i = 0)) b ≤
    blockCount (fun i => decide (cLin i ≠ c i)) b := by
  unfold blockCount
  dsimp only
  have hstep : ∀ i : Fin 24,
      b2n (decide (c i = 0)) ≤ b2n (decide (cLin i ≠ c i)) := by
    intro i
    apply b2n_mono
    intro h0
    have hci : c i = 0 := of_decide_eq_true h0
    have hne : cLin i ≠ c i := by rw [hci]; exact cLin_structure.1 i
    exact decide_eq_true hne
  have m0 := hstep (blockIdx b 0)
  have m1 := hstep (blockIdx b 1)
  have m2 := hstep (blockIdx b 2)
  have m3 := hstep (blockIdx b 3)
  omega

private theorem conflict_pair_forces_change (c : Fin 24 → Fin 5) (hprop : ProperColoring c)
    (u v : Fin 24) (ha : adj u v = true) (hlin : cLin u = cLin v) :
    1 ≤ b2n (decide (cLin u ≠ c u)) + b2n (decide (cLin v ≠ c v)) := by
  have hne : c u ≠ c v := hprop u v ha
  by_cases hu : cLin u = c u
  · have hv : cLin v ≠ c v := by intro heq; exact hne (hu.symm.trans (hlin.trans heq))
    have hd : decide (cLin v ≠ c v) = true := decide_eq_true hv
    simp [b2n, hd]
  · have hd : decide (cLin u ≠ c u) = true := decide_eq_true hu
    simp [b2n, hd]

theorem peres24_linear_min_hamming_ge_6 (c : Fin 24 → Fin 5) (hprop : ProperColoring c) :
    6 ≤ hammingDist cLin c := by
  have hI0 := color_class_is_indep c hprop 0
  have hsz1 := peres24_alpha_le_5 _ (color_class_is_indep c hprop 1)
  have hsz2 := peres24_alpha_le_5 _ (color_class_is_indep c hprop 2)
  have hsz3 := peres24_alpha_le_5 _ (color_class_is_indep c hprop 3)
  have hsz4 := peres24_alpha_le_5 _ (color_class_is_indep c hprop 4)
  have hpart := count_color_partition c
  have hsz0 : 4 ≤ countTrue (fun i => decide (c i = 0)) := by omega
  have hb2 := blockCount_le_one_of_indep _ hI0 2
  have hb3 := blockCount_le_one_of_indep _ hI0 3
  have hd0 := blockCount_zero_le_diff c 0
  have hd1 := blockCount_zero_le_diff c 1
  have hd4 := blockCount_zero_le_diff c 4
  have hd5 := blockCount_zero_le_diff c 5
  have hc1 := conflict_pair_forces_change c hprop 8 13
                cLin_structure.2.1.1 cLin_structure.2.1.2
  have hc2 := conflict_pair_forces_change c hprop 9 12
                cLin_structure.2.2.1.1 cLin_structure.2.2.1.2
  have hc3 := conflict_pair_forces_change c hprop 10 14
                cLin_structure.2.2.2.1.1 cLin_structure.2.2.2.1.2
  have hc4 := conflict_pair_forces_change c hprop 11 15
                cLin_structure.2.2.2.2.1.1 cLin_structure.2.2.2.2.1.2
  have e8  : blockIdx 2 0 = 8  := rfl
  have e9  : blockIdx 2 1 = 9  := rfl
  have e10 : blockIdx 2 2 = 10 := rfl
  have e11 : blockIdx 2 3 = 11 := rfl
  have e12 : blockIdx 3 0 = 12 := rfl
  have e13 : blockIdx 3 1 = 13 := rfl
  have e14 : blockIdx 3 2 = 14 := rfl
  have e15 : blockIdx 3 3 = 15 := rfl
  have hinside :
      4 ≤ blockCount (fun i => decide (cLin i ≠ c i)) 2 +
          blockCount (fun i => decide (cLin i ≠ c i)) 3 := by
    unfold blockCount
    dsimp only
    rw [e8, e9, e10, e11, e12, e13, e14, e15]
    omega
  unfold hammingDist countTrue at *
  omega

-- ============================================================================
-- Theorem 5: Attainment (proper 5-coloring at exact Hamming distance 6)
-- ============================================================================

theorem peres24_linear_min_hamming_attained :
    ProperColoring cValid ∧ hammingDist cLin cValid = 6 := by
  constructor
  · unfold ProperColoring
    decide
  · decide

-- ============================================================================
-- Theorem 6: Exact 60-grid ROX-90 torus bijection (XOR == 0) on cLin and cValid
-- ============================================================================

def track1to5 (k : Fin 5) : Nat :=
  if k.val = 0 then 5 else k.val

def roxCoord (i : Fin 24) (col : Fin 24 → Fin 5) : Nat × Nat :=
  let j := i.val / 4 + 1
  let k := track1to5 (col i)
  let u := 5 * (2 * j - 1)
  let r := 6 * (2 * k - 1)
  let x := (2 * u + 60 - r) % 60
  (x, u)

def roxInverseR (xu : Nat × Nat) : Nat :=
  (2 * xu.2 + 60 - xu.1) % 60

theorem rox90_torus_bijection_both_maps :
    (∀ i : Fin 24, roxInverseR (roxCoord i cLin) = 6 * (2 * track1to5 (cLin i) - 1)) ∧
    (∀ i : Fin 24, roxInverseR (roxCoord i cValid) = 6 * (2 * track1to5 (cValid i) - 1)) ∧
    (∀ i j : Fin 24, i ≠ j → roxCoord i cLin ≠ roxCoord j cLin) ∧
    (∀ i j : Fin 24, i ≠ j → roxCoord i cValid ≠ roxCoord j cValid) := by
  decide

#print axioms peres24_norm_and_diam_edges
#print axioms six_tetrads_are_cliques
#print axioms triple_wipes_one_C_tetrad
#print axioms peres24_alpha_le_5
#print axioms cLin_structure
#print axioms peres24_linear_min_hamming_ge_6
#print axioms peres24_linear_min_hamming_attained
#print axioms rox90_torus_bijection_both_maps

end Peres24MinHamming
