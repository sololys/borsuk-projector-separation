/-
  Peres24F4EdgeSplit.lean
  Standalone zero-Mathlib Lean 4.37.1 kernel proof (0 sorry, 0 native_decide).
  Formalizes the exact decomposition of the 108 orthogonal diameter edges of
  Peres-24 across the two dual 24-cells of the F_4 root system:
    - S_long  = A u Be u Bo  (12 rays, 24 long F_4 roots of norm^2 = 4)
    - S_short = C1 u C2 u C3 (12 rays, 24 short F_4 roots of norm^2 = 2)

  Exact bench correction against naive 36 + 36 + 36 = 108 conjecture:
    - Within S_long  : 18 orthogonal edges (exact 3 x K_4, 0 edges between A, Be, Bo)
    - Within S_short : 18 orthogonal edges (exact 3 x K_4, 0 edges between C1, C2, C3)
    - Crossing       : 72 orthogonal edges (6-regular bipartite graph on 12 + 12 rays,
                       2 orthogonal neighbors in every opposite tetrad)
    - Total          : 18 + 18 + 72 = 108 (two-thirds cross between the dual 24-cells).
-/

namespace Peres24F4EdgeSplit

abbrev V4 := Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- The 12 rays of the primary 24-cell (A u Be u Bo), scaled to norm^2 = 4. -/
def rayLong (i : Fin 12) : V4 :=
  match i.val with
  -- Tetrad 0: A (4-cross-polytope)
  | 0  => (2, 0, 0, 0)
  | 1  => (0, 2, 0, 0)
  | 2  => (0, 0, 2, 0)
  | 3  => (0, 0, 0, 2)
  -- Tetrad 1: Be (even-minus 4-cube)
  | 4  => (1, 1, 1, 1)
  | 5  => (1, 1, -1, -1)
  | 6  => (1, -1, 1, -1)
  | 7  => (1, -1, -1, 1)
  -- Tetrad 2: Bo (odd-minus 4-cube)
  | 8  => (1, 1, 1, -1)
  | 9  => (1, 1, -1, 1)
  | 10 => (1, -1, 1, 1)
  | _  => (-1, 1, 1, 1)

/-- The 12 rays of the dual 24-cell (C1 u C2 u C3 = D_4), norm^2 = 2. -/
def rayShort (i : Fin 12) : V4 :=
  match i.val with
  -- Tetrad 0: C1
  | 0  => (1, 1, 0, 0)
  | 1  => (1, -1, 0, 0)
  | 2  => (0, 0, 1, 1)
  | 3  => (0, 0, 1, -1)
  -- Tetrad 1: C2
  | 4  => (1, 0, 1, 0)
  | 5  => (1, 0, -1, 0)
  | 6  => (0, 1, 0, 1)
  | 7  => (0, 1, 0, -1)
  -- Tetrad 2: C3
  | 8  => (1, 0, 0, 1)
  | 9  => (1, 0, 0, -1)
  | 10 => (0, 1, 1, 0)
  | _  => (0, 1, -1, 0)

def rayAll (i : Fin 24) : V4 :=
  if h : i.val < 12 then
    rayLong ⟨i.val, h⟩
  else
    rayShort ⟨i.val - 12, by omega⟩

def orth (u v : V4) : Bool :=
  decide (dot4 u v = 0)

def fin12 : List (Fin 12) := List.finRange 12
def fin24 : List (Fin 24) := List.finRange 24

def edgesLong : Nat :=
  fin12.foldl (fun acc i =>
    acc + (fin12.filter (fun j => i.val < j.val && orth (rayLong i) (rayLong j))).length) 0

def edgesShort : Nat :=
  fin12.foldl (fun acc i =>
    acc + (fin12.filter (fun j => i.val < j.val && orth (rayShort i) (rayShort j))).length) 0

def edgesCross : Nat :=
  fin12.foldl (fun acc i =>
    acc + (fin12.filter (fun j => orth (rayLong i) (rayShort j))).length) 0

def edgesTotal : Nat :=
  fin24.foldl (fun acc i =>
    acc + (fin24.filter (fun j => i.val < j.val && orth (rayAll i) (rayAll j))).length) 0

-- ============================================================================
-- Theorem 1: Exact F_4 root norms and 24 distinct non-collinear Peres rays
-- ============================================================================

theorem peres24_f4_norms_and_distinct_rays :
    (∀ i : Fin 12, dot4 (rayLong i) (rayLong i) = 4) ∧
    (∀ i : Fin 12, dot4 (rayShort i) (rayShort i) = 2) ∧
    (∀ i j : Fin 24, i ≠ j →
      dot4 (rayAll i) (rayAll j) * dot4 (rayAll i) (rayAll j) <
      dot4 (rayAll i) (rayAll i) * dot4 (rayAll j) (rayAll j)) := by
  decide

-- ============================================================================
-- Theorem 2: Exact edge split 18 + 18 + 72 = 108 (refuting 36 + 36 + 36)
-- ============================================================================

theorem peres24_f4_edge_split_18_18_72 :
    edgesLong = 18 ∧
    edgesShort = 18 ∧
    edgesCross = 72 ∧
    edgesTotal = 108 ∧
    edgesLong + edgesShort + edgesCross = edgesTotal ∧
    edgesLong ≠ 36 ∧ edgesShort ≠ 36 ∧ edgesCross ≠ 36 := by
  decide

-- ============================================================================
-- Theorem 3: Both internal 12-ray subgraphs are exact 3 x K_4 (zero inter-tetrad edges)
-- ============================================================================

theorem internal_subgraphs_are_exact_three_K4 :
    (∀ i j : Fin 12, orth (rayLong i) (rayLong j) = true ↔
      (i.val / 4 = j.val / 4 ∧ i ≠ j)) ∧
    (∀ i j : Fin 12, orth (rayShort i) (rayShort j) = true ↔
      (i.val / 4 = j.val / 4 ∧ i ≠ j)) := by
  decide

-- ============================================================================
-- Theorem 4: Crossing subgraph is 6-regular bipartite (2 neighbors in every opposite tetrad)
-- ============================================================================

theorem crossing_subgraph_is_6_regular_bipartite :
    (∀ i : Fin 12,
      (fin12.filter (fun j => orth (rayLong i) (rayShort j))).length = 6 ∧
      (∀ t : Fin 3,
        (fin12.filter (fun j => j.val / 4 == t.val && orth (rayLong i) (rayShort j))).length = 2)) ∧
    (∀ j : Fin 12,
      (fin12.filter (fun i => orth (rayLong i) (rayShort j))).length = 6 ∧
      (∀ t : Fin 3,
        (fin12.filter (fun i => i.val / 4 == t.val && orth (rayLong i) (rayShort j))).length = 2)) := by
  decide

-- ============================================================================
-- Theorem 5: Full 24-vertex angle spectrum of both 24-cells (1 + 1 + 8 + 8 + 6 = 24)
-- ============================================================================

def negV4 (v : V4) : V4 := (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

def vertsLong : List V4 :=
  fin12.map rayLong ++ fin12.map (fun i => negV4 (rayLong i))

def vertsShort : List V4 :=
  fin12.map rayShort ++ fin12.map (fun i => negV4 (rayShort i))

def countDot (vs : List V4) (u : V4) (t : Int) : Nat :=
  (vs.filter (fun v => dot4 u v == t)).length

theorem f4_24cell_angle_spectrum_long_short :
    vertsLong.length = 24 ∧
    vertsShort.length = 24 ∧
    vertsLong.all (fun u =>
      countDot vertsLong u 4 == 1 &&
      countDot vertsLong u (-4) == 1 &&
      countDot vertsLong u 2 == 8 &&
      countDot vertsLong u (-2) == 8 &&
      countDot vertsLong u 0 == 6) = true ∧
    vertsShort.all (fun u =>
      countDot vertsShort u 2 == 1 &&
      countDot vertsShort u (-2) == 1 &&
      countDot vertsShort u 1 == 8 &&
      countDot vertsShort u (-1) == 8 &&
      countDot vertsShort u 0 == 6) = true := by
  decide

#print axioms peres24_f4_norms_and_distinct_rays
#print axioms peres24_f4_edge_split_18_18_72
#print axioms internal_subgraphs_are_exact_three_K4
#print axioms crossing_subgraph_is_6_regular_bipartite
#print axioms f4_24cell_angle_spectrum_long_short

end Peres24F4EdgeSplit
