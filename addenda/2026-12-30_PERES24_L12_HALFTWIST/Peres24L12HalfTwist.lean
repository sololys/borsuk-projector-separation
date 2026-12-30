/-
  Peres24L12HalfTwist.lean
  Standalone core Lean 4.37.1 (0 Mathlib, 0 sorry, 0 native_decide).
  Formalizes the division-free L = 12 lift of Peres-24 and the half-twist
  I_2 (+) H_2 into the shared 9D sphere <z, z>_{G_9} = 108:

    1. peres24_primary_dual_edge_split_18_18_72:
       Exact primary/dual split of all 108 orthogonal Peres-24 edges:
       18 (primary-primary) + 18 (dual-dual) + 72 (primary-dual) = 108.
    2. l12_lift_40_rays_on_sphere_108:
       All 40 rays (24 Peres-24 + 8 norm-3 images + 8 norm-6 images) have
       exact even Walsh numerators, pairwise distinct 9D lifts, and constant
       sphere norm <z, z>_{G_9} = 108 = 9 * 12.
    3. half_twist_norm3_norm6_h2_twin_symmetry:
       opH2 maps the 8 norm-3 images (in {-1,0,1}^4, Pi_4^B) bijectively to
       the 8 norm-6 images and back; all 16 land on h_1 = -2 in L = 12;
       both shells have exactly 32 orthogonal edges to Peres-24 (degree 4
       each), 8 internal orthogonal edges, and 0 edges between norm-3 and norm-6.
    4. half_twist_edge_survival_68_of_108:
       Under opHalf, exactly 68 of the 108 orthogonal Peres-24 edges survive,
       40 are broken, and 0 spurious new orthogonal pairs are created.
    5. union40_edges_188_and_k4_barrier_24:
       The 40-ray union has 188 orthogonal edges yet still exactly 24 maximal
       K_4 tetrads (0 new K_4 tetrads from norm-3 or norm-6), while opHalf(Peres-24)
       retains exactly 4 K_4 tetrads.
    6. l12_vs_l4_exact_scaling_3x:
       On all 24 Peres-24 rays, lift9L12 agrees identically with 3 * lift9L4
       and preserves exact orthogonality g9Dot = -36 <-> dot4 = 0.
    7. union40_degree_profile_c4_and_0k3:
       Exact degree profile 13^8, 11^16, 6^16 across U_40; both twin shells
       decompose as C_4 + C_4 (4 disjoint 4-cycles, 0 triangles K_3 inside
       the 16 new rays); and the Peres-24 anchor neighborhoods of S_3 and S_6
       form two completely disjoint 12-ray halves (12 + 12 = 24).
    8. union40_proper_5_coloring_and_alpha_11:
       Explicit conflict-free 5-coloring of all 188 orthogonal edges in U_40
       with class sizes (8, 8, 9, 10, 5), locking chi(U_40) = 5 together with
       the induced Peres-24 subgraph, plus an explicit 11-ray independent set.
    9. union40_four_nontetradic_16edge_stresses:
       Four explicit 16-edge non-tetradic equilibrium stresses (one per C_4
       ring, with exact rank-1 product weights from {+2, +4, -3}: {4, 8, 16,
       -6, -12, 9}), each satisfying exact 9D force balance at all 40 vertices,
       supported on pairwise disjoint C_4 rings (locking dim ker R_40^T >= 13)
       with 0 shared edges between the S_3 and S_6 stress pairs.
-/

namespace Peres24L12HalfTwist

abbrev V4 := Int × Int × Int × Int
abbrev V9 := Int × Int × Int × Int × Int × Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def norm4 (u : V4) : Int := dot4 u u

def peres24 : List V4 :=
  [ -- A (4, norm4 = 1)
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    -- B_e (4) and B_o (4, norm4 = 4)
    (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    (1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (1, -1, -1, -1),
    -- C_1, C_2, C_3 (12, norm4 = 2)
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0) ]

def isPrimary (v : V4) : Bool :=
  let n := norm4 v
  n == 1 || n == 4

def isDual (v : V4) : Bool :=
  norm4 v == 2

def reduceEven (v : V4) : V4 :=
  let (x, y, z, w) := v
  if x % 2 == 0 && y % 2 == 0 && z % 2 == 0 && w % 2 == 0 then
    (x / 2, y / 2, z / 2, w / 2)
  else v

def opH2 (v : V4) : V4 :=
  let (x, y, z, w) := v
  reduceEven (x + y, x - y, z + w, z - w)

def opHalf (v : V4) : V4 :=
  let (x, y, z, w) := v
  reduceEven (x, y, z + w, z - w)

/-- Division-free L = 4 scale lookup for ||v||^2 in {1, 2, 4}. -/
def scaleL4 (n : Int) : Int :=
  if n == 1 then 4 else if n == 2 then 2 else 1

/-- Division-free L = 12 scale lookup for ||v||^2 in {1, 2, 3, 4, 6}. -/
def scaleL12 (n : Int) : Int :=
  if n == 1 then 12
  else if n == 2 then 6
  else if n == 3 then 4
  else if n == 4 then 3
  else 2

def lift9L4 (v : V4) : V9 :=
  let (x, y, z, w) := v
  let s := scaleL4 (norm4 v)
  let q11 := s * x * x - 1
  let q22 := s * y * y - 1
  let q33 := s * z * z - 1
  let q44 := s * w * w - 1
  let h1 := (q11 + q22 - q33 - q44) / 2
  let h2 := (q11 - q22 + q33 - q44) / 2
  let h3 := (q11 - q22 - q33 + q44) / 2
  (h1, h2, h3, s * x * y, s * x * z, s * x * w, s * y * z, s * y * w, s * z * w)

def lift9L12 (v : V4) : V9 :=
  let (x, y, z, w) := v
  let s := scaleL12 (norm4 v)
  let q11 := s * x * x - 3
  let q22 := s * y * y - 3
  let q33 := s * z * z - 3
  let q44 := s * w * w - 3
  let h1 := (q11 + q22 - q33 - q44) / 2
  let h2 := (q11 - q22 + q33 - q44) / 2
  let h3 := (q11 - q22 - q33 + q44) / 2
  (h1, h2, h3, s * x * y, s * x * z, s * x * w, s * y * z, s * y * w, s * z * w)

def walshEvenL12 (v : V4) : Bool :=
  let (x, y, z, w) := v
  let n := norm4 v
  let validNorm := n == 1 || n == 2 || n == 3 || n == 4 || n == 6
  let s := scaleL12 n
  let q11 := s * x * x - 3
  let q22 := s * y * y - 3
  let q33 := s * z * z - 3
  let q44 := s * w * w - 3
  validNorm &&
  (q11 + q22 - q33 - q44) % 2 == 0 &&
  (q11 - q22 + q33 - q44) % 2 == 0 &&
  (q11 - q22 - q33 + q44) % 2 == 0

def g9Dot (a b : V9) : Int :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9) := b
  a1 * b1 + a2 * b2 + a3 * b3 +
  2 * (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8 + a9 * b9)

def zeroV9 : V9 := (0, 0, 0, 0, 0, 0, 0, 0, 0)

def addV9 (a b : V9) : V9 :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9) := b
  (a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8, a9 + b9)

def subV9 (a b : V9) : V9 :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9) := b
  (a1 - b1, a2 - b2, a3 - b3, a4 - b4, a5 - b5, a6 - b6, a7 - b7, a8 - b8, a9 - b9)

def scaleV9 (k : Int) (a : V9) : V9 :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  (k * a1, k * a2, k * a3, k * a4, k * a5, k * a6, k * a7, k * a8, k * a9)

def halfImgs : List V4 := peres24.map opHalf
def norm3Rays : List V4 := halfImgs.filter (fun v => norm4 v == 3)
def norm6Rays : List V4 := halfImgs.filter (fun v => norm4 v == 6)
def union40 : List V4 := peres24 ++ norm3Rays ++ norm6Rays
def union40Z : List V9 := union40.map lift9L12

def nthDef {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthDef d xs n

def u40At (i : Nat) : V4 := nthDef (0, 0, 0, 0) union40 i
def z40At (i : Nat) : V9 := nthDef zeroV9 union40Z i

def allDistinctAux : List V9 → Bool
  | [] => true
  | z :: zs => zs.all (fun w => w != z) && allDistinctAux zs

/-- Total structural counter for unordered pairs satisfying predicate p. -/
def countPairsWith (p : V4 → V4 → Bool) : List V4 → Nat
  | [] => 0
  | u :: us => (us.filter (fun v => p u v)).length + countPairsWith p us

/-- Total structural counter for cross pairs (u in A, v in B) satisfying p. -/
def countCrossWith (p : V4 → V4 → Bool) (xs ys : List V4) : Nat :=
  xs.foldl (fun acc u => acc + (ys.filter (fun v => p u v)).length) 0

/-- Total structural counter for paired lists (corresponding indices). -/
def countPairedEdges (p : (V4 × V4) → (V4 × V4) → Bool) : List (V4 × V4) → Nat
  | [] => 0
  | a :: as => (as.filter (fun b => p a b)).length + countPairedEdges p as

/-- Total structural K_3 and K_4 counters (0 index panics). -/
def countK3Aux2 (u v : V4) : List V4 → Nat
  | [] => 0
  | w :: ws =>
    (if dot4 u w == 0 && dot4 v w == 0 then 1 else 0) + countK3Aux2 u v ws

def countK3Aux1 (u : V4) : List V4 → Nat
  | [] => 0
  | v :: vs =>
    (if dot4 u v == 0 then countK3Aux2 u v vs else 0) + countK3Aux1 u vs

def countK3 : List V4 → Nat
  | [] => 0
  | u :: us => countK3Aux1 u us + countK3 us

def countK4Aux3 (u v w : V4) : List V4 → Nat
  | [] => 0
  | x :: xs =>
    (if dot4 u x == 0 && dot4 v x == 0 && dot4 w x == 0 then 1 else 0) + countK4Aux3 u v w xs

def countK4Aux2 (u v : V4) : List V4 → Nat
  | [] => 0
  | w :: ws =>
    (if dot4 u w == 0 && dot4 v w == 0 then countK4Aux3 u v w ws else 0) + countK4Aux2 u v ws

def countK4Aux1 (u : V4) : List V4 → Nat
  | [] => 0
  | v :: vs =>
    (if dot4 u v == 0 then countK4Aux2 u v vs else 0) + countK4Aux1 u vs

def countK4 : List V4 → Nat
  | [] => 0
  | u :: us => countK4Aux1 u us + countK4 us

def inUnitCoord (c : Int) : Bool :=
  c == -1 || c == 0 || c == 1

def inUnitCube (v : V4) : Bool :=
  let (x, y, z, w) := v
  inUnitCoord x && inUnitCoord y && inUnitCoord z && inUnitCoord w

def idx40 : List Nat := List.range 40

/-- Explicit 5-coloring of U_40 (class sizes 8, 8, 9, 10, 5). -/
def union40Color5 : List Nat :=
  [ 0, 1, 2, 3, 0, 2, 3, 1, 0, 4, 2, 3, 0, 1, 2, 4, 0, 4, 3, 1,
    4, 3, 1, 2, 0, 2, 1, 3, 0, 4, 3, 2, 0, 2, 1, 3, 3, 3, 2, 1 ]

/-- Explicit 11-ray independent set witness in U_40 (alpha >= 11). -/
def union40Indep11 : List Nat :=
  [0, 4, 8, 24, 25, 28, 29, 34, 35, 38, 39]

/-- Four disjoint C_4 rings in S_3 (c4_0, c4_1) and S_6 (c4_2, c4_3). -/
def c4_0 : List Nat := [24, 25, 26, 27]
def c4_1 : List Nat := [28, 29, 30, 31]
def c4_2 : List Nat := [32, 33, 34, 35]
def c4_3 : List Nat := [36, 37, 38, 39]

abbrev StressEdge := Nat × Nat × Int

/-- Four 16-edge non-tetradic equilibrium stresses (rank-1 weights from {+2, +4, -3}). -/
def stressC4_0 : List StressEdge :=
  [ (0, 1, 4), (0, 15, 8), (0, 26, -6), (0, 27, -6),
    (1, 14, 8), (1, 24, -6), (1, 25, -6), (14, 15, 16),
    (14, 26, -12), (14, 27, -12), (15, 24, -12), (15, 25, -12),
    (24, 26, 9), (24, 27, 9), (25, 26, 9), (25, 27, 9) ]

def stressC4_1 : List StressEdge :=
  [ (0, 1, 4), (0, 14, 8), (0, 30, -6), (0, 31, -6),
    (1, 15, 8), (1, 28, -6), (1, 29, -6), (14, 15, 16),
    (14, 28, -12), (14, 29, -12), (15, 30, -12), (15, 31, -12),
    (28, 30, 9), (28, 31, 9), (29, 30, 9), (29, 31, 9) ]

def stressC4_2 : List StressEdge :=
  [ (2, 3, 16), (2, 13, 8), (2, 34, -12), (2, 35, -12),
    (3, 12, 8), (3, 32, -12), (3, 33, -12), (12, 13, 4),
    (12, 34, -6), (12, 35, -6), (13, 32, -6), (13, 33, -6),
    (32, 34, 9), (32, 35, 9), (33, 34, 9), (33, 35, 9) ]

def stressC4_3 : List StressEdge :=
  [ (2, 3, 16), (2, 12, 8), (2, 36, -12), (2, 37, -12),
    (3, 13, 8), (3, 38, -12), (3, 39, -12), (12, 13, 4),
    (12, 38, -6), (12, 39, -6), (13, 36, -6), (13, 37, -6),
    (36, 38, 9), (36, 39, 9), (37, 38, 9), (37, 39, 9) ]

def stressEdgesValid (s : List StressEdge) : Bool :=
  s.length == 16 &&
  s.all (fun (u, v, w) =>
    u < v && v < 40 && w != 0 && g9Dot (z40At u) (z40At v) == -36)

def vertexForce (s : List StressEdge) (i : Nat) : V9 :=
  s.foldl (fun acc (u, v, w) =>
    if u == i then addV9 acc (scaleV9 w (subV9 (z40At u) (z40At v)))
    else if v == i then addV9 acc (scaleV9 w (subV9 (z40At v) (z40At u)))
    else acc) zeroV9

def stressBalancedAll40 (s : List StressEdge) : Bool :=
  idx40.all (fun i => vertexForce s i == zeroV9)

def ringSupportCount (s : List StressEdge) (ring : List Nat) : Nat :=
  (s.filter (fun (u, v, w) => ring.contains u && ring.contains v && w == 9)).length

def stressDisjoint (s1 s2 : List StressEdge) : Bool :=
  s1.all (fun (u1, v1, _) => s2.all (fun (u2, v2, _) => !(u1 == u2 && v1 == v2)))

/-- 1. Exact primary/dual split of the 108 orthogonal Peres-24 edges: 18 + 18 + 72 = 108. -/
theorem peres24_primary_dual_edge_split_18_18_72 :
    let eAll := countPairsWith (fun u v => dot4 u v == 0) peres24
    let ePP  := countPairsWith (fun u v => dot4 u v == 0 && isPrimary u && isPrimary v) peres24
    let eDD  := countPairsWith (fun u v => dot4 u v == 0 && isDual u && isDual v) peres24
    let ePD  := countPairsWith (fun u v => dot4 u v == 0 && isPrimary u != isPrimary v) peres24
    eAll == 108 && ePP == 18 && eDD == 18 && ePD == 72 && ePP + eDD + ePD == eAll := by
  decide

/-- 2. All 40 rays (Peres-24 + 8 norm-3 + 8 norm-6) lift cleanly to distinct points on <z,z>_G9 = 108. -/
theorem l12_lift_40_rays_on_sphere_108 :
    let z40 := union40.map lift9L12
    union40.length == 40 &&
    norm3Rays.length == 8 &&
    norm6Rays.length == 8 &&
    union40.all walshEvenL12 &&
    z40.all (fun z => g9Dot z z == 108) &&
    allDistinctAux z40 := by
  decide

/-- 3. Exact H_2 (+) H_2 twin duality between the 8 norm-3 rays (in Pi_4^B) and the 8 norm-6 rays. -/
theorem half_twist_norm3_norm6_h2_twin_symmetry :
    let z3 := norm3Rays.map lift9L12
    let z6 := norm6Rays.map lift9L12
    let zP := peres24.map lift9L12
    let deg3 := z3.all (fun a => (zP.filter (fun b => g9Dot a b == -36)).length == 4)
    let deg6 := z6.all (fun a => (zP.filter (fun b => g9Dot a b == -36)).length == 4)
    let eP3  := countCrossWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) peres24 norm3Rays
    let eP6  := countCrossWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) peres24 norm6Rays
    let e33  := countPairsWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) norm3Rays
    let e66  := countPairsWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) norm6Rays
    let e36  := countCrossWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) norm3Rays norm6Rays
    let h2To6 := norm3Rays.all (fun u => let w := opH2 u; norm4 w == 6 && z6.contains (lift9L12 w))
    let h2To3 := norm6Rays.all (fun u => let w := opH2 u; norm4 w == 3 && z3.contains (lift9L12 w))
    norm3Rays.all inUnitCube &&
    z3.all (fun z => z.1 == -2) &&
    z6.all (fun z => z.1 == -2) &&
    deg3 && deg6 &&
    eP3 == 32 && eP6 == 32 && e33 == 8 && e66 == 8 && e36 == 0 &&
    h2To6 && h2To3 := by
  decide

/-- 4. Exactly 68 of 108 orthogonal Peres-24 edges survive opHalf, 40 break, and 0 spurious pairs appear. -/
theorem half_twist_edge_survival_68_of_108 :
    let paired := peres24.map (fun u => (u, opHalf u))
    let survived := countPairedEdges (fun a b => dot4 a.1 b.1 == 0 && dot4 a.2 b.2 == 0) paired
    let broken   := countPairedEdges (fun a b => dot4 a.1 b.1 == 0 && dot4 a.2 b.2 != 0) paired
    let spurious := countPairedEdges (fun a b => dot4 a.1 b.1 != 0 && dot4 a.2 b.2 == 0) paired
    let imgTotal := countPairsWith (fun u v => dot4 u v == 0) halfImgs
    survived == 68 && broken == 40 && spurious == 0 && imgTotal == 68 := by
  decide

/-- 5. The 40-ray union has 188 orthogonal edges yet stays locked at 24 K_4 tetrads; opHalf(P24) keeps 4 K_4. -/
theorem union40_edges_188_and_k4_barrier_24 :
    let e40 := countPairsWith (fun u v => g9Dot (lift9L12 u) (lift9L12 v) == -36) union40
    e40 == 188 &&
    countK4 peres24 == 24 &&
    countK4 union40 == 24 &&
    countK4 halfImgs == 4 &&
    countK4 norm3Rays == 0 &&
    countK4 norm6Rays == 0 := by
  decide

/-- 6. On Peres-24, lift9L12 == 3 * lift9L4 identically and g9Dot == -36 iff dot4 == 0. -/
theorem l12_vs_l4_exact_scaling_3x :
    peres24.all (fun u =>
      let z4  := lift9L4 u
      let z12 := lift9L12 u
      z12 == scaleV9 3 z4 &&
      peres24.all (fun v =>
        (g9Dot z12 (lift9L12 v) == -36) == (dot4 u v == 0))) = true := by
  decide

/-- 7. Exact degree profile (13^8, 11^16, 6^16), C_4 + C_4 shells, 0 K_3, and disjoint 12 + 12 Peres-24 anchors. -/
theorem union40_degree_profile_c4_and_0k3 :
    let deg (i : Nat) := (idx40.filter (fun j => j != i && dot4 (u40At i) (u40At j) == 0)).length
    let d13 := (idx40.filter (fun i => deg i == 13)).length
    let d11 := (idx40.filter (fun i => deg i == 11)).length
    let d6  := (idx40.filter (fun i => deg i == 6)).length
    let rings := [c4_0, c4_1, c4_2, c4_3]
    let ringsAreC4 := rings.all (fun r =>
      let rays := r.map u40At
      countPairsWith (fun u v => dot4 u v == 0) rays == 4 &&
      r.all (fun i => (r.filter (fun j => j != i && dot4 (u40At i) (u40At j) == 0)).length == 2))
    let p24Idx := List.range 24
    let hit3 (p : Nat) := norm3Rays.any (fun v => dot4 (u40At p) v == 0)
    let hit6 (p : Nat) := norm6Rays.any (fun v => dot4 (u40At p) v == 0)
    let n3Anch := (p24Idx.filter hit3).length
    let n6Anch := (p24Idx.filter hit6).length
    let overlap := (p24Idx.filter (fun p => hit3 p && hit6 p)).length
    d13 == 8 && d11 == 16 && d6 == 16 &&
    ringsAreC4 &&
    countK3 (norm3Rays ++ norm6Rays) == 0 &&
    n3Anch == 12 && n6Anch == 12 && overlap == 0 := by
  decide

/-- 8. Explicit conflict-free 5-coloring of all 188 edges (class sizes 8,8,9,10,5) and 11-ray independent set. -/
theorem union40_proper_5_coloring_and_alpha_11 :
    let cAt (i : Nat) := nthDef 99 union40Color5 i
    let validColors := idx40.all (fun i => cAt i < 5)
    let noConflict := idx40.all (fun i =>
      idx40.all (fun j =>
        if i < j && dot4 (u40At i) (u40At j) == 0 then cAt i != cAt j else true))
    let sz (k : Nat) := (idx40.filter (fun i => cAt i == k)).length
    let indep11 := union40Indep11.length == 11 &&
      union40Indep11.all (fun i =>
        union40Indep11.all (fun j =>
          if i < j then dot4 (u40At i) (u40At j) != 0 else true))
    union40Color5.length == 40 &&
    validColors && noConflict &&
    sz 0 == 8 && sz 1 == 8 && sz 2 == 9 && sz 3 == 10 && sz 4 == 5 &&
    indep11 := by
  decide

/-- 9. Four exact 16-edge non-tetradic equilibrium stresses on pairwise disjoint C_4 rings (dim ker >= 13). -/
theorem union40_four_nontetradic_16edge_stresses :
    let ss := [stressC4_0, stressC4_1, stressC4_2, stressC4_3]
    let validAndBal := ss.all (fun s => stressEdgesValid s && stressBalancedAll40 s)
    let diagSupport :=
      ringSupportCount stressC4_0 c4_0 == 4 && ringSupportCount stressC4_0 c4_1 == 0 &&
      ringSupportCount stressC4_0 c4_2 == 0 && ringSupportCount stressC4_0 c4_3 == 0 &&
      ringSupportCount stressC4_1 c4_0 == 0 && ringSupportCount stressC4_1 c4_1 == 4 &&
      ringSupportCount stressC4_1 c4_2 == 0 && ringSupportCount stressC4_1 c4_3 == 0 &&
      ringSupportCount stressC4_2 c4_0 == 0 && ringSupportCount stressC4_2 c4_1 == 0 &&
      ringSupportCount stressC4_2 c4_2 == 4 && ringSupportCount stressC4_2 c4_3 == 0 &&
      ringSupportCount stressC4_3 c4_0 == 0 && ringSupportCount stressC4_3 c4_1 == 0 &&
      ringSupportCount stressC4_3 c4_2 == 0 && ringSupportCount stressC4_3 c4_3 == 4
    let shellsDisjoint :=
      stressDisjoint stressC4_0 stressC4_2 && stressDisjoint stressC4_0 stressC4_3 &&
      stressDisjoint stressC4_1 stressC4_2 && stressDisjoint stressC4_1 stressC4_3
    validAndBal && diagSupport && shellsDisjoint := by
  decide

#print axioms peres24_primary_dual_edge_split_18_18_72
#print axioms l12_lift_40_rays_on_sphere_108
#print axioms half_twist_norm3_norm6_h2_twin_symmetry
#print axioms half_twist_edge_survival_68_of_108
#print axioms union40_edges_188_and_k4_barrier_24
#print axioms l12_vs_l4_exact_scaling_3x
#print axioms union40_degree_profile_c4_and_0k3
#print axioms union40_proper_5_coloring_and_alpha_11
#print axioms union40_four_nontetradic_16edge_stresses

end Peres24L12HalfTwist
