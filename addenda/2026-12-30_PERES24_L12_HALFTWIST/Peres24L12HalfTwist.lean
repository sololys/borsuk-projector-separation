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

def scaleV9 (k : Int) (a : V9) : V9 :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  (k * a1, k * a2, k * a3, k * a4, k * a5, k * a6, k * a7, k * a8, k * a9)

def halfImgs : List V4 := peres24.map opHalf
def norm3Rays : List V4 := halfImgs.filter (fun v => norm4 v == 3)
def norm6Rays : List V4 := halfImgs.filter (fun v => norm4 v == 6)
def union40 : List V4 := peres24 ++ norm3Rays ++ norm6Rays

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

/-- Total structural K_4 counter (0 index panics). -/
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

#print axioms peres24_primary_dual_edge_split_18_18_72
#print axioms l12_lift_40_rays_on_sphere_108
#print axioms half_twist_norm3_norm6_h2_twin_symmetry
#print axioms half_twist_edge_survival_68_of_108
#print axioms union40_edges_188_and_k4_barrier_24
#print axioms l12_vs_l4_exact_scaling_3x

end Peres24L12HalfTwist
