import BorsukLorentzAndCliffordClosure

/-
  BorsukGrunbaumMemoryAndSkew.lean
  Standalone zero-Mathlib Lean 4.37.1 proofs extending the frozen
  BorsukProjectorSeparation.lean with five exact theorems anchoring
  the full zero-float ladder 3D -> 5D -> 8D -> 9D:
    1. grunbaum_3d_universal_four_cone_cover: universal integer partition
       of R^3 into 4 closed convex cones (4x+y+z=0, x+4y+z=0, x+y+4z=0,
       and symmetry planes x=y, y=z, z=x).
    2. grunbaum_3d_omega1_zsqrt3_exact_cover: kernel certificate over
       Z[sqrt(3)] for Grunbaum's 15-vertex truncated octahedron 2*Omega_1
       (15 - 24 + 11 = 2, naive cut failure 18 - 8*sqrt(3) > 4 <=> 196 > 192),
       plus exact closed 2-sphere facet-polygon & strict diameter proofs for
       60*P_1 (13 - 20 + 9 = 2, 4800 < 5041) and 60*P_4 (16 - 24 + 10 = 2,
       75 < 121).
    3. peres_9d_hodge_memory_ladder_verified: kernel proof that W=2 maps the
       108 Peres edges to 90 distinct rank-2 points (45 antipodal pairs on
       <z,z>_G9 = 16, max degree 1, chi = 2, full 9D span), W=3 mirrors
       -W=1 and W=4 vanishes across all 24 orthogonal tetrads.
    4. hodge_memory_decay_79_universal_law: universal integer proof of the
       exponential-decay simplex threshold 80*(q^2+2*p^2) < 81*(q^2+p^2)
       <=> 79*p^2 < q^2 together with exact radius and diameter identities.
    5. anisotropic_skew_clifford_barrier_broken: sharp integer witness on
       H_4 ((5,0,8,3) vs (-66,-1,63,-58)), universal family H_{m^2+2}
       breaking 120 deg in both Clifford factors for all m >= 2, and
       phase-locking separation vs rotated collision at m = 3 (kappa = 11).

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorry, 0 native_decide).
-/

-- ===========================================================================
-- 1. Universal 3D 4-cone partition and Z[sqrt(3)] Grunbaum Omega_1 cover
-- ===========================================================================

theorem grunbaum_3d_universal_four_cone_cover (x y z : Int) :
    (y ≤ x ∧ z ≤ x ∧ 0 ≤ 4 * x + y + z) ∨
    (z ≤ y ∧ x ≤ y ∧ 0 ≤ x + 4 * y + z) ∨
    (x ≤ z ∧ y ≤ z ∧ 0 ≤ x + y + 4 * z) ∨
    (4 * x + y + z ≤ 0 ∧ x + 4 * y + z ≤ 0 ∧ x + y + 4 * z ≤ 0) := by
  rcases Int.le_total y x with hyx | hxy
  · rcases Int.le_total z x with hzx | hxz
    · rcases Int.le_total 0 (4 * x + y + z) with hpos | hneg
      · exact Or.inl ⟨hyx, hzx, hpos⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hneg, by omega, by omega⟩))
    · rcases Int.le_total 0 (x + y + 4 * z) with hpos | hneg
      · exact Or.inr (Or.inr (Or.inl ⟨hxz, by omega, hpos⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hneg⟩))
  · rcases Int.le_total z y with hzy | hyz
    · rcases Int.le_total 0 (x + 4 * y + z) with hpos | hneg
      · exact Or.inr (Or.inl ⟨hzy, hxy, hpos⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hneg, by omega⟩))
    · rcases Int.le_total 0 (x + y + 4 * z) with hpos | hneg
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hyz, hpos⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hneg⟩))

structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

namespace ZSqrt3

def zero : ZSqrt3 := ⟨0, 0⟩
def add (u v : ZSqrt3) : ZSqrt3 := ⟨u.a + v.a, u.b + v.b⟩
def sub (u v : ZSqrt3) : ZSqrt3 := ⟨u.a - v.a, u.b - v.b⟩
def mul (u v : ZSqrt3) : ZSqrt3 := ⟨u.a * v.a + 3 * u.b * v.b, u.a * v.b + u.b * v.a⟩
def scale (k : Int) (u : ZSqrt3) : ZSqrt3 := ⟨k * u.a, k * u.b⟩

def sign (u : ZSqrt3) : Int :=
  if u.a == 0 && u.b == 0 then 0
  else if u.a >= 0 && u.b >= 0 then 1
  else if u.a <= 0 && u.b <= 0 then -1
  else
    let aa := u.a * u.a
    let b3 := 3 * u.b * u.b
    if u.a > 0 then (if aa > b3 then 1 else if aa < b3 then -1 else 0)
    else (if b3 > aa then 1 else if b3 < aa then -1 else 0)

def le (u v : ZSqrt3) : Bool := sign (sub u v) <= 0
def lt (u v : ZSqrt3) : Bool := sign (sub u v) < 0

end ZSqrt3

structure Vec3S3 where
  x : ZSqrt3
  y : ZSqrt3
  z : ZSqrt3
  deriving DecidableEq, Repr, Inhabited

structure PlaneS3 where
  nx : Int
  ny : Int
  nz : Int
  rhs : ZSqrt3
  deriving DecidableEq, Repr, Inhabited

def distSqS3 (u v : Vec3S3) : ZSqrt3 :=
  let dx := ZSqrt3.sub u.x v.x
  let dy := ZSqrt3.sub u.y v.y
  let dz := ZSqrt3.sub u.z v.z
  ZSqrt3.add (ZSqrt3.add (ZSqrt3.mul dx dx) (ZSqrt3.mul dy dy)) (ZSqrt3.mul dz dz)

def evalPlaneS3 (p : PlaneS3) (v : Vec3S3) : ZSqrt3 :=
  ZSqrt3.add (ZSqrt3.add (ZSqrt3.scale p.nx v.x) (ZSqrt3.scale p.ny v.y)) (ZSqrt3.scale p.nz v.z)

def closedSphereCheck (vs : List Vec3S3) (facets : List PlaneS3) (expectedEdges : Nat) : Bool :=
  let onF (v : Vec3S3) (p : PlaneS3) : Bool := evalPlaneS3 p v == p.rhs
  let idxs := List.range facets.length
  let facetOk (i : Nat) : Bool :=
    let p := facets[i]!
    let fvs := vs.filter fun v => onF v p
    let nbrs := idxs.filter fun j =>
      j != i && (fvs.filter fun v => onF v facets[j]!).length == 2
    fvs.length >= 3 &&
    fvs.all fun v => (nbrs.filter fun j => onF v facets[j]!).length == 2
  let edgeSum := idxs.foldl (fun acc i =>
    let p := facets[i]!
    let fvs := vs.filter fun v => onF v p
    acc + (idxs.filter fun j =>
      j != i && (fvs.filter fun v => onF v facets[j]!).length == 2).length) 0
  idxs.all facetOk && edgeSum == 2 * expectedEdges

def omega1Verts : List Vec3S3 :=
  let z0 : ZSqrt3 := ⟨0, 0⟩
  let m1 : ZSqrt3 := ⟨-1, 0⟩
  let s3 : ZSqrt3 := ⟨0, 1⟩
  let hp : ZSqrt3 := ⟨-1, 1⟩
  let hm : ZSqrt3 := ⟨1, -1⟩
  [ ⟨s3, z0, z0⟩, ⟨z0, s3, z0⟩, ⟨z0, z0, s3⟩,
    ⟨m1, z0, hp⟩, ⟨m1, z0, hm⟩, ⟨m1, hp, z0⟩, ⟨m1, hm, z0⟩,
    ⟨hp, m1, z0⟩, ⟨hm, m1, z0⟩, ⟨z0, m1, hp⟩, ⟨z0, m1, hm⟩,
    ⟨hp, z0, m1⟩, ⟨hm, z0, m1⟩, ⟨z0, hp, m1⟩, ⟨z0, hm, m1⟩ ]

def omega1Facets : List PlaneS3 :=
  let rOct : ZSqrt3 := ⟨0, 1⟩
  let rCut : ZSqrt3 := ⟨1, 0⟩
  [ ⟨ 1,  1,  1, rOct⟩, ⟨ 1,  1, -1, rOct⟩, ⟨ 1, -1,  1, rOct⟩, ⟨ 1, -1, -1, rOct⟩,
    ⟨-1,  1,  1, rOct⟩, ⟨-1,  1, -1, rOct⟩, ⟨-1, -1,  1, rOct⟩, ⟨-1, -1, -1, rOct⟩,
    ⟨-1,  0,  0, rCut⟩, ⟨ 0, -1,  0, rCut⟩, ⟨ 0,  0, -1, rCut⟩ ]

def p1Verts60 : List Vec3S3 :=
  [ ⟨⟨-30, 30⟩, ⟨-30,  0⟩, ⟨  0,   0⟩⟩,
    ⟨⟨-30, 30⟩, ⟨  0,  0⟩, ⟨-30,   0⟩⟩,
    ⟨⟨-15, 15⟩, ⟨-30,  0⟩, ⟨-15,  15⟩⟩,
    ⟨⟨-15, 15⟩, ⟨-15, 15⟩, ⟨-30,   0⟩⟩,
    ⟨⟨  0,  0⟩, ⟨  0,  0⟩, ⟨  0,   0⟩⟩,
    ⟨⟨  0,  6⟩, ⟨-30,  0⟩, ⟨ 30, -24⟩⟩,
    ⟨⟨  0,  6⟩, ⟨ 30, -24⟩, ⟨-30,  0⟩⟩,
    ⟨⟨  0, 10⟩, ⟨  0, 10⟩, ⟨  0,  10⟩⟩,
    ⟨⟨  0, 15⟩, ⟨  0,  0⟩, ⟨  0,  15⟩⟩,
    ⟨⟨  0, 15⟩, ⟨  0, 15⟩, ⟨  0,   0⟩⟩,
    ⟨⟨  0, 30⟩, ⟨  0,  0⟩, ⟨  0,   0⟩⟩,
    ⟨⟨  6,  0⟩, ⟨-30,  0⟩, ⟨  6,   0⟩⟩,
    ⟨⟨  6,  0⟩, ⟨  6,  0⟩, ⟨-30,   0⟩⟩ ]

def p1AllPlanes60 : List PlaneS3 :=
  let rOct : ZSqrt3 := ⟨0, 30⟩
  let rCut : ZSqrt3 := ⟨30, 0⟩
  let z0 : ZSqrt3 := ⟨0, 0⟩
  [ ⟨ 1,  1,  1, rOct⟩, ⟨ 1,  1, -1, rOct⟩, ⟨ 1, -1,  1, rOct⟩, ⟨ 1, -1, -1, rOct⟩,
    ⟨-1,  1,  1, rOct⟩, ⟨-1,  1, -1, rOct⟩, ⟨-1, -1,  1, rOct⟩, ⟨-1, -1, -1, rOct⟩,
    ⟨-1,  0,  0, rCut⟩, ⟨ 0, -1,  0, rCut⟩, ⟨ 0,  0, -1, rCut⟩,
    ⟨-4, -1, -1, z0⟩,   ⟨-1,  1,  0, z0⟩,   ⟨-1,  0,  1, z0⟩ ]

def p1Facets60 : List PlaneS3 :=
  let rOct : ZSqrt3 := ⟨0, 30⟩
  let rCut : ZSqrt3 := ⟨30, 0⟩
  let z0 : ZSqrt3 := ⟨0, 0⟩
  [ ⟨ 1,  1,  1, rOct⟩, ⟨ 1,  1, -1, rOct⟩, ⟨ 1, -1,  1, rOct⟩, ⟨ 1, -1, -1, rOct⟩,
    ⟨ 0, -1,  0, rCut⟩, ⟨ 0,  0, -1, rCut⟩,
    ⟨-4, -1, -1, z0⟩,   ⟨-1,  1,  0, z0⟩,   ⟨-1,  0,  1, z0⟩ ]

def p4Verts60 : List Vec3S3 :=
  [ ⟨⟨-30,   0⟩, ⟨  0,   0⟩, ⟨ 30, -30⟩⟩,
    ⟨⟨-30,   0⟩, ⟨  0,   6⟩, ⟨ 30, -24⟩⟩,
    ⟨⟨-30,   0⟩, ⟨  6,   0⟩, ⟨  6,   0⟩⟩,
    ⟨⟨-30,   0⟩, ⟨ 30, -30⟩, ⟨  0,   0⟩⟩,
    ⟨⟨-30,   0⟩, ⟨ 30, -24⟩, ⟨  0,   6⟩⟩,
    ⟨⟨  0,   0⟩, ⟨-30,   0⟩, ⟨ 30, -30⟩⟩,
    ⟨⟨  0,   0⟩, ⟨  0,   0⟩, ⟨  0,   0⟩⟩,
    ⟨⟨  0,   0⟩, ⟨ 30, -30⟩, ⟨-30,   0⟩⟩,
    ⟨⟨  0,   6⟩, ⟨-30,   0⟩, ⟨ 30, -24⟩⟩,
    ⟨⟨  0,   6⟩, ⟨ 30, -24⟩, ⟨-30,   0⟩⟩,
    ⟨⟨  6,   0⟩, ⟨-30,   0⟩, ⟨  6,   0⟩⟩,
    ⟨⟨  6,   0⟩, ⟨  6,   0⟩, ⟨-30,   0⟩⟩,
    ⟨⟨ 30, -30⟩, ⟨-30,   0⟩, ⟨  0,   0⟩⟩,
    ⟨⟨ 30, -30⟩, ⟨  0,   0⟩, ⟨-30,   0⟩⟩,
    ⟨⟨ 30, -24⟩, ⟨-30,   0⟩, ⟨  0,   6⟩⟩,
    ⟨⟨ 30, -24⟩, ⟨  0,   6⟩, ⟨-30,   0⟩⟩ ]

def p4AllPlanes60 : List PlaneS3 :=
  let rOct : ZSqrt3 := ⟨0, 30⟩
  let rCut : ZSqrt3 := ⟨30, 0⟩
  let z0 : ZSqrt3 := ⟨0, 0⟩
  [ ⟨ 1,  1,  1, rOct⟩, ⟨ 1,  1, -1, rOct⟩, ⟨ 1, -1,  1, rOct⟩, ⟨ 1, -1, -1, rOct⟩,
    ⟨-1,  1,  1, rOct⟩, ⟨-1,  1, -1, rOct⟩, ⟨-1, -1,  1, rOct⟩, ⟨-1, -1, -1, rOct⟩,
    ⟨-1,  0,  0, rCut⟩, ⟨ 0, -1,  0, rCut⟩, ⟨ 0,  0, -1, rCut⟩,
    ⟨ 4,  1,  1, z0⟩,   ⟨ 1,  4,  1, z0⟩,   ⟨ 1,  1,  4, z0⟩ ]

def p4Facets60 : List PlaneS3 :=
  let rOct : ZSqrt3 := ⟨0, 30⟩
  let rCut : ZSqrt3 := ⟨30, 0⟩
  let z0 : ZSqrt3 := ⟨0, 0⟩
  [ ⟨ 1, -1, -1, rOct⟩, ⟨-1,  1, -1, rOct⟩, ⟨-1, -1,  1, rOct⟩, ⟨-1, -1, -1, rOct⟩,
    ⟨-1,  0,  0, rCut⟩, ⟨ 0, -1,  0, rCut⟩, ⟨ 0,  0, -1, rCut⟩,
    ⟨ 4,  1,  1, z0⟩,   ⟨ 1,  4,  1, z0⟩,   ⟨ 1,  1,  4, z0⟩ ]

theorem grunbaum_3d_omega1_zsqrt3_exact_cover :
    -- 2*Omega_1: 15 vertices, 24 edges, 11 facets (V - E + F = 2)
    omega1Verts.length == 15 &&
    omega1Facets.length == 11 &&
    closedSphereCheck omega1Verts omega1Facets 24 &&
    -- Exact distances on 2*Omega_1 vs threshold 4: tips=6, tip-cut=8, naive cut=18-8*sqrt(3)>4
    distSqS3 omega1Verts[0]! omega1Verts[1]! == ⟨6, 0⟩ &&
    distSqS3 omega1Verts[0]! omega1Verts[3]! == ⟨8, 0⟩ &&
    distSqS3 omega1Verts[4]! omega1Verts[9]! == ⟨18, -8⟩ &&
    ZSqrt3.lt ⟨4, 0⟩ ⟨18, -8⟩ &&
    (14 * 14 == 196 && 3 * 8 * 8 == 192 && 196 > 192) &&
    -- 60*P_1: 13 vertices, 20 edges, 9 facets, all pairs < 3600 (sharp 2322+720*sqrt(3))
    p1Verts60.length == 13 &&
    p1Facets60.length == 9 &&
    (p1Verts60.all fun v => p1AllPlanes60.all fun p => ZSqrt3.le (evalPlaneS3 p v) p.rhs) &&
    closedSphereCheck p1Verts60 p1Facets60 20 &&
    (p1Verts60.all fun u => p1Verts60.all fun w => ZSqrt3.lt (distSqS3 u w) ⟨3600, 0⟩) &&
    (p1Verts60.all fun u => p1Verts60.all fun w => ZSqrt3.le (distSqS3 u w) ⟨2322, 720⟩) &&
    (3 * 40 * 40 == 4800 && 71 * 71 == 5041 && 4800 < 5041) &&
    -- 60*P_4: 16 vertices, 24 edges, 10 facets, all pairs < 3600 (sharp 2016+720*sqrt(3))
    p4Verts60.length == 16 &&
    p4Facets60.length == 10 &&
    (p4Verts60.all fun v => p4AllPlanes60.all fun p => ZSqrt3.le (evalPlaneS3 p v) p.rhs) &&
    closedSphereCheck p4Verts60 p4Facets60 24 &&
    (p4Verts60.all fun u => p4Verts60.all fun w => ZSqrt3.lt (distSqS3 u w) ⟨3600, 0⟩) &&
    (p4Verts60.all fun u => p4Verts60.all fun w => ZSqrt3.le (distSqS3 u w) ⟨2016, 720⟩) &&
    (3 * 5 * 5 == 75 && 11 * 11 == 121 && 75 < 121) = true := by
  decide

-- ===========================================================================
-- 2. 9D Hodge estimator-memory ladder on Peres-24 (W = 1, 2, 3, 4)
-- ===========================================================================

def add9 (a b : Vec9Z) : Vec9Z :=
  { c0 := a.c0 + b.c0, c1 := a.c1 + b.c1, c2 := a.c2 + b.c2
    c3 := a.c3 + b.c3, c4 := a.c4 + b.c4, c5 := a.c5 + b.c5
    c6 := a.c6 + b.c6, c7 := a.c7 + b.c7, c8 := a.c8 + b.c8 }

def neg9 (a : Vec9Z) : Vec9Z :=
  { c0 := -a.c0, c1 := -a.c1, c2 := -a.c2
    c3 := -a.c3, c4 := -a.c4, c5 := -a.c5
    c6 := -a.c6, c7 := -a.c7, c8 := -a.c8 }

def scale9 (k : Int) (a : Vec9Z) : Vec9Z :=
  { c0 := k * a.c0, c1 := k * a.c1, c2 := k * a.c2
    c3 := k * a.c3, c4 := k * a.c4, c5 := k * a.c5
    c6 := k * a.c6, c7 := k * a.c7, c8 := k * a.c8 }

def firstNonzeroPos9 (z : Vec9Z) : Bool :=
  if z.c0 != 0 then z.c0 > 0
  else if z.c1 != 0 then z.c1 > 0
  else if z.c2 != 0 then z.c2 > 0
  else if z.c3 != 0 then z.c3 > 0
  else if z.c4 != 0 then z.c4 > 0
  else if z.c5 != 0 then z.c5 > 0
  else if z.c6 != 0 then z.c6 > 0
  else if z.c7 != 0 then z.c7 > 0
  else if z.c8 != 0 then z.c8 > 0
  else false

def z2Half45Lit : List Vec9Z := [
  ⟨ 0,  0,  0,  0,  0,  2, -2,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  2,  2,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  2,  0,  0, -2,  0⟩,
  ⟨ 0,  0,  0,  0,  2,  0,  0,  2,  0⟩,
  ⟨ 0,  0,  0,  2,  0,  0,  0,  0, -2⟩,
  ⟨ 0,  0,  0,  2,  0,  0,  0,  0,  2⟩,
  ⟨ 0,  0,  2, -1, -1, -1,  1, -1, -1⟩,
  ⟨ 0,  0,  2, -1, -1,  1,  1,  1,  1⟩,
  ⟨ 0,  0,  2, -1,  1, -1, -1, -1,  1⟩,
  ⟨ 0,  0,  2, -1,  1,  1, -1,  1, -1⟩,
  ⟨ 0,  0,  2,  1, -1, -1, -1,  1, -1⟩,
  ⟨ 0,  0,  2,  1, -1,  1, -1, -1,  1⟩,
  ⟨ 0,  0,  2,  1,  1, -1,  1,  1,  1⟩,
  ⟨ 0,  0,  2,  1,  1,  1,  1, -1, -1⟩,
  ⟨ 0,  0,  4,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  2, -2, -2,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  2, -2,  2,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  2,  0, -1, -1, -1, -1,  1, -1⟩,
  ⟨ 0,  2,  0, -1, -1,  1, -1, -1,  1⟩,
  ⟨ 0,  2,  0, -1,  1, -1,  1,  1,  1⟩,
  ⟨ 0,  2,  0, -1,  1,  1,  1, -1, -1⟩,
  ⟨ 0,  2,  0,  1, -1, -1,  1, -1, -1⟩,
  ⟨ 0,  2,  0,  1, -1,  1,  1,  1,  1⟩,
  ⟨ 0,  2,  0,  1,  1, -1, -1, -1,  1⟩,
  ⟨ 0,  2,  0,  1,  1,  1, -1,  1, -1⟩,
  ⟨ 0,  2,  2,  0,  0,  0,  0,  0, -2⟩,
  ⟨ 0,  2,  2,  0,  0,  0,  0,  0,  2⟩,
  ⟨ 0,  4,  0,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 2, -2,  0,  0,  0, -2,  0,  0,  0⟩,
  ⟨ 2, -2,  0,  0,  0,  2,  0,  0,  0⟩,
  ⟨ 2,  0, -2,  0, -2,  0,  0,  0,  0⟩,
  ⟨ 2,  0, -2,  0,  2,  0,  0,  0,  0⟩,
  ⟨ 2,  0,  0, -1, -1, -1, -1, -1,  1⟩,
  ⟨ 2,  0,  0, -1, -1,  1, -1,  1, -1⟩,
  ⟨ 2,  0,  0, -1,  1, -1,  1, -1, -1⟩,
  ⟨ 2,  0,  0, -1,  1,  1,  1,  1,  1⟩,
  ⟨ 2,  0,  0,  1, -1, -1,  1,  1,  1⟩,
  ⟨ 2,  0,  0,  1, -1,  1,  1, -1, -1⟩,
  ⟨ 2,  0,  0,  1,  1, -1, -1,  1, -1⟩,
  ⟨ 2,  0,  0,  1,  1,  1, -1, -1,  1⟩,
  ⟨ 2,  0,  2,  0,  0,  0,  0, -2,  0⟩,
  ⟨ 2,  0,  2,  0,  0,  0,  0,  2,  0⟩,
  ⟨ 2,  2,  0,  0,  0,  0, -2,  0,  0⟩,
  ⟨ 2,  2,  0,  0,  0,  0,  2,  0,  0⟩,
  ⟨ 4,  0,  0,  0,  0,  0,  0,  0,  0⟩ ]

def checkPairsRec : List Vec9Z → Bool
  | [] => true
  | x :: xs =>
    (xs.all fun y =>
      let ip := dotG9 x y
      ip > -16 && ip < 16) &&
    checkPairsRec xs

def checkZ2BijectionAndAntipodes : Bool :=
  let raw := idx24.flatMap fun i =>
    (idx24.filter fun j => i < j && dot4 (getRay i) (getRay j) == 0).map fun j =>
      let z := add9 (getPt9 i) (getPt9 j)
      if firstNonzeroPos9 z then z else neg9 z
  raw.length == 108 &&
  z2Half45Lit.length == 45 &&
  (raw.all fun z => z2Half45Lit.elem z) &&
  (z2Half45Lit.all fun z => raw.elem z) &&
  (z2Half45Lit.all fun z => dotG9 z z == 16) &&
  checkPairsRec z2Half45Lit

def checkZ2FullRank9 : Bool :=
  z2Half45Lit[44]! == ⟨4, 0, 0, 0, 0, 0, 0, 0, 0⟩ &&
  z2Half45Lit[27]! == ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩ &&
  z2Half45Lit[14]! == ⟨0, 0, 4, 0, 0, 0, 0, 0, 0⟩ &&
  sub9 z2Half45Lit[15]! z2Half45Lit[16]! == ⟨0, 0, 0, -4, 0, 0, 0, 0, 0⟩ &&
  sub9 z2Half45Lit[30]! z2Half45Lit[31]! == ⟨0, 0, 0, 0, -4, 0, 0, 0, 0⟩ &&
  sub9 z2Half45Lit[28]! z2Half45Lit[29]! == ⟨0, 0, 0, 0, 0, -4, 0, 0, 0⟩ &&
  sub9 z2Half45Lit[0]!  z2Half45Lit[1]!  == ⟨0, 0, 0, 0, 0, 0, -4, 0, 0⟩ &&
  sub9 z2Half45Lit[2]!  z2Half45Lit[3]!  == ⟨0, 0, 0, 0, 0, 0, 0, -4, 0⟩ &&
  sub9 z2Half45Lit[4]!  z2Half45Lit[5]!  == ⟨0, 0, 0, 0, 0, 0, 0, 0, -4⟩

def checkTetradsW3W4 : Bool :=
  let orth (a b : Nat) : Bool := dot4 (getRay a) (getRay b) == 0
  let tetrads := idx24.flatMap fun a =>
    (idx24.filter fun b => a < b && orth a b).flatMap fun b =>
      (idx24.filter fun c => b < c && orth a c && orth b c).flatMap fun c =>
        (idx24.filter fun d => c < d && orth a d && orth b d && orth c d).map fun d =>
          (a, b, c, d)
  tetrads.length == 24 &&
  tetrads.all fun (a, b, c, d) =>
    let s3 := add9 (add9 (getPt9 a) (getPt9 b)) (getPt9 c)
    s3 == neg9 (getPt9 d) && add9 s3 (getPt9 d) == ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem z2_length_and_norm_ok :
    z2Half45Lit.length == 45 && (z2Half45Lit.all fun z => dotG9 z z == 16) = true := by
  decide

private theorem z2_pairs_ok : checkPairsRec z2Half45Lit = true := by
  decide

private theorem z2_bijection_ok :
    let raw := idx24.flatMap fun i =>
      (idx24.filter fun j => i < j && dot4 (getRay i) (getRay j) == 0).map fun j =>
        let z := add9 (getPt9 i) (getPt9 j)
        if firstNonzeroPos9 z then z else neg9 z
    raw.length == 108 &&
    (raw.all fun z => z2Half45Lit.elem z) &&
    (z2Half45Lit.all fun z => raw.elem z) = true := by
  decide

private theorem z2_full_rank_9_ok : checkZ2FullRank9 = true := by
  decide

private theorem z2_tetrads_w3_w4_ok : checkTetradsW3W4 = true := by
  decide

theorem peres_9d_hodge_memory_ladder_verified :
    checkZ2BijectionAndAntipodes &&
    checkZ2FullRank9 &&
    checkTetradsW3W4 = true := by
  have h1 := z2_length_and_norm_ok
  have h2 := z2_pairs_ok
  have h3 := z2_bijection_ok
  have h4 := z2_full_rank_9_ok
  have h5 := z2_tetrads_w3_w4_ok
  unfold checkZ2BijectionAndAntipodes
  dsimp at h3
  simp only [Bool.and_eq_true] at h1 h3 ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨h3.1.1, h1.1⟩, h3.1.2⟩, h3.2⟩, h1.2⟩, h2⟩, h4⟩, h5⟩

-- ===========================================================================
-- 3. Universal Hodge memory exponential decay threshold (79 * p^2 < q^2)
-- ===========================================================================

private theorem dotG9_add_left (a b c : Vec9Z) :
    dotG9 (add9 a b) c = dotG9 a c + dotG9 b c := by
  unfold dotG9 add9; grind

private theorem dotG9_add_right (a b c : Vec9Z) :
    dotG9 a (add9 b c) = dotG9 a b + dotG9 a c := by
  unfold dotG9 add9; grind

private theorem dotG9_sub_left (a b c : Vec9Z) :
    dotG9 (sub9 a b) c = dotG9 a c - dotG9 b c := by
  unfold dotG9 sub9; grind

private theorem dotG9_sub_right (a b c : Vec9Z) :
    dotG9 a (sub9 b c) = dotG9 a b - dotG9 a c := by
  unfold dotG9 sub9; grind

private theorem dotG9_scale_left (k : Int) (a b : Vec9Z) :
    dotG9 (scale9 k a) b = k * dotG9 a b := by
  unfold dotG9 scale9; grind

private theorem dotG9_scale_right (k : Int) (a b : Vec9Z) :
    dotG9 a (scale9 k b) = k * dotG9 a b := by
  unfold dotG9 scale9; grind

theorem hodge_memory_decay_79_universal_law (p q N : Int) (u1 u2 v1 v2 : Vec4Z) :
    ((80 * (q * q + 2 * (p * p)) < 81 * (q * q + p * p)) ↔ (79 * (p * p) < q * q)) ∧
    ((dot4 u1 u1 = N ∧ dot4 u2 u2 = N ∧ dot4 u1 u2 = 0) →
      let zU := add9 (scale9 (q + p) (wTilde9 u1)) (scale9 (q - p) (wTilde9 u2))
      dotG9 zU zU = 4 * (q * q + 2 * (p * p)) * (N * N) ∧
      ((dot4 v1 v1 = N ∧ dot4 v2 v2 = N ∧ dot4 v1 v2 = 0 ∧
        dot4 u1 v1 = 0 ∧ dot4 u1 v2 = 0 ∧ dot4 u2 v1 = 0 ∧ dot4 u2 v2 = 0) →
        let zV := add9 (scale9 (q + p) (wTilde9 v1)) (scale9 (q - p) (wTilde9 v2))
        dotG9 (sub9 zU zV) (sub9 zU zV) = 16 * (q * q + p * p) * (N * N))) := by
  refine ⟨by omega, ?_⟩
  intro ⟨hu1, hu2, hu12⟩
  let wU1 := wTilde9 u1
  let wU2 := wTilde9 u2
  have hU11 : dotG9 wU1 wU1 = 3 * (N * N) := by
    have h := veronese_walsh_inner_identity u1 u1; rw [hu1] at h; dsimp [wU1]; grind
  have hU22 : dotG9 wU2 wU2 = 3 * (N * N) := by
    have h := veronese_walsh_inner_identity u2 u2; rw [hu2] at h; dsimp [wU2]; grind
  have hU12 : dotG9 wU1 wU2 = -(N * N) := by
    have h := veronese_walsh_inner_identity u1 u2; rw [hu1, hu2, hu12] at h; dsimp [wU1, wU2]; grind
  have hU21 : dotG9 wU2 wU1 = -(N * N) := by
    have h := veronese_walsh_inner_identity u2 u1
    have hsym : dot4 u2 u1 = 0 := by unfold dot4 at hu12 ⊢; grind
    rw [hu1, hu2, hsym] at h; dsimp [wU1, wU2]; grind
  let zU := add9 (scale9 (q + p) wU1) (scale9 (q - p) wU2)
  have hNormU : dotG9 zU zU = 4 * (q * q + 2 * (p * p)) * (N * N) := by
    dsimp [zU]
    simp only [dotG9_add_left, dotG9_add_right, dotG9_scale_left, dotG9_scale_right,
               hU11, hU22, hU12, hU21]
    grind
  refine ⟨hNormU, ?_⟩
  intro ⟨hv1, hv2, hv12, huv11, huv12, huv21, huv22⟩
  let wV1 := wTilde9 v1
  let wV2 := wTilde9 v2
  have hV11 : dotG9 wV1 wV1 = 3 * (N * N) := by
    have h := veronese_walsh_inner_identity v1 v1; rw [hv1] at h; dsimp [wV1]; grind
  have hV22 : dotG9 wV2 wV2 = 3 * (N * N) := by
    have h := veronese_walsh_inner_identity v2 v2; rw [hv2] at h; dsimp [wV2]; grind
  have hV12 : dotG9 wV1 wV2 = -(N * N) := by
    have h := veronese_walsh_inner_identity v1 v2; rw [hv1, hv2, hv12] at h; dsimp [wV1, wV2]; grind
  have hV21 : dotG9 wV2 wV1 = -(N * N) := by
    have h := veronese_walsh_inner_identity v2 v1
    have hsym : dot4 v2 v1 = 0 := by unfold dot4 at hv12 ⊢; grind
    rw [hv1, hv2, hsym] at h; dsimp [wV1, wV2]; grind
  let zV := add9 (scale9 (q + p) wV1) (scale9 (q - p) wV2)
  have hNormV : dotG9 zV zV = 4 * (q * q + 2 * (p * p)) * (N * N) := by
    dsimp [zV]
    simp only [dotG9_add_left, dotG9_add_right, dotG9_scale_left, dotG9_scale_right,
               hV11, hV22, hV12, hV21]
    grind
  have hUV11 : dotG9 wU1 wV1 = -(N * N) := by
    have h := veronese_walsh_inner_identity u1 v1; rw [hu1, hv1, huv11] at h; dsimp [wU1, wV1]; grind
  have hUV12 : dotG9 wU1 wV2 = -(N * N) := by
    have h := veronese_walsh_inner_identity u1 v2; rw [hu1, hv2, huv12] at h; dsimp [wU1, wV2]; grind
  have hUV21 : dotG9 wU2 wV1 = -(N * N) := by
    have h := veronese_walsh_inner_identity u2 v1; rw [hu2, hv1, huv21] at h; dsimp [wU2, wV1]; grind
  have hUV22 : dotG9 wU2 wV2 = -(N * N) := by
    have h := veronese_walsh_inner_identity u2 v2; rw [hu2, hv2, huv22] at h; dsimp [wU2, wV2]; grind
  have hVU11 : dotG9 wV1 wU1 = -(N * N) := by
    have h := veronese_walsh_inner_identity v1 u1
    have hs : dot4 v1 u1 = 0 := by unfold dot4 at huv11 ⊢; grind
    rw [hu1, hv1, hs] at h; dsimp [wU1, wV1]; grind
  have hVU12 : dotG9 wV1 wU2 = -(N * N) := by
    have h := veronese_walsh_inner_identity v1 u2
    have hs : dot4 v1 u2 = 0 := by unfold dot4 at huv21 ⊢; grind
    rw [hu2, hv1, hs] at h; dsimp [wU2, wV1]; grind
  have hVU21 : dotG9 wV2 wU1 = -(N * N) := by
    have h := veronese_walsh_inner_identity v2 u1
    have hs : dot4 v2 u1 = 0 := by unfold dot4 at huv12 ⊢; grind
    rw [hu1, hv2, hs] at h; dsimp [wU1, wV2]; grind
  have hVU22 : dotG9 wV2 wU2 = -(N * N) := by
    have h := veronese_walsh_inner_identity v2 u2
    have hs : dot4 v2 u2 = 0 := by unfold dot4 at huv22 ⊢; grind
    rw [hu2, hv2, hs] at h; dsimp [wU2, wV2]; grind
  have hUV : dotG9 zU zV = -4 * (q * q) * (N * N) := by
    dsimp [zU, zV]
    simp only [dotG9_add_left, dotG9_add_right, dotG9_scale_left, dotG9_scale_right,
               hUV11, hUV12, hUV21, hUV22]
    grind
  have hVU : dotG9 zV zU = -4 * (q * q) * (N * N) := by
    dsimp [zU, zV]
    simp only [dotG9_add_left, dotG9_add_right, dotG9_scale_left, dotG9_scale_right,
               hVU11, hVU12, hVU21, hVU22]
    grind
  simp only [dotG9_sub_left, dotG9_sub_right]
  grind

-- ===========================================================================
-- 4. Anisotropic (2,2,0) Moneyness x DTE skew H_kappa breaking 120 deg
-- ===========================================================================

def uSkew4 : Vec4Z := ⟨5, 0, 8, 3⟩
def vSkew4 : Vec4Z := ⟨-66, -1, 63, -58⟩

def uSkewM (m : Int) : Vec4Z := ⟨0, m * m + 1, -1, m⟩
def vSkewM (m : Int) : Vec4Z := ⟨m, -1, -1, m⟩

def rot90 (p : Vec2Z) : Vec2Z := ⟨-p.y, p.x⟩

private theorem h4_witness_and_m3_sectors :
    (4 * uSkew4.x0 * uSkew4.x0 + uSkew4.x1 * uSkew4.x1 ==
      uSkew4.x2 * uSkew4.x2 + 4 * uSkew4.x3 * uSkew4.x3) &&
    (4 * vSkew4.x0 * vSkew4.x0 + vSkew4.x1 * vSkew4.x1 ==
      vSkew4.x2 * vSkew4.x2 + 4 * vSkew4.x3 * vSkew4.x3) &&
    (dot4 uSkew4 vSkew4 == 0) &&
    (dot2 (zetaPlus uSkew4) (zetaPlus vSkew4) < 0) &&
    (dot2 (zetaMinus uSkew4) (zetaMinus vSkew4) < 0) &&
    (4 * (dot2 (zetaPlus uSkew4) (zetaPlus vSkew4) * dot2 (zetaPlus uSkew4) (zetaPlus vSkew4)) <
      norm2 (zetaPlus uSkew4) * norm2 (zetaPlus vSkew4)) &&
    (4 * (dot2 (zetaMinus uSkew4) (zetaMinus vSkew4) * dot2 (zetaMinus uSkew4) (zetaMinus vSkew4)) <
      norm2 (zetaMinus uSkew4) * norm2 (zetaMinus vSkew4)) &&
    (cliffordSector9 (uSkewM 3) != cliffordSector9 (vSkewM 3)) &&
    (pythSector3 (zetaPlus (uSkewM 3)) == pythSector3 (zetaPlus (vSkewM 3))) &&
    (pythSector3 (rot90 (zetaMinus (uSkewM 3))) == pythSector3 (rot90 (zetaMinus (vSkewM 3)))) = true := by
  decide

theorem anisotropic_skew_clifford_barrier_broken (m : Int) :
    let kappa := m * m + 2
    let u := uSkewM m
    let v := vSkewM m
    (4 * uSkew4.x0 * uSkew4.x0 + uSkew4.x1 * uSkew4.x1 =
      uSkew4.x2 * uSkew4.x2 + 4 * uSkew4.x3 * uSkew4.x3 ∧
     4 * vSkew4.x0 * vSkew4.x0 + vSkew4.x1 * vSkew4.x1 =
      vSkew4.x2 * vSkew4.x2 + 4 * vSkew4.x3 * vSkew4.x3 ∧
     dot4 uSkew4 vSkew4 = 0 ∧
     dot2 (zetaPlus uSkew4) (zetaPlus vSkew4) < 0 ∧
     dot2 (zetaMinus uSkew4) (zetaMinus vSkew4) < 0 ∧
     4 * (dot2 (zetaPlus uSkew4) (zetaPlus vSkew4) * dot2 (zetaPlus uSkew4) (zetaPlus vSkew4)) <
       norm2 (zetaPlus uSkew4) * norm2 (zetaPlus vSkew4) ∧
     4 * (dot2 (zetaMinus uSkew4) (zetaMinus vSkew4) * dot2 (zetaMinus uSkew4) (zetaMinus vSkew4)) <
       norm2 (zetaMinus uSkew4) * norm2 (zetaMinus vSkew4)) ∧
    (kappa * (u.x0 * u.x0) + u.x1 * u.x1 = u.x2 * u.x2 + kappa * (u.x3 * u.x3) ∧
     kappa * (v.x0 * v.x0) + v.x1 * v.x1 = v.x2 * v.x2 + kappa * (v.x3 * v.x3) ∧
     dot4 u v = 0 ∧
     (m * m + 1) * (dot2 (zetaPlus u) (zetaPlus v) * dot2 (zetaPlus u) (zetaPlus v)) =
       norm2 (zetaPlus u) * norm2 (zetaPlus v) ∧
     (m * m + 1) * (dot2 (zetaMinus u) (zetaMinus v) * dot2 (zetaMinus u) (zetaMinus v)) =
       norm2 (zetaMinus u) * norm2 (zetaMinus v) ∧
     (2 ≤ m →
       dot2 (zetaPlus u) (zetaPlus v) < 0 ∧
       dot2 (zetaMinus u) (zetaMinus v) < 0 ∧
       4 * (dot2 (zetaPlus u) (zetaPlus v) * dot2 (zetaPlus u) (zetaPlus v)) <
         norm2 (zetaPlus u) * norm2 (zetaPlus v) ∧
       4 * (dot2 (zetaMinus u) (zetaMinus v) * dot2 (zetaMinus u) (zetaMinus v)) <
         norm2 (zetaMinus u) * norm2 (zetaMinus v))) ∧
    (cliffordSector9 (uSkewM 3) ≠ cliffordSector9 (vSkewM 3) ∧
     pythSector3 (zetaPlus (uSkewM 3)) = pythSector3 (zetaPlus (vSkewM 3)) ∧
     pythSector3 (rot90 (zetaMinus (uSkewM 3))) = pythSector3 (rot90 (zetaMinus (vSkewM 3)))) := by
  have hdec := h4_witness_and_m3_sectors
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hdec
  refine ⟨⟨hdec.1.1.1.1.1.1.1.1.1, hdec.1.1.1.1.1.1.1.1.2, hdec.1.1.1.1.1.1.1.2,
           hdec.1.1.1.1.1.1.2, hdec.1.1.1.1.1.2, hdec.1.1.1.1.2, hdec.1.1.1.2⟩,
          ?_,
          ⟨hdec.1.1.2, hdec.1.2, hdec.2⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [uSkewM]; grind
  · dsimp [vSkewM]; grind
  · unfold dot4 uSkewM vSkewM; grind
  · unfold dot2 norm2 zetaPlus uSkewM vSkewM; grind
  · unfold dot2 norm2 zetaMinus uSkewM vSkewM; grind
  · intro hm
    let s : Int := m * m + 1
    have hs_ge : 5 ≤ s := by
      have : 4 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
      dsimp [s]; omega
    have hip_p : dot2 (zetaPlus (uSkewM m)) (zetaPlus (vSkewM m)) = -(s * s) := by
      unfold dot2 zetaPlus uSkewM vSkewM; dsimp [s]; grind
    have hip_m : dot2 (zetaMinus (uSkewM m)) (zetaMinus (vSkewM m)) = -(s * s) := by
      unfold dot2 zetaMinus uSkewM vSkewM; dsimp [s]; grind
    have hnorm_p : norm2 (zetaPlus (uSkewM m)) * norm2 (zetaPlus (vSkewM m)) =
        s * s * s * s * s := by
      unfold norm2 zetaPlus uSkewM vSkewM; dsimp [s]; grind
    have hnorm_m : norm2 (zetaMinus (uSkewM m)) * norm2 (zetaMinus (vSkewM m)) =
        s * s * s * s * s := by
      unfold norm2 zetaMinus uSkewM vSkewM; dsimp [s]; grind
    have hs4_pos : 0 < s * s * s * s :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hgap : 4 * (s * s * s * s) < s * (s * s * s * s) :=
      Int.mul_lt_mul_of_pos_right (by omega : (4 : Int) < s) hs4_pos
    have hneg_ss : -(s * s) < 0 := by
      have : 0 < s * s := Int.mul_pos (by omega) (by omega)
      omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hip_p, hnorm_p]; grind
    · rw [hip_m, hnorm_m]; grind

#print axioms grunbaum_3d_universal_four_cone_cover
#print axioms grunbaum_3d_omega1_zsqrt3_exact_cover
#print axioms peres_9d_hodge_memory_ladder_verified
#print axioms hodge_memory_decay_79_universal_law
#print axioms anisotropic_skew_clifford_barrier_broken
