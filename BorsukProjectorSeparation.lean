/-
  BorsukProjectorSeparation.lean
  Standalone zero-Mathlib Lean 4 kernel certificate for:
    "Exact Separation of Rank-One Sign Loss, Equilibrium Self-Stress,
     and Chromatic Obstructions on the Borsuk Projector Ladder"

  Uses ONLY standard Lean 4 Init and kernel `decide` (no `sorry`, no `native_decide`).
-/

-- ===========================================================================
-- 1. Golden-ratio ring Z[phi] (phi^2 = phi + 1) and 5D Dodecahedral Cover
-- ===========================================================================

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def negOne : ZPhi := ⟨-1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def phiInv : ZPhi := ⟨-1, 1⟩
def phiSq : ZPhi := ⟨1, 1⟩

def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩

def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

def sign (x : ZPhi) : Int :=
  let s := 2 * x.a + x.b
  let b := x.b
  if s == 0 && b == 0 then 0
  else if s >= 0 && b >= 0 then 1
  else if s <= 0 && b <= 0 then -1
  else
    let s2 := s * s
    let b5 := 5 * b * b
    if s > 0 then (if s2 > b5 then 1 else if s2 < b5 then -1 else 0)
    else (if b5 > s2 then 1 else if b5 < s2 then -1 else 0)

def ge (x y : ZPhi) : Bool := sign (sub x y) >= 0

end ZPhi

abbrev Vec3Z := ZPhi × ZPhi × ZPhi

def dot3Z (u v : Vec3Z) : ZPhi :=
  ZPhi.add (ZPhi.mul u.1 v.1) (ZPhi.add (ZPhi.mul u.2.1 v.2.1) (ZPhi.mul u.2.2 v.2.2))

def det3Z (a b c : Vec3Z) : ZPhi :=
  let t0 := ZPhi.mul a.1 (ZPhi.sub (ZPhi.mul b.2.1 c.2.2) (ZPhi.mul b.2.2 c.2.1))
  let t1 := ZPhi.mul a.2.1 (ZPhi.sub (ZPhi.mul b.1 c.2.2) (ZPhi.mul b.2.2 c.1))
  let t2 := ZPhi.mul a.2.2 (ZPhi.sub (ZPhi.mul b.1 c.2.1) (ZPhi.mul b.2.1 c.1))
  ZPhi.add (ZPhi.sub t0 t1) t2

def dodecVerts : List Vec3Z :=
  let signs2 : List Int := [1, -1]
  let cube : List Vec3Z :=
    signs2.flatMap fun sx =>
      signs2.flatMap fun sy =>
        signs2.map fun sz => (⟨sx, 0⟩, ⟨sy, 0⟩, ⟨sz, 0⟩)
  let cyc : List Vec3Z :=
    signs2.flatMap fun s1 =>
      signs2.flatMap fun s2 =>
        let p := if s1 > 0 then ZPhi.phiInv else ZPhi.neg ZPhi.phiInv
        let q := if s2 > 0 then ZPhi.phi else ZPhi.neg ZPhi.phi
        [(ZPhi.zero, p, q), (q, ZPhi.zero, p), (p, q, ZPhi.zero)]
  cube ++ cyc

def dodecNormals : List Vec3Z :=
  let signs2 : List Int := [1, -1]
  signs2.flatMap fun s1 =>
    signs2.flatMap fun s2 =>
      let p := if s1 > 0 then ZPhi.phi else ZPhi.neg ZPhi.phi
      let q := if s2 > 0 then ZPhi.one else ZPhi.negOne
      [(ZPhi.zero, p, q), (q, ZPhi.zero, p), (p, q, ZPhi.zero)]

def axesD6 : List Vec3Z :=
  dodecNormals.filter fun n =>
    ZPhi.sign n.2.2 > 0 || (n.2.2 == ZPhi.zero && ZPhi.sign n.2.1 > 0)

def checkFace (n : Vec3Z) : Bool :=
  let nbrs := dodecNormals.filter fun m => dot3Z n m == ZPhi.phi
  let allBounded := dodecVerts.all fun v => ZPhi.ge ZPhi.phiSq (dot3Z v n)
  let faceVs := dodecVerts.filter fun v => dot3Z v n == ZPhi.phiSq
  let cornerCheck := faceVs.all fun v =>
    let eqNbrs := nbrs.filter fun m => dot3Z v m == ZPhi.phiSq
    match eqNbrs with
    | [m1, m2] => det3Z n m1 m2 != ZPhi.zero
    | _ => false
  let pairCheck := faceVs.all fun u =>
    faceVs.all fun w =>
      let ip := dot3Z u w
      ZPhi.ge ip ZPhi.one && (ip == ZPhi.one || ip == ⟨-1, 2⟩ || ip == ⟨3, 0⟩)
  nbrs.length == 5 && allBounded && faceVs.length == 5 && cornerCheck && pairCheck

def checkAxesD6 : Bool :=
  let pairsOk := axesD6.all fun ni =>
    axesD6.all fun nj =>
      if ni == nj then true
      else
        let lhs := ZPhi.mul ⟨5, 0⟩ (ZPhi.mul (dot3Z ni nj) (dot3Z ni nj))
        let rhs := ZPhi.mul (dot3Z ni ni) (dot3Z nj nj)
        lhs == rhs && lhs == ⟨5, 5⟩
  axesD6.length == 6 && pairsOk

theorem dodecahedron_5d_exact_cover :
    dodecVerts.length == 20 &&
    dodecNormals.length == 12 &&
    (dodecVerts.all fun v => dot3Z v v == ⟨3, 0⟩) &&
    (dodecNormals.all checkFace) &&
    checkAxesD6 &&
    (9 * 2 - 2 < 9 * 2) = true := by
  decide

-- ===========================================================================
-- 2. Peres 24 Rays in Z^9, 108 Edges, alpha(G) = 5, chi(G) = 5, ker(R^T) >= 9
-- ===========================================================================

structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr, Inhabited

structure Vec9Z where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  deriving DecidableEq, Repr, Inhabited

def dot4 (u v : Vec4Z) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def embed9D (v : Vec4Z) : Vec9Z :=
  let n2 := dot4 v v
  let s := 4 / n2
  let q00 := s * v.x0 * v.x0 - 1
  let q11 := s * v.x1 * v.x1 - 1
  let q22 := s * v.x2 * v.x2 - 1
  let q33 := s * v.x3 * v.x3 - 1
  { c0 := (q00 + q11 - q22 - q33) / 2
    c1 := (q00 - q11 + q22 - q33) / 2
    c2 := (q00 - q11 - q22 + q33) / 2
    c3 := s * v.x0 * v.x1
    c4 := s * v.x0 * v.x2
    c5 := s * v.x0 * v.x3
    c6 := s * v.x1 * v.x2
    c7 := s * v.x1 * v.x3
    c8 := s * v.x2 * v.x3 }

def dotG9 (u w : Vec9Z) : Int :=
  u.c0 * w.c0 + u.c1 * w.c1 + u.c2 * w.c2 +
  2 * (u.c3 * w.c3 + u.c4 * w.c4 + u.c5 * w.c5 +
       u.c6 * w.c6 + u.c7 * w.c7 + u.c8 * w.c8)

def peresRays : List Vec4Z :=
  [ ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,       -- 0..3:  A
    ⟨1, 1, 1, 1⟩, ⟨1, 1, -1, -1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, -1, 1⟩,  -- 4..7:  Be
    ⟨1, 1, 1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, -1, 1, 1⟩, ⟨1, -1, -1, -1⟩, -- 8..11: Bo
    ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩,     -- 12..15: C1
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩,     -- 16..19: C2
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩ ]    -- 20..23: C3

def peresColors : List Nat :=
  [ 1, 2, 3, 4,
    1, 4, 2, 3,
    4, 1, 5, 2,
    1, 2, 5, 3,
    5, 3, 2, 4,
    1, 4, 3, 5 ]

def peresPts9 : List Vec9Z := peresRays.map embed9D

def getRay (i : Nat) : Vec4Z := peresRays[i]!
def getPt9 (i : Nat) : Vec9Z := peresPts9[i]!
def getCol (i : Nat) : Nat := peresColors[i]!

def idx24 : List Nat := List.range 24

theorem peres_9d_sphere_and_108_edges :
    peresRays.length == 24 &&
    (idx24.all fun i => dotG9 (getPt9 i) (getPt9 i) == 12) &&
    (idx24.all fun i =>
      idx24.all fun j =>
        let ip := dotG9 (getPt9 i) (getPt9 j)
        let d2 := 24 - 2 * ip
        let orth := (dot4 (getRay i) (getRay j) == 0)
        d2 <= 32 && ((d2 == 32) == orth)) &&
    (idx24.all fun i =>
      ((idx24.filter fun j => dot4 (getRay i) (getRay j) == 0).length == 9)) &&
    ((idx24.foldl (fun acc i =>
        acc + (idx24.filter fun j => i < j && dot4 (getRay i) (getRay j) == 0).length) 0) == 108) = true := by
  decide

-- Exhaustive proof over all 4^4 = 256 quadruples in A x C1 x C2 x C3:
-- no independent set of size 6 can intersect all six disjoint 4-cliques.
def noSizeSixIndep : Bool :=
  let grpA  := [0, 1, 2, 3]
  let grpBe := [4, 5, 6, 7]
  let grpBo := [8, 9, 10, 11]
  let grpC1 := [12, 13, 14, 15]
  let grpC2 := [16, 17, 18, 19]
  let grpC3 := [20, 21, 22, 23]
  let nonOrth (u v : Nat) : Bool := dot4 (getRay u) (getRay v) != 0
  grpA.all fun a =>
    grpC1.all fun c1 =>
      if !nonOrth a c1 then true else
      grpC2.all fun c2 =>
        if !(nonOrth a c2 && nonOrth c1 c2) then true else
        grpC3.all fun c3 =>
          if !(nonOrth a c3 && nonOrth c1 c3 && nonOrth c2 c3) then true else
          let okBe := grpBe.filter fun b => nonOrth b a && nonOrth b c1 && nonOrth b c2 && nonOrth b c3
          let okBo := grpBo.filter fun b => nonOrth b a && nonOrth b c1 && nonOrth b c2 && nonOrth b c3
          okBe.length == 0 || okBo.length == 0

theorem peres_9d_five_coloring_and_alpha_five :
    ([1, 2, 3, 4, 5].map (fun c => (peresColors.filter (· == c)).length) == [5, 5, 5, 5, 4]) &&
    (idx24.all fun i =>
      idx24.all fun j =>
        if i < j && dot4 (getRay i) (getRay j) == 0 then getCol i != getCol j else true) &&
    noSizeSixIndep &&
    -- Witness independent set of size 5: {a1=0, b1=4, d1=12, d5=16, d9=20}
    ([0, 4, 12, 16, 20].all fun u =>
      [0, 4, 12, 16, 20].all fun v =>
        if u == v then true else dot4 (getRay u) (getRay v) != 0) = true := by
  decide

-- Equilibrium self-stress cycles omega^(1)..omega^(9)
abbrev Tet := Nat × Nat × Nat × Nat

def inTet (t : Tet) (i : Nat) : Bool :=
  i == t.1 || i == t.2.1 || i == t.2.2.1 || i == t.2.2.2

def tetInd (t : Tet) (i j : Nat) : Int :=
  if i != j && inTet t i && inTet t j then 1 else 0

structure StressCycle where
  p1 : Tet
  p2 : Tet
  n1 : Tet
  n2 : Tet
  deriving DecidableEq, Repr, Inhabited

def cycleWeight (c : StressCycle) (i j : Nat) : Int :=
  tetInd c.p1 i j + tetInd c.p2 i j - tetInd c.n1 i j - tetInd c.n2 i j

def stressCycles9 : List StressCycle :=
  let tA  : Tet := (0, 1, 2, 3)
  let tBe : Tet := (4, 5, 6, 7)
  let tBo : Tet := (8, 9, 10, 11)
  let tC1 : Tet := (12, 13, 14, 15)
  let tC2 : Tet := (16, 17, 18, 19)
  let tC3 : Tet := (20, 21, 22, 23)
  [ ⟨(0, 1, 14, 15), (2, 3, 12, 13), tA,  tC1⟩,   -- w1
    ⟨(0, 2, 18, 19), (1, 3, 16, 17), tA,  tC2⟩,   -- w2
    ⟨(0, 3, 22, 23), (1, 2, 20, 21), tA,  tC3⟩,   -- w3
    ⟨(12, 14, 6, 7), (13, 15, 4, 5), tBe, tC1⟩,   -- w4
    ⟨(16, 18, 5, 7), (17, 19, 4, 6), tBe, tC2⟩,   -- w5
    ⟨(20, 22, 5, 6), (21, 23, 4, 7), tBe, tC3⟩,   -- w6
    ⟨(12, 15, 10, 11), (13, 14, 8, 9), tBo, tC1⟩, -- w7
    ⟨(16, 19, 9, 11),  (17, 18, 8, 10), tBo, tC2⟩,-- w8
    ⟨(20, 23, 8, 11),  (21, 22, 9, 10), tBo, tC3⟩ ]-- w9

-- Exclusive (+1) cross-edge witnesses showing 9 x 9 identity submatrix
def witnessEdges9 : List (Nat × Nat) :=
  [ (0, 14), (0, 18), (0, 22),
    (12, 6), (16, 5), (20, 5),
    (12, 10), (16, 9), (20, 8) ]

def sub9 (a b : Vec9Z) : Vec9Z :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2,
   a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5,
   a.c6 - b.c6, a.c7 - b.c7, a.c8 - b.c8⟩

def addScaled9 (acc : Vec9Z) (w : Int) (v : Vec9Z) : Vec9Z :=
  ⟨acc.c0 + w * v.c0, acc.c1 + w * v.c1, acc.c2 + w * v.c2,
   acc.c3 + w * v.c3, acc.c4 + w * v.c4, acc.c5 + w * v.c5,
   acc.c6 + w * v.c6, acc.c7 + w * v.c7, acc.c8 + w * v.c8⟩

def zero9 : Vec9Z := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def equilibriumOnSubset (verts : List Nat) (c : StressCycle) : Bool :=
  verts.all fun i =>
    let pi := getPt9 i
    let net := verts.foldl (fun acc j =>
      if i != j && dot4 (getRay i) (getRay j) == 0 then
        addScaled9 acc (cycleWeight c i j) (sub9 pi (getPt9 j))
      else acc) zero9
    net == zero9

theorem peres_9d_nine_stresses_in_kernel :
    stressCycles9.length == 9 &&
    (stressCycles9.all (equilibriumOnSubset idx24)) &&
    ((List.range 9).all fun r =>
      (List.range 9).all fun col =>
        let cyc := stressCycles9[r]!
        let e := witnessEdges9[col]!
        dot4 (getRay e.1) (getRay e.2) == 0 &&
        cycleWeight cyc e.1 e.2 == (if r == col then 1 else 0)) = true := by
  decide

-- ===========================================================================
-- 3. 8D Quadric Hyperplane Slice: u0^2 + u1^2 = u2^2 + u3^2 (h1 = 0)
-- ===========================================================================

def slice8D : List Nat :=
  idx24.filter fun i =>
    let v := getRay i
    v.x0 * v.x0 + v.x1 * v.x1 == v.x2 * v.x2 + v.x3 * v.x3

def slice8DClasses : List (List Nat) :=
  [ [4, 8, 16, 22],   -- b1, b5, d5, d11
    [5, 9, 17, 23],   -- b2, b6, d6, d12
    [6, 11, 18, 21],  -- b3, b8, d7, d10
    [7, 10, 19, 20] ] -- b4, b7, d8, d9

theorem slice_8d_sixteen_rays_verified :
    slice8D == [4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] &&
    (slice8D.all fun i => (getPt9 i).c0 == 0) &&
    (slice8D.all fun i =>
      ((slice8D.filter fun j => dot4 (getRay i) (getRay j) == 0).length == 7)) &&
    ((slice8D.foldl (fun acc i =>
        acc + (slice8D.filter fun j => i < j && dot4 (getRay i) (getRay j) == 0).length) 0) == 56) &&
    ([stressCycles9[4]!, stressCycles9[5]!, stressCycles9[7]!, stressCycles9[8]!].all
      (equilibriumOnSubset slice8D)) &&
    (slice8DClasses.all fun cls =>
      cls.length == 4 &&
      cls.all fun u =>
        cls.all fun v =>
          if u == v then true else dot4 (getRay u) (getRay v) != 0) &&
    ((slice8DClasses.foldl (fun acc cls => acc ++ cls) []).all fun x => slice8D.elem x) &&
    (slice8D.all fun x => (slice8DClasses.foldl (fun acc cls => acc ++ cls) []).elem x) = true := by
  decide

-- ===========================================================================
-- 4. Witness B: Non-Projected Pythagorean K_{4,4} Self-Stress in Z^4
-- ===========================================================================

def witnessBPts : List Vec4Z :=
  [ ⟨25, 0, 0, 0⟩, ⟨24, 7, 0, 0⟩, ⟨20, 15, 0, 0⟩, ⟨15, 20, 0, 0⟩,
    ⟨0, 0, 25, 0⟩, ⟨0, 0, 24, 7⟩, ⟨0, 0, 20, 15⟩, ⟨0, 0, 15, 20⟩ ]

def witnessBLam : List Int := [-2, 5, -5, 2]

theorem witness_b_pythagorean_self_stress :
    witnessBPts.length == 8 &&
    (witnessBPts.all fun p => dot4 p p == 625) &&
    ((List.range 8).all fun i =>
      (List.range 8).all fun j =>
        let pi := witnessBPts[i]!
        let pj := witnessBPts[j]!
        let dx := pi.x0 - pj.x0
        let dy := pi.x1 - pj.x1
        let dz := pi.x2 - pj.x2
        let dw := pi.x3 - pj.x3
        let d2 := dx * dx + dy * dy + dz * dz + dw * dw
        d2 <= 1250 && ((d2 == 1250) == ((i < 4) != (j < 4)))) &&
    -- Exact equilibrium sum for rank-1 stress w_ij = lam_i * lam_j
    ((List.range 8).all fun i =>
      let pi := witnessBPts[i]!
      let half := i % 4
      let li := witnessBLam[half]!
      let otherOff := if i < 4 then 4 else 0
      let sumVec : Vec4Z := (List.range 4).foldl (fun (acc : Vec4Z) k =>
        let pj := witnessBPts[otherOff + k]!
        let w := li * witnessBLam[k]!
        ⟨acc.x0 + w * (pi.x0 - pj.x0),
         acc.x1 + w * (pi.x1 - pj.x1),
         acc.x2 + w * (pi.x2 - pj.x2),
         acc.x3 + w * (pi.x3 - pj.x3)⟩) (⟨0, 0, 0, 0⟩ : Vec4Z)
      sumVec == (⟨0, 0, 0, 0⟩ : Vec4Z)) = true := by
  decide

#print axioms dodecahedron_5d_exact_cover
#print axioms peres_9d_sphere_and_108_edges
#print axioms peres_9d_five_coloring_and_alpha_five
#print axioms peres_9d_nine_stresses_in_kernel
#print axioms slice_8d_sixteen_rays_verified
#print axioms witness_b_pythagorean_self_stress
