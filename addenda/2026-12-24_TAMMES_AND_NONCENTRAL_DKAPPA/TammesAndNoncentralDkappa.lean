/-
  TammesAndNoncentralDkappa.lean
  Standalone zero-Mathlib Lean 4.37.1 kernel proof (0 sorry, 0 native_decide).

  Addendum 2026-12-24 alongside BorsukProjectorSeparation.lean (frozen) and
  2026-12-23_KOLMOGOROV_PERES24 (frozen):

  Part I — Exact Tammes packing certificates:
    1. d6_projective_tammes_one_fifth:
         Six dodecahedral axes D_6 in Z[phi] are equiangular at cos^2 = 1/5,
         and the 12 icosahedral vertices +-D_6 satisfy the spherical 1/5 bound.
    2. peres24_r4_projective_tammes_half:
         All 24 Peres rays in Z^4 satisfy 2*(u.v)^2 <= ||u||^2 * ||v||^2 (tight).
    3. peres24_g9_packing_one_ninth:
         All 24 Peres projectors in (Z^9, G_9) have ||z||_G9^2 = 12 and
         <z_i, z_j>_G9 in {-4, 0, 4} for i != j, yielding both spherical
         <z_i, z_j> <= 4 and projective 9*<z_i, z_j>^2 <= 144 (1/9, tight).

  Part II — Universal non-central Y_{D_kappa, c} theorems (all rational kappa >= 1):
    4. noncentral_dkappa_k4_forces_c_zero:
         Any 4 pairwise orthogonal nonzero vectors on Y_{D_kappa, c} force c = 0.
    5. noncentral_dkappa_k3_threshold:
         Any 3 pairwise orthogonal nonzero vectors on Y_{D_kappa, c} force |c| <= kappa/3.
    6. noncentral_dkappa_k2_threshold_and_witness (+ noncentral_dkappa_k2_witness):
         Any 2 orthogonal nonzero vectors on Y_{D_kappa, c} force |c| <= (kappa+1)/2,
         with explicit orthogonal family u = (X, X, Y, Y), v = (X, -X, -Y, Y).
    7. cube_cones_cover_z3 & noncentral_dkappa_six_cube_cones_cover_gap:
         For all kappa > 1 and |c| > (kappa + 3)/4, the 6 cube face cones on
         (u2, u3, u4) achieve the exact uniform gap (4|c| - kappa - 3)/(3(kappa - 1)),
         proving b(Y_{D_kappa, c}) <= 6.
    8. tetrahedron_4cone_counterexample_above_k3_over_4:
         Exact integer refutation showing the 4 tetrahedral Voronoi cones do NOT
         eliminate orthogonal pairs above (kappa + 3)/4: at kappa = 325/19 and
         c = 100/19 > 191/38 = (kappa+3)/4, u = (5, -3, 3, 3) and v = (3, 5, 0, 0)
         both lie on Y_{D_kappa, c} and inside cone C_0, yet u . v = 0.
    9. tetra_cones_cover_z3 & noncentral_dkappa_four_tetra_cones_cover_gap:
         For all kappa > 1 and |c| >= (3*kappa + 5)/8, the 4 tetrahedral Voronoi
         cones achieve the exact uniform gap 1/72 (via 676 > 675), proving
         b(Y_{D_kappa, c}) <= 4.
-/

-- ===========================================================================
-- Section 0: Basic integer helpers
-- ===========================================================================

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem le_of_sq_le_sq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have h1 : 0 < x - y := by omega
    have h2 : 0 < x + y := by omega
    have h3 : 0 < (x - y) * (x + y) := Int.mul_pos h1 h2
    have hid : (x - y) * (x + y) = x * x - y * y := by grind
    omega

private theorem mul_le_cancel_left_pos {k x y : Int} (hk : 0 < k) (h : k * x ≤ k * y) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : 0 < x - y := by omega
    have hp : 0 < k * (x - y) := Int.mul_pos hk hlt
    have hid : k * (x - y) = k * x - k * y := by grind
    omega

private theorem pos_of_mul_pos_left {k x : Int} (hk : 0 < k) (h : 0 < k * x) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · have hle : x ≤ 0 := by omega
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ k) hle
    omega

-- ===========================================================================
-- Section 1: Exact Tammes packing certificates (D_6 in Z[phi], Peres-24)
-- ===========================================================================

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Inhabited

def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def ZPhi.neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def ZPhi.scale (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.a, k * x.b⟩

/-- Exact sign test for a + b*phi <= 0 in Z[phi] using 2*phi = 1 + sqrt(5). -/
def ZPhi.nonpos (x : ZPhi) : Bool :=
  let s := 2 * x.a + x.b
  if x.b == 0 then decide (x.a ≤ 0)
  else if decide (0 < x.b) then decide (s ≤ 0) && decide (5 * x.b * x.b ≤ s * s)
  else decide (s ≤ 0) || decide (s * s ≤ 5 * x.b * x.b)

structure Vec3Phi where
  x : ZPhi
  y : ZPhi
  z : ZPhi
  deriving DecidableEq, Inhabited

def Vec3Phi.neg (v : Vec3Phi) : Vec3Phi := ⟨v.x.neg, v.y.neg, v.z.neg⟩

def Vec3Phi.dot (u v : Vec3Phi) : ZPhi :=
  (u.x.mul v.x).add ((u.y.mul v.y).add (u.z.mul v.z))

def z0 : ZPhi := ⟨0, 0⟩
def z1 : ZPhi := ⟨1, 0⟩
def zm1 : ZPhi := ⟨-1, 0⟩
def zphi : ZPhi := ⟨0, 1⟩
def zmphi : ZPhi := ⟨0, -1⟩

def d6Axes : List Vec3Phi := [
  ⟨z0, zphi, z1⟩,
  ⟨z0, zphi, zm1⟩,
  ⟨z1, z0, zphi⟩,
  ⟨zm1, z0, zphi⟩,
  ⟨zphi, z1, z0⟩,
  ⟨zphi, zm1, z0⟩
]

def ico12Verts : List Vec3Phi :=
  d6Axes ++ d6Axes.map Vec3Phi.neg

def checkAllPairs {α : Type} (xs : List α) (f : α → α → Bool) : Bool :=
  let rec go : List α → Bool
    | [] => true
    | x :: rest => rest.all (fun y => f x y) && go rest
  go xs

def checkD6Equiangular : Bool :=
  d6Axes.all (fun u => u.dot u == ⟨2, 1⟩) &&
  checkAllPairs d6Axes (fun u v =>
    let nu := u.dot u
    let nv := v.dot v
    let d := u.dot v
    ZPhi.scale 5 (d.mul d) == nu.mul nv)

def checkIco12SphericalTammes : Bool :=
  ico12Verts.all (fun u => u.dot u == ⟨2, 1⟩) &&
  checkAllPairs ico12Verts (fun u v =>
    let nu := u.dot u
    let nv := v.dot v
    let d := u.dot v
    d.nonpos || ZPhi.scale 5 (d.mul d) == nu.mul nv)

theorem d6_projective_tammes_one_fifth :
    checkD6Equiangular = true ∧ checkIco12SphericalTammes = true := by
  constructor <;> decide

-- Peres-24 rays in Z^4 and projectors in (Z^9, G_9)

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Inhabited

def dot4 (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def norm2_4 (u : Vec4) : Int := dot4 u u

structure Vec9 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  deriving DecidableEq, Inhabited

def dotG9 (u v : Vec9) : Int :=
  u.c0 * v.c0 + u.c1 * v.c1 + u.c2 * v.c2 +
  2 * (u.c3 * v.c3 + u.c4 * v.c4 + u.c5 * v.c5 +
       u.c6 * v.c6 + u.c7 * v.c7 + u.c8 * v.c8)

def peresRays : List Vec4 := [
  ⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩,
  ⟨1,1,1,1⟩, ⟨1,1,-1,-1⟩, ⟨1,-1,1,-1⟩, ⟨1,-1,-1,1⟩,
  ⟨1,1,1,-1⟩, ⟨1,1,-1,1⟩, ⟨1,-1,1,1⟩, ⟨1,-1,-1,-1⟩,
  ⟨1,1,0,0⟩, ⟨1,-1,0,0⟩, ⟨0,0,1,1⟩, ⟨0,0,1,-1⟩,
  ⟨1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨0,1,0,1⟩, ⟨0,1,0,-1⟩,
  ⟨1,0,0,1⟩, ⟨1,0,0,-1⟩, ⟨0,1,1,0⟩, ⟨0,1,-1,0⟩
]

def scale4 (n : Int) : Int :=
  if n == 1 then 4 else if n == 2 then 2 else 1

def halfEven (x : Int) : Int :=
  if x == 4 then 2 else if x == -4 then -2 else 0

def rayToZ9 (v : Vec4) : Vec9 :=
  let s := scale4 (norm2_4 v)
  let q00 := s * v.x0 * v.x0 - 1
  let q11 := s * v.x1 * v.x1 - 1
  let q22 := s * v.x2 * v.x2 - 1
  let q33 := s * v.x3 * v.x3 - 1
  ⟨halfEven (q00 + q11 - q22 - q33),
   halfEven (q00 - q11 + q22 - q33),
   halfEven (q00 - q11 - q22 + q33),
   s * v.x0 * v.x1, s * v.x0 * v.x2, s * v.x0 * v.x3,
   s * v.x1 * v.x2, s * v.x1 * v.x3, s * v.x2 * v.x3⟩

/-- Verify rayToZ9 halves match 2*h_i = Walsh diagonal sums for every Peres ray. -/
def checkRayToZ9Exact : Bool :=
  peresRays.all fun v =>
    let n := norm2_4 v
    let s := scale4 n
    let z := rayToZ9 v
    let q00 := s * v.x0 * v.x0 - 1
    let q11 := s * v.x1 * v.x1 - 1
    let q22 := s * v.x2 * v.x2 - 1
    let q33 := s * v.x3 * v.x3 - 1
    s * n == 4 &&
    2 * z.c0 == q00 + q11 - q22 - q33 &&
    2 * z.c1 == q00 - q11 + q22 - q33 &&
    2 * z.c2 == q00 - q11 - q22 + q33

def checkPeresR4Half : Bool :=
  peresRays.length == 24 &&
  peresRays.all (fun u =>
    let nu := norm2_4 u
    nu == 1 || nu == 2 || nu == 4) &&
  checkAllPairs peresRays (fun u v =>
    let d := dot4 u v
    decide (2 * d * d ≤ norm2_4 u * norm2_4 v)) &&
  (let u : Vec4 := ⟨1,0,0,0⟩; let v : Vec4 := ⟨1,1,0,0⟩
   2 * dot4 u v * dot4 u v == norm2_4 u * norm2_4 v)

theorem peres24_r4_projective_tammes_half : checkPeresR4Half = true := by
  decide

def peresZ9 : List Vec9 := peresRays.map rayToZ9

def checkPeresG9Packing : Bool :=
  checkRayToZ9Exact &&
  peresZ9.length == 24 &&
  peresZ9.all (fun z => dotG9 z z == 12) &&
  checkAllPairs peresZ9 (fun zi zj =>
    let g := dotG9 zi zj
    (g == -4 || g == 0 || g == 4) && decide (g ≤ 4) && decide (9 * g * g ≤ 144)) &&
  (dotG9 (rayToZ9 ⟨1,0,0,0⟩) (rayToZ9 ⟨1,1,0,0⟩) == 4) &&
  (dotG9 (rayToZ9 ⟨1,0,0,0⟩) (rayToZ9 ⟨0,1,0,0⟩) == -4)

theorem peres24_g9_packing_one_ninth : checkPeresG9Packing = true := by
  decide

-- ===========================================================================
-- Section 2: Universal Bessel coordinate inequalities for orthogonal sets in Z^4
-- ===========================================================================

private theorem norm2_lin2 (a b c : Int) (e u v : Vec4) :
    let r0 := a * e.x0 - b * u.x0 - c * v.x0
    let r1 := a * e.x1 - b * u.x1 - c * v.x1
    let r2 := a * e.x2 - b * u.x2 - c * v.x2
    let r3 := a * e.x3 - b * u.x3 - c * v.x3
    r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 =
      a * a * norm2_4 e + b * b * norm2_4 u + c * c * norm2_4 v
      - 2 * a * b * dot4 e u - 2 * a * c * dot4 e v + 2 * b * c * dot4 u v := by
  dsimp only
  unfold norm2_4 dot4
  grind

private theorem norm2_lin3 (a b c d : Int) (e u v w : Vec4) :
    let r0 := a * e.x0 - b * u.x0 - c * v.x0 - d * w.x0
    let r1 := a * e.x1 - b * u.x1 - c * v.x1 - d * w.x1
    let r2 := a * e.x2 - b * u.x2 - c * v.x2 - d * w.x2
    let r3 := a * e.x3 - b * u.x3 - c * v.x3 - d * w.x3
    r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 =
      a * a * norm2_4 e + b * b * norm2_4 u + c * c * norm2_4 v + d * d * norm2_4 w
      - 2 * a * b * dot4 e u - 2 * a * c * dot4 e v - 2 * a * d * dot4 e w
      + 2 * b * c * dot4 u v + 2 * b * d * dot4 u w + 2 * c * d * dot4 v w := by
  dsimp only
  unfold norm2_4 dot4
  grind

private theorem norm2_lin4 (a c1 c2 c3 c4 : Int) (e u1 u2 u3 u4 : Vec4) :
    let r0 := a * e.x0 - c1 * u1.x0 - c2 * u2.x0 - c3 * u3.x0 - c4 * u4.x0
    let r1 := a * e.x1 - c1 * u1.x1 - c2 * u2.x1 - c3 * u3.x1 - c4 * u4.x1
    let r2 := a * e.x2 - c1 * u1.x2 - c2 * u2.x2 - c3 * u3.x2 - c4 * u4.x2
    let r3 := a * e.x3 - c1 * u1.x3 - c2 * u2.x3 - c3 * u3.x3 - c4 * u4.x3
    r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 =
      a * a * norm2_4 e + c1 * c1 * norm2_4 u1 + c2 * c2 * norm2_4 u2 +
      c3 * c3 * norm2_4 u3 + c4 * c4 * norm2_4 u4
      - 2 * a * c1 * dot4 e u1 - 2 * a * c2 * dot4 e u2
      - 2 * a * c3 * dot4 e u3 - 2 * a * c4 * dot4 e u4
      + 2 * c1 * c2 * dot4 u1 u2 + 2 * c1 * c3 * dot4 u1 u3 + 2 * c1 * c4 * dot4 u1 u4
      + 2 * c2 * c3 * dot4 u2 u3 + 2 * c2 * c4 * dot4 u2 u4 + 2 * c3 * c4 * dot4 u3 u4 := by
  dsimp only
  unfold norm2_4 dot4
  grind

/-- Generic 2-vector Bessel inequality on any target vector e in Z^4. -/
private theorem bessel2_vec (e u v : Vec4)
    (huv : dot4 u v = 0) (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v) :
    dot4 e u * dot4 e u * norm2_4 v + dot4 e v * dot4 e v * norm2_4 u ≤
      norm2_4 e * norm2_4 u * norm2_4 v := by
  let nu := norm2_4 u; let nv := norm2_4 v
  let du := dot4 e u; let dv := dot4 e v
  let N := nu * nv; let cu := du * nv; let cv := dv * nu
  have hlin := norm2_lin2 N cu cv e u v
  have hr : 0 ≤ (N * e.x0 - cu * u.x0 - cv * v.x0) * (N * e.x0 - cu * u.x0 - cv * v.x0) +
                (N * e.x1 - cu * u.x1 - cv * v.x1) * (N * e.x1 - cu * u.x1 - cv * v.x1) +
                (N * e.x2 - cu * u.x2 - cv * v.x2) * (N * e.x2 - cu * u.x2 - cv * v.x2) +
                (N * e.x3 - cu * u.x3 - cv * v.x3) * (N * e.x3 - cu * u.x3 - cv * v.x3) := by
    have h0 := sq_nonneg (N * e.x0 - cu * u.x0 - cv * v.x0)
    have h1 := sq_nonneg (N * e.x1 - cu * u.x1 - cv * v.x1)
    have h2 := sq_nonneg (N * e.x2 - cu * u.x2 - cv * v.x2)
    have h3 := sq_nonneg (N * e.x3 - cu * u.x3 - cv * v.x3)
    omega
  rw [huv] at hlin
  have hid :
      N * N * norm2_4 e + cu * cu * norm2_4 u + cv * cv * norm2_4 v
      - 2 * N * cu * dot4 e u - 2 * N * cv * dot4 e v + 2 * cu * cv * 0 =
      N * (norm2_4 e * nu * nv - (du * du * nv + dv * dv * nu)) := by
    change N * N * norm2_4 e + cu * cu * nu + cv * cv * nv - 2 * N * cu * du - 2 * N * cv * dv + 2 * cu * cv * 0 =
      N * (norm2_4 e * nu * nv - (du * du * nv + dv * dv * nu))
    dsimp only [N, cu, cv]
    grind
  have hNpos : 0 < N := Int.mul_pos hu hv
  have hprod : N * 0 ≤ N * (norm2_4 e * nu * nv - (du * du * nv + dv * dv * nu)) := by
    rw [Int.mul_zero, ← hid, ← hlin]; exact hr
  have hsub := mul_le_cancel_left_pos hNpos hprod
  dsimp only [nu, nv, du, dv] at hsub
  omega

/-- Generic 3-vector Bessel inequality on any target vector e in Z^4. -/
private theorem bessel3_vec (e u v w : Vec4)
    (huv : dot4 u v = 0) (huw : dot4 u w = 0) (hvw : dot4 v w = 0)
    (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v) (hw : 0 < norm2_4 w) :
    dot4 e u * dot4 e u * norm2_4 v * norm2_4 w +
    dot4 e v * dot4 e v * norm2_4 u * norm2_4 w +
    dot4 e w * dot4 e w * norm2_4 u * norm2_4 v ≤
      norm2_4 e * norm2_4 u * norm2_4 v * norm2_4 w := by
  let nu := norm2_4 u; let nv := norm2_4 v; let nw := norm2_4 w
  let du := dot4 e u; let dv := dot4 e v; let dw := dot4 e w
  let N := nu * nv * nw
  let cu := du * nv * nw; let cv := dv * nu * nw; let cw := dw * nu * nv
  have hlin := norm2_lin3 N cu cv cw e u v w
  have hr : 0 ≤ (N * e.x0 - cu * u.x0 - cv * v.x0 - cw * w.x0) * (N * e.x0 - cu * u.x0 - cv * v.x0 - cw * w.x0) +
                (N * e.x1 - cu * u.x1 - cv * v.x1 - cw * w.x1) * (N * e.x1 - cu * u.x1 - cv * v.x1 - cw * w.x1) +
                (N * e.x2 - cu * u.x2 - cv * v.x2 - cw * w.x2) * (N * e.x2 - cu * u.x2 - cv * v.x2 - cw * w.x2) +
                (N * e.x3 - cu * u.x3 - cv * v.x3 - cw * w.x3) * (N * e.x3 - cu * u.x3 - cv * v.x3 - cw * w.x3) := by
    have h0 := sq_nonneg (N * e.x0 - cu * u.x0 - cv * v.x0 - cw * w.x0)
    have h1 := sq_nonneg (N * e.x1 - cu * u.x1 - cv * v.x1 - cw * w.x1)
    have h2 := sq_nonneg (N * e.x2 - cu * u.x2 - cv * v.x2 - cw * w.x2)
    have h3 := sq_nonneg (N * e.x3 - cu * u.x3 - cv * v.x3 - cw * w.x3)
    omega
  rw [huv, huw, hvw] at hlin
  have hid :
      N * N * norm2_4 e + cu * cu * norm2_4 u + cv * cv * norm2_4 v + cw * cw * norm2_4 w
      - 2 * N * cu * dot4 e u - 2 * N * cv * dot4 e v - 2 * N * cw * dot4 e w
      + 2 * cu * cv * 0 + 2 * cu * cw * 0 + 2 * cv * cw * 0 =
      N * (norm2_4 e * nu * nv * nw - (du * du * nv * nw + dv * dv * nu * nw + dw * dw * nu * nv)) := by
    change N * N * norm2_4 e + cu * cu * nu + cv * cv * nv + cw * cw * nw
      - 2 * N * cu * du - 2 * N * cv * dv - 2 * N * cw * dw
      + 2 * cu * cv * 0 + 2 * cu * cw * 0 + 2 * cv * cw * 0 =
      N * (norm2_4 e * nu * nv * nw - (du * du * nv * nw + dv * dv * nu * nw + dw * dw * nu * nv))
    dsimp only [N, cu, cv, cw]
    grind
  have hNpos : 0 < N := Int.mul_pos (Int.mul_pos hu hv) hw
  have hprod : N * 0 ≤ N * (norm2_4 e * nu * nv * nw - (du * du * nv * nw + dv * dv * nu * nw + dw * dw * nu * nv)) := by
    rw [Int.mul_zero, ← hid, ← hlin]; exact hr
  have hsub := mul_le_cancel_left_pos hNpos hprod
  dsimp only [nu, nv, nw, du, dv, dw] at hsub
  omega

/-- Generic 4-vector Bessel inequality on any target vector e in Z^4. -/
private theorem bessel4_vec (e u1 u2 u3 u4 : Vec4)
    (h12 : dot4 u1 u2 = 0) (h13 : dot4 u1 u3 = 0) (h14 : dot4 u1 u4 = 0)
    (h23 : dot4 u2 u3 = 0) (h24 : dot4 u2 u4 = 0) (h34 : dot4 u3 u4 = 0)
    (hn1 : 0 < norm2_4 u1) (hn2 : 0 < norm2_4 u2) (hn3 : 0 < norm2_4 u3) (hn4 : 0 < norm2_4 u4) :
    dot4 e u1 * dot4 e u1 * norm2_4 u2 * norm2_4 u3 * norm2_4 u4 +
    dot4 e u2 * dot4 e u2 * norm2_4 u1 * norm2_4 u3 * norm2_4 u4 +
    dot4 e u3 * dot4 e u3 * norm2_4 u1 * norm2_4 u2 * norm2_4 u4 +
    dot4 e u4 * dot4 e u4 * norm2_4 u1 * norm2_4 u2 * norm2_4 u3 ≤
      norm2_4 e * norm2_4 u1 * norm2_4 u2 * norm2_4 u3 * norm2_4 u4 := by
  let n1 := norm2_4 u1; let n2 := norm2_4 u2; let n3 := norm2_4 u3; let n4 := norm2_4 u4
  let d1 := dot4 e u1; let d2 := dot4 e u2; let d3 := dot4 e u3; let d4 := dot4 e u4
  let N := n1 * n2 * n3 * n4
  let c1 := d1 * n2 * n3 * n4; let c2 := d2 * n1 * n3 * n4
  let c3 := d3 * n1 * n2 * n4; let c4 := d4 * n1 * n2 * n3
  have hlin := norm2_lin4 N c1 c2 c3 c4 e u1 u2 u3 u4
  have hr : 0 ≤ (N * e.x0 - c1 * u1.x0 - c2 * u2.x0 - c3 * u3.x0 - c4 * u4.x0) * (N * e.x0 - c1 * u1.x0 - c2 * u2.x0 - c3 * u3.x0 - c4 * u4.x0) +
                (N * e.x1 - c1 * u1.x1 - c2 * u2.x1 - c3 * u3.x1 - c4 * u4.x1) * (N * e.x1 - c1 * u1.x1 - c2 * u2.x1 - c3 * u3.x1 - c4 * u4.x1) +
                (N * e.x2 - c1 * u1.x2 - c2 * u2.x2 - c3 * u3.x2 - c4 * u4.x2) * (N * e.x2 - c1 * u1.x2 - c2 * u2.x2 - c3 * u3.x2 - c4 * u4.x2) +
                (N * e.x3 - c1 * u1.x3 - c2 * u2.x3 - c3 * u3.x3 - c4 * u4.x3) * (N * e.x3 - c1 * u1.x3 - c2 * u2.x3 - c3 * u3.x3 - c4 * u4.x3) := by
    have h0 := sq_nonneg (N * e.x0 - c1 * u1.x0 - c2 * u2.x0 - c3 * u3.x0 - c4 * u4.x0)
    have h1 := sq_nonneg (N * e.x1 - c1 * u1.x1 - c2 * u2.x1 - c3 * u3.x1 - c4 * u4.x1)
    have h2 := sq_nonneg (N * e.x2 - c1 * u1.x2 - c2 * u2.x2 - c3 * u3.x2 - c4 * u4.x2)
    have h3 := sq_nonneg (N * e.x3 - c1 * u1.x3 - c2 * u2.x3 - c3 * u3.x3 - c4 * u4.x3)
    omega
  rw [h12, h13, h14, h23, h24, h34] at hlin
  have hid :
      N * N * norm2_4 e + c1 * c1 * norm2_4 u1 + c2 * c2 * norm2_4 u2 +
      c3 * c3 * norm2_4 u3 + c4 * c4 * norm2_4 u4
      - 2 * N * c1 * dot4 e u1 - 2 * N * c2 * dot4 e u2
      - 2 * N * c3 * dot4 e u3 - 2 * N * c4 * dot4 e u4
      + 2 * c1 * c2 * 0 + 2 * c1 * c3 * 0 + 2 * c1 * c4 * 0
      + 2 * c2 * c3 * 0 + 2 * c2 * c4 * 0 + 2 * c3 * c4 * 0 =
      N * (norm2_4 e * n1 * n2 * n3 * n4 -
           (d1 * d1 * n2 * n3 * n4 + d2 * d2 * n1 * n3 * n4 +
            d3 * d3 * n1 * n2 * n4 + d4 * d4 * n1 * n2 * n3)) := by
    change N * N * norm2_4 e + c1 * c1 * n1 + c2 * c2 * n2 + c3 * c3 * n3 + c4 * c4 * n4
      - 2 * N * c1 * d1 - 2 * N * c2 * d2 - 2 * N * c3 * d3 - 2 * N * c4 * d4
      + 2 * c1 * c2 * 0 + 2 * c1 * c3 * 0 + 2 * c1 * c4 * 0
      + 2 * c2 * c3 * 0 + 2 * c2 * c4 * 0 + 2 * c3 * c4 * 0 =
      N * (norm2_4 e * n1 * n2 * n3 * n4 -
           (d1 * d1 * n2 * n3 * n4 + d2 * d2 * n1 * n3 * n4 +
            d3 * d3 * n1 * n2 * n4 + d4 * d4 * n1 * n2 * n3))
    dsimp only [N, c1, c2, c3, c4]
    grind
  have hNpos : 0 < N := Int.mul_pos (Int.mul_pos (Int.mul_pos hn1 hn2) hn3) hn4
  have hprod : N * 0 ≤ N * (norm2_4 e * n1 * n2 * n3 * n4 -
                            (d1 * d1 * n2 * n3 * n4 + d2 * d2 * n1 * n3 * n4 +
                             d3 * d3 * n1 * n2 * n4 + d4 * d4 * n1 * n2 * n3)) := by
    rw [Int.mul_zero, ← hid, ← hlin]; exact hr
  have hsub := mul_le_cancel_left_pos hNpos hprod
  dsimp only [n1, n2, n3, n4, d1, d2, d3, d4] at hsub
  omega

-- ===========================================================================
-- Section 3: Non-central Y_{D_kappa, c} orthogonal thresholds (K_4, K_3, K_2)
-- ===========================================================================

/-- Slice equation for Y_{D_{p/q}, a/b}: b*(p*x0^2 + q*x1^2 - q*x2^2 - p*x3^2) = a*q*||u||^2. -/
def onSlice (p q a b : Int) (u : Vec4) : Prop :=
  b * (p * u.x0 * u.x0 + q * u.x1 * u.x1 - q * u.x2 * u.x2 - p * u.x3 * u.x3) =
    a * q * norm2_4 u

private theorem dot4_e0 (u : Vec4) : dot4 ⟨1,0,0,0⟩ u = u.x0 := by unfold dot4; dsimp only; omega
private theorem dot4_e1 (u : Vec4) : dot4 ⟨0,1,0,0⟩ u = u.x1 := by unfold dot4; dsimp only; omega
private theorem dot4_e2 (u : Vec4) : dot4 ⟨0,0,1,0⟩ u = u.x2 := by unfold dot4; dsimp only; omega
private theorem dot4_e3 (u : Vec4) : dot4 ⟨0,0,0,1⟩ u = u.x3 := by unfold dot4; dsimp only; omega
private theorem norm2_e0 : norm2_4 ⟨1,0,0,0⟩ = 1 := by decide
private theorem norm2_e1 : norm2_4 ⟨0,1,0,0⟩ = 1 := by decide
private theorem norm2_e2 : norm2_4 ⟨0,0,1,0⟩ = 1 := by decide
private theorem norm2_e3 : norm2_4 ⟨0,0,0,1⟩ = 1 := by decide

private theorem comm4qNa (q N a : Int) : (4 * q * N) * a = 4 * a * q * N := by grind

private theorem k3_up_id (p q N S0 S1 S2 S3 : Int)
    (hsum : (N - S0) + (N - S1) + (N - S2) + (N - S3) = N) :
    p * N - (p * S0 + q * S1 - q * S2 - p * S3) =
      2 * p * (N - S0) + (p + q) * (N - S1) + (p - q) * (N - S2) := by grind

private theorem k3_lo_id (p q N S0 S1 S2 S3 : Int)
    (hsum : (N - S0) + (N - S1) + (N - S2) + (N - S3) = N) :
    p * N + (p * S0 + q * S1 - q * S2 - p * S3) =
      (p - q) * (N - S1) + (p + q) * (N - S2) + 2 * p * (N - S3) := by grind

theorem noncentral_dkappa_k4_forces_c_zero (p q a b : Int)
    (hq : 0 < q) (hb : 0 < b)
    (u1 u2 u3 u4 : Vec4)
    (h12 : dot4 u1 u2 = 0) (h13 : dot4 u1 u3 = 0) (h14 : dot4 u1 u4 = 0)
    (h23 : dot4 u2 u3 = 0) (h24 : dot4 u2 u4 = 0) (h34 : dot4 u3 u4 = 0)
    (hn1 : 0 < norm2_4 u1) (hn2 : 0 < norm2_4 u2) (hn3 : 0 < norm2_4 u3) (hn4 : 0 < norm2_4 u4)
    (hs1 : onSlice p q a b u1) (hs2 : onSlice p q a b u2)
    (hs3 : onSlice p q a b u3) (hs4 : onSlice p q a b u4) :
    a = 0 := by
  have hb0 := bessel4_vec ⟨1,0,0,0⟩ u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 hn1 hn2 hn3 hn4
  have hb1 := bessel4_vec ⟨0,1,0,0⟩ u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 hn1 hn2 hn3 hn4
  have hb2 := bessel4_vec ⟨0,0,1,0⟩ u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 hn1 hn2 hn3 hn4
  have hb3 := bessel4_vec ⟨0,0,0,1⟩ u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 hn1 hn2 hn3 hn4
  simp only [dot4_e0, dot4_e1, dot4_e2, dot4_e3, norm2_e0, norm2_e1, norm2_e2, norm2_e3, Int.one_mul] at hb0 hb1 hb2 hb3
  unfold onSlice at hs1 hs2 hs3 hs4
  have h1def : norm2_4 u1 = u1.x0*u1.x0 + u1.x1*u1.x1 + u1.x2*u1.x2 + u1.x3*u1.x3 := rfl
  have h2def : norm2_4 u2 = u2.x0*u2.x0 + u2.x1*u2.x1 + u2.x2*u2.x2 + u2.x3*u2.x3 := rfl
  have h3def : norm2_4 u3 = u3.x0*u3.x0 + u3.x1*u3.x1 + u3.x2*u3.x2 + u3.x3*u3.x3 := rfl
  have h4def : norm2_4 u4 = u4.x0*u4.x0 + u4.x1*u4.x1 + u4.x2*u4.x2 + u4.x3*u4.x3 := rfl
  generalize hn1e : norm2_4 u1 = n1 at hb0 hb1 hb2 hb3 hn1 hs1 h1def
  generalize hn2e : norm2_4 u2 = n2 at hb0 hb1 hb2 hb3 hn2 hs2 h2def
  generalize hn3e : norm2_4 u3 = n3 at hb0 hb1 hb2 hb3 hn3 hs3 h3def
  generalize hn4e : norm2_4 u4 = n4 at hb0 hb1 hb2 hb3 hn4 hs4 h4def
  let N := n1 * n2 * n3 * n4
  let S0 := u1.x0*u1.x0*n2*n3*n4 + u2.x0*u2.x0*n1*n3*n4 + u3.x0*u3.x0*n1*n2*n4 + u4.x0*u4.x0*n1*n2*n3
  let S1 := u1.x1*u1.x1*n2*n3*n4 + u2.x1*u2.x1*n1*n3*n4 + u3.x1*u3.x1*n1*n2*n4 + u4.x1*u4.x1*n1*n2*n3
  let S2 := u1.x2*u1.x2*n2*n3*n4 + u2.x2*u2.x2*n1*n3*n4 + u3.x2*u3.x2*n1*n2*n4 + u4.x2*u4.x2*n1*n2*n3
  let S3 := u1.x3*u1.x3*n2*n3*n4 + u2.x3*u2.x3*n1*n3*n4 + u3.x3*u3.x3*n1*n2*n4 + u4.x3*u4.x3*n1*n2*n3
  have hsum : S0 + S1 + S2 + S3 = 4 * N := by
    have hg : S0 + S1 + S2 + S3 =
        (u1.x0*u1.x0 + u1.x1*u1.x1 + u1.x2*u1.x2 + u1.x3*u1.x3) * (n2 * n3 * n4) +
        (u2.x0*u2.x0 + u2.x1*u2.x1 + u2.x2*u2.x2 + u2.x3*u2.x3) * (n1 * n3 * n4) +
        (u3.x0*u3.x0 + u3.x1*u3.x1 + u3.x2*u3.x2 + u3.x3*u3.x3) * (n1 * n2 * n4) +
        (u4.x0*u4.x0 + u4.x1*u4.x1 + u4.x2*u4.x2 + u4.x3*u4.x3) * (n1 * n2 * n3) := by
      dsimp only [S0, S1, S2, S3]; grind
    rw [hg, ← h1def, ← h2def, ← h3def, ← h4def]
    dsimp only [N]; grind
  clear h1def h2def h3def h4def
  have heq0 : S0 = N := by omega
  have heq1 : S1 = N := by omega
  have heq2 : S2 = N := by omega
  have heq3 : S3 = N := by omega
  have hsplit :
      b * (p * S0 + q * S1 - q * S2 - p * S3) =
      b * (p * u1.x0 * u1.x0 + q * u1.x1 * u1.x1 - q * u1.x2 * u1.x2 - p * u1.x3 * u1.x3) * (n2 * n3 * n4) +
      b * (p * u2.x0 * u2.x0 + q * u2.x1 * u2.x1 - q * u2.x2 * u2.x2 - p * u2.x3 * u2.x3) * (n1 * n3 * n4) +
      b * (p * u3.x0 * u3.x0 + q * u3.x1 * u3.x1 - q * u3.x2 * u3.x2 - p * u3.x3 * u3.x3) * (n1 * n2 * n4) +
      b * (p * u4.x0 * u4.x0 + q * u4.x1 * u4.x1 - q * u4.x2 * u4.x2 - p * u4.x3 * u4.x3) * (n1 * n2 * n3) := by
    dsimp only [S0, S1, S2, S3]; grind
  rw [hs1, hs2, hs3, hs4] at hsplit
  have hslice_sum : b * (p * S0 + q * S1 - q * S2 - p * S3) = 4 * a * q * N := by
    have h4 : a * q * n1 * (n2 * n3 * n4) + a * q * n2 * (n1 * n3 * n4) +
              a * q * n3 * (n1 * n2 * n4) + a * q * n4 * (n1 * n2 * n3) = 4 * a * q * N := by
      dsimp only [N]; grind
    omega
  have hzero : 4 * a * q * N = 0 := by
    rw [heq0, heq1, heq2, heq3] at hslice_sum
    have htr : p * N + q * N - q * N - p * N = 0 := by omega
    rw [htr, Int.mul_zero] at hslice_sum
    omega
  have hNpos : 0 < N := Int.mul_pos (Int.mul_pos (Int.mul_pos hn1 hn2) hn3) hn4
  have h4qN : 0 < 4 * q * N := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 4) hq) hNpos
  have _ := hb
  have hprod : (4 * q * N) * a = 0 := by
    have hcomm := comm4qNa q N a
    omega
  by_cases ha : a = 0
  · exact ha
  · rcases Int.lt_or_gt_of_ne ha with hlt | hgt
    · have := Int.mul_neg_of_pos_of_neg h4qN hlt; omega
    · have := Int.mul_pos h4qN hgt; omega

theorem noncentral_dkappa_k3_threshold (p q a b : Int)
    (hq : 0 < q) (hpq : q ≤ p) (hb : 0 < b)
    (u v w : Vec4)
    (huv : dot4 u v = 0) (huw : dot4 u w = 0) (hvw : dot4 v w = 0)
    (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v) (hw : 0 < norm2_4 w)
    (hsu : onSlice p q a b u) (hsv : onSlice p q a b v) (hsw : onSlice p q a b w) :
    -b * p ≤ 3 * a * q ∧ 3 * a * q ≤ b * p := by
  have hb0 := bessel3_vec ⟨1,0,0,0⟩ u v w huv huw hvw hu hv hw
  have hb1 := bessel3_vec ⟨0,1,0,0⟩ u v w huv huw hvw hu hv hw
  have hb2 := bessel3_vec ⟨0,0,1,0⟩ u v w huv huw hvw hu hv hw
  have hb3 := bessel3_vec ⟨0,0,0,1⟩ u v w huv huw hvw hu hv hw
  simp only [dot4_e0, dot4_e1, dot4_e2, dot4_e3, norm2_e0, norm2_e1, norm2_e2, norm2_e3, Int.one_mul] at hb0 hb1 hb2 hb3
  unfold onSlice at hsu hsv hsw
  have hudef : norm2_4 u = u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3 := rfl
  have hvdef : norm2_4 v = v.x0*v.x0 + v.x1*v.x1 + v.x2*v.x2 + v.x3*v.x3 := rfl
  have hwdef : norm2_4 w = w.x0*w.x0 + w.x1*w.x1 + w.x2*w.x2 + w.x3*w.x3 := rfl
  generalize hnue : norm2_4 u = nu at hb0 hb1 hb2 hb3 hu hsu hudef
  generalize hnve : norm2_4 v = nv at hb0 hb1 hb2 hb3 hv hsv hvdef
  generalize hnwe : norm2_4 w = nw at hb0 hb1 hb2 hb3 hw hsw hwdef
  let N := nu * nv * nw
  let S0 := u.x0*u.x0*nv*nw + v.x0*v.x0*nu*nw + w.x0*w.x0*nu*nv
  let S1 := u.x1*u.x1*nv*nw + v.x1*v.x1*nu*nw + w.x1*w.x1*nu*nv
  let S2 := u.x2*u.x2*nv*nw + v.x2*v.x2*nu*nw + w.x2*w.x2*nu*nv
  let S3 := u.x3*u.x3*nv*nw + v.x3*v.x3*nu*nw + w.x3*w.x3*nu*nv
  have ht0 : 0 ≤ N - S0 := by omega
  have ht1 : 0 ≤ N - S1 := by omega
  have ht2 : 0 ≤ N - S2 := by omega
  have ht3 : 0 ≤ N - S3 := by omega
  have hsum : (N - S0) + (N - S1) + (N - S2) + (N - S3) = N := by
    have hg : S0 + S1 + S2 + S3 =
        (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) * (nv * nw) +
        (v.x0*v.x0 + v.x1*v.x1 + v.x2*v.x2 + v.x3*v.x3) * (nu * nw) +
        (w.x0*w.x0 + w.x1*w.x1 + w.x2*w.x2 + w.x3*w.x3) * (nu * nv) := by
      dsimp only [S0, S1, S2, S3]; grind
    rw [← hudef, ← hvdef, ← hwdef] at hg
    have h3N : nu * (nv * nw) + nv * (nu * nw) + nw * (nu * nv) = 3 * N := by dsimp only [N]; grind
    omega
  clear hudef hvdef hwdef
  have hsplit :
      b * (p * S0 + q * S1 - q * S2 - p * S3) =
      b * (p * u.x0 * u.x0 + q * u.x1 * u.x1 - q * u.x2 * u.x2 - p * u.x3 * u.x3) * (nv * nw) +
      b * (p * v.x0 * v.x0 + q * v.x1 * v.x1 - q * v.x2 * v.x2 - p * v.x3 * v.x3) * (nu * nw) +
      b * (p * w.x0 * w.x0 + q * w.x1 * w.x1 - q * w.x2 * w.x2 - p * w.x3 * w.x3) * (nu * nv) := by
    dsimp only [S0, S1, S2, S3]; grind
  rw [hsu, hsv, hsw] at hsplit
  have hslice : b * (p * S0 + q * S1 - q * S2 - p * S3) = 3 * a * q * N := by
    rw [hsplit]; dsimp only [N]; grind
  have hup_id := k3_up_id p q N S0 S1 S2 S3 hsum
  have hlo_id := k3_lo_id p q N S0 S1 S2 S3 hsum
  have hup_nn : 0 ≤ p * N - (p * S0 + q * S1 - q * S2 - p * S3) := by
    rw [hup_id]
    have c0 := Int.mul_nonneg (by omega : 0 ≤ 2 * p) ht0
    have c1 := Int.mul_nonneg (by omega : 0 ≤ p + q) ht1
    have c2 := Int.mul_nonneg (by omega : 0 ≤ p - q) ht2
    omega
  have hlo_nn : 0 ≤ p * N + (p * S0 + q * S1 - q * S2 - p * S3) := by
    rw [hlo_id]
    have c1 := Int.mul_nonneg (by omega : 0 ≤ p - q) ht1
    have c2 := Int.mul_nonneg (by omega : 0 ≤ p + q) ht2
    have c3 := Int.mul_nonneg (by omega : 0 ≤ 2 * p) ht3
    omega
  have hNpos : 0 < N := Int.mul_pos (Int.mul_pos hu hv) hw
  have hbup : 0 ≤ b * (p * N - (p * S0 + q * S1 - q * S2 - p * S3)) :=
    Int.mul_nonneg (by omega) hup_nn
  have hblo : 0 ≤ b * (p * N + (p * S0 + q * S1 - q * S2 - p * S3)) :=
    Int.mul_nonneg (by omega) hlo_nn
  have h1 : N * (3 * a * q) ≤ N * (b * p) := by grind
  have h2 : N * (-b * p) ≤ N * (3 * a * q) := by grind
  exact ⟨mul_le_cancel_left_pos hNpos h2, mul_le_cancel_left_pos hNpos h1⟩

theorem noncentral_dkappa_k2_threshold_and_witness (p q a b : Int)
    (hq : 0 < q) (hpq : q ≤ p) (hb : 0 < b)
    (u v : Vec4) (huv : dot4 u v = 0)
    (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v)
    (hsu : onSlice p q a b u) (hsv : onSlice p q a b v) :
    -b * (p + q) ≤ 2 * a * q ∧ 2 * a * q ≤ b * (p + q) := by
  have hb0 := bessel2_vec ⟨1,0,0,0⟩ u v huv hu hv
  have hb3 := bessel2_vec ⟨0,0,0,1⟩ u v huv hu hv
  simp only [dot4_e0, dot4_e3, norm2_e0, norm2_e3, Int.one_mul] at hb0 hb3
  unfold onSlice at hsu hsv
  have hudef : norm2_4 u = u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3 := rfl
  have hvdef : norm2_4 v = v.x0*v.x0 + v.x1*v.x1 + v.x2*v.x2 + v.x3*v.x3 := rfl
  generalize hnue : norm2_4 u = nu at hb0 hb3 hu hsu hudef
  generalize hnve : norm2_4 v = nv at hb0 hb3 hv hsv hvdef
  let N := nu * nv
  let S0 := u.x0*u.x0*nv + v.x0*v.x0*nu
  let S1 := u.x1*u.x1*nv + v.x1*v.x1*nu
  let S2 := u.x2*u.x2*nv + v.x2*v.x2*nu
  let S3 := u.x3*u.x3*nv + v.x3*v.x3*nu
  have hle0 : S0 ≤ N := hb0
  have hle3 : S3 ≤ N := hb3
  have hs0_nn : 0 ≤ S0 := by
    have a0 := Int.mul_nonneg (sq_nonneg u.x0) (by omega : 0 ≤ nv)
    have a1 := Int.mul_nonneg (sq_nonneg v.x0) (by omega : 0 ≤ nu)
    dsimp only [S0]; omega
  have hs1_nn : 0 ≤ S1 := by
    have a0 := Int.mul_nonneg (sq_nonneg u.x1) (by omega : 0 ≤ nv)
    have a1 := Int.mul_nonneg (sq_nonneg v.x1) (by omega : 0 ≤ nu)
    dsimp only [S1]; omega
  have hs2_nn : 0 ≤ S2 := by
    have a0 := Int.mul_nonneg (sq_nonneg u.x2) (by omega : 0 ≤ nv)
    have a1 := Int.mul_nonneg (sq_nonneg v.x2) (by omega : 0 ≤ nu)
    dsimp only [S2]; omega
  have hs3_nn : 0 ≤ S3 := by
    have a0 := Int.mul_nonneg (sq_nonneg u.x3) (by omega : 0 ≤ nv)
    have a1 := Int.mul_nonneg (sq_nonneg v.x3) (by omega : 0 ≤ nu)
    dsimp only [S3]; omega
  have hsum : S0 + S1 + S2 + S3 = 2 * N := by
    dsimp only [S0, S1, S2, S3, N]; grind
  have hsplit :
      b * (p * S0 + q * S1 - q * S2 - p * S3) =
      b * (p * u.x0 * u.x0 + q * u.x1 * u.x1 - q * u.x2 * u.x2 - p * u.x3 * u.x3) * nv +
      b * (p * v.x0 * v.x0 + q * v.x1 * v.x1 - q * v.x2 * v.x2 - p * v.x3 * v.x3) * nu := by
    dsimp only [S0, S1, S2, S3]; grind
  rw [hsu, hsv] at hsplit
  have hslice : b * (p * S0 + q * S1 - q * S2 - p * S3) = 2 * a * q * N := by
    rw [hsplit]; dsimp only [N]; grind
  have hup_id :
      (p + q) * N - (p * S0 + q * S1 - q * S2 - p * S3) =
      (p - q) * (N - S0) + 2 * q * S2 + (p + q) * S3 := by
    grind
  have hlo_id :
      (p + q) * N + (p * S0 + q * S1 - q * S2 - p * S3) =
      (p - q) * (N - S3) + 2 * q * S1 + (p + q) * S0 := by
    grind
  have hup_nn : 0 ≤ (p + q) * N - (p * S0 + q * S1 - q * S2 - p * S3) := by
    rw [hup_id]
    have c0 := Int.mul_nonneg (by omega : 0 ≤ p - q) (by omega : 0 ≤ N - S0)
    have c1 := Int.mul_nonneg (by omega : 0 ≤ 2 * q) hs2_nn
    have c2 := Int.mul_nonneg (by omega : 0 ≤ p + q) hs3_nn
    omega
  have hlo_nn : 0 ≤ (p + q) * N + (p * S0 + q * S1 - q * S2 - p * S3) := by
    rw [hlo_id]
    have c0 := Int.mul_nonneg (by omega : 0 ≤ p - q) (by omega : 0 ≤ N - S3)
    have c1 := Int.mul_nonneg (by omega : 0 ≤ 2 * q) hs1_nn
    have c2 := Int.mul_nonneg (by omega : 0 ≤ p + q) hs0_nn
    omega
  have hNpos : 0 < N := Int.mul_pos hu hv
  have hbup : 0 ≤ b * ((p + q) * N - (p * S0 + q * S1 - q * S2 - p * S3)) :=
    Int.mul_nonneg (by omega) hup_nn
  have hblo : 0 ≤ b * ((p + q) * N + (p * S0 + q * S1 - q * S2 - p * S3)) :=
    Int.mul_nonneg (by omega) hlo_nn
  have h1 : N * (2 * a * q) ≤ N * (b * (p + q)) := by grind
  have h2 : N * (-b * (p + q)) ≤ N * (2 * a * q) := by grind
  exact ⟨mul_le_cancel_left_pos hNpos h2, mul_le_cancel_left_pos hNpos h1⟩

theorem noncentral_dkappa_k2_witness (p q X Y : Int) :
    let u : Vec4 := ⟨X, X, Y, Y⟩
    let v : Vec4 := ⟨X, -X, -Y, Y⟩
    dot4 u v = 0 ∧
    onSlice p q ((p + q) * (X * X - Y * Y)) (2 * q * (X * X + Y * Y)) u ∧
    onSlice p q ((p + q) * (X * X - Y * Y)) (2 * q * (X * X + Y * Y)) v := by
  dsimp only
  unfold onSlice norm2_4 dot4
  refine ⟨by grind, by grind, by grind⟩

-- ===========================================================================
-- Section 4: 6-part cube face cones for |c| > (kappa + 3)/4 (EXACT)
-- ===========================================================================

private theorem slice_x0_lower (p q a b : Int)
    (hq : 0 < q) (hpq : q < p) (hb : 0 < b) (u : Vec4) (hs : onSlice p q a b u) :
    b * (p - q) * (u.x0 * u.x0) ≥ (a * q - b * q) * norm2_4 u ∧
    b * (p - q) * (u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3) ≤ (b * p - a * q) * norm2_4 u := by
  unfold onSlice at hs
  unfold norm2_4 dot4 at hs ⊢
  have h2 : 0 ≤ b * (2 * q * (u.x2 * u.x2)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg u.x2))
  have h3 : 0 ≤ b * ((p + q) * (u.x3 * u.x3)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg u.x3))
  have hid1 :
      b * (p - q) * (u.x0 * u.x0) - (a * q - b * q) * (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) =
      b * (2 * q * (u.x2 * u.x2)) + b * ((p + q) * (u.x3 * u.x3)) +
      (b * (p * u.x0 * u.x0 + q * u.x1 * u.x1 - q * u.x2 * u.x2 - p * u.x3 * u.x3) -
       a * q * (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3)) := by grind
  have hfirst : b * (p - q) * (u.x0 * u.x0) ≥ (a * q - b * q) * (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) := by
    omega
  have hid2 :
      (b * p - a * q) * (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) -
      b * (p - q) * (u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) =
      b * (p - q) * (u.x0 * u.x0) - (a * q - b * q) * (u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 + u.x3*u.x3) := by
    grind
  exact ⟨hfirst, by omega⟩

/-- Exact -1/3 cosine bound in any 3D cube face cone {x >= 0, |y| <= x, |z| <= x}. -/
private theorem cube_face_cone_neg_third (x y z x' y' z' : Int)
    (hx : 0 ≤ x) (hy : -x ≤ y ∧ y ≤ x) (hz : -x ≤ z ∧ z ≤ x)
    (hx' : 0 ≤ x') (hy' : -x' ≤ y' ∧ y' ≤ x') (hz' : -x' ≤ z' ∧ z' ≤ x')
    (hneg : x * x' + y * y' + z * z' < 0) :
    9 * (x * x' + y * y' + z * z') * (x * x' + y * y' + z * z') ≤
      (x * x + y * y + z * z) * (x' * x' + y' * y' + z' * z') := by
  let X := x * x'
  let S := -(y * y' + z * z')
  let a := y * y + z * z
  let b := y' * y' + z' * z'
  have hX : 0 ≤ X := Int.mul_nonneg hx hx'
  have hSX : X < S := by dsimp only [X, S]; omega
  have hS : 0 ≤ S := by omega
  have hy2 : y * y ≤ x * x := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ x - y) (by omega : 0 ≤ x + y)
    have hid : (x - y) * (x + y) = x * x - y * y := by grind
    omega
  have hz2 : z * z ≤ x * x := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ x - z) (by omega : 0 ≤ x + z)
    have hid : (x - z) * (x + z) = x * x - z * z := by grind
    omega
  have hy'2 : y' * y' ≤ x' * x' := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ x' - y') (by omega : 0 ≤ x' + y')
    have hid : (x' - y') * (x' + y') = x' * x' - y' * y' := by grind
    omega
  have hz'2 : z' * z' ≤ x' * x' := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ x' - z') (by omega : 0 ≤ x' + z')
    have hid : (x' - z') * (x' + z') = x' * x' - z' * z' := by grind
    omega
  have ha_le : a ≤ 2 * (x * x) := by dsimp only [a]; omega
  have hb_le : b ≤ 2 * (x' * x') := by dsimp only [b]; omega
  have ha_nn : 0 ≤ a := by
    have := sq_nonneg y; have := sq_nonneg z; dsimp only [a]; omega
  have hb_nn : 0 ≤ b := by
    have := sq_nonneg y'; have := sq_nonneg z'; dsimp only [b]; omega
  have hlag : 0 ≤ a * b - S * S := by
    have hsq := sq_nonneg (y * z' - z * y')
    have hid : a * b - S * S = (y * z' - z * y') * (y * z' - z * y') := by
      dsimp only [a, b, S]; grind
    omega
  have hS2_le : S * S ≤ (2 * X) * (2 * X) := by
    have h1 : a * b ≤ (2 * (x * x)) * (2 * (x' * x')) :=
      Int.mul_le_mul ha_le hb_le hb_nn (by have := sq_nonneg x; omega)
    have hid : (2 * (x * x)) * (2 * (x' * x')) = (2 * X) * (2 * X) := by dsimp only [X]; grind
    omega
  have hS_le_2X : S ≤ 2 * X := le_of_sq_le_sq hS (by omega) hS2_le
  have hamgm_sq : (2 * X * S) * (2 * X * S) ≤ (a * (x' * x') + b * (x * x)) * (a * (x' * x') + b * (x * x)) := by
    have h1 := sq_nonneg (a * (x' * x') - b * (x * x))
    have h2 := Int.mul_nonneg (by have := sq_nonneg X; omega : 0 ≤ 4 * (X * X)) hlag
    have hid :
        (a * (x' * x') + b * (x * x)) * (a * (x' * x') + b * (x * x)) -
        (2 * X * S) * (2 * X * S) =
        (a * (x' * x') - b * (x * x)) * (a * (x' * x') - b * (x * x)) +
        4 * (X * X) * (a * b - S * S) := by
      dsimp only [X]; grind
    omega
  have haxb_nn : 0 ≤ a * (x' * x') + b * (x * x) := by
    have h1 := Int.mul_nonneg ha_nn (sq_nonneg x')
    have h2 := Int.mul_nonneg hb_nn (sq_nonneg x)
    omega
  have hamgm : 2 * X * S ≤ a * (x' * x') + b * (x * x) :=
    le_of_sq_le_sq (Int.mul_nonneg (by omega) hS) haxb_nn hamgm_sq
  have hpoly : 0 ≤ 4 * (2 * S - X) * (2 * X - S) :=
    Int.mul_nonneg (by omega) (by omega)
  have hfinal :
      (x * x + a) * (x' * x' + b) - 9 * (S - X) * (S - X) =
      (a * b - S * S) + ((a * (x' * x') + b * (x * x)) - 2 * X * S) +
      4 * (2 * S - X) * (2 * X - S) := by
    dsimp only [X]; grind
  have hge : 9 * (S - X) * (S - X) ≤ (x * x + a) * (x' * x' + b) := by omega
  have hsym : 9 * (x * x' + y * y' + z * z') * (x * x' + y * y' + z * z') = 9 * (S - X) * (S - X) := by
    dsimp only [X, S]; grind
  have hrhs : (x * x + a) * (x' * x' + b) = (x * x + y * y + z * z) * (x' * x' + y' * y' + z' * z') := by
    dsimp only [a, b]; grind
  omega

/-- Membership in one of the 6 cube face cones (id 0..5) on (y1, y2, y3). -/
def inCubeCone (cid : Nat) (x y z : Int) : Prop :=
  match cid with
  | 0 => 0 ≤ x ∧ -x ≤ y ∧ y ≤ x ∧ -x ≤ z ∧ z ≤ x
  | 1 => x ≤ 0 ∧ x ≤ y ∧ y ≤ -x ∧ x ≤ z ∧ z ≤ -x
  | 2 => 0 ≤ y ∧ -y ≤ x ∧ x ≤ y ∧ -y ≤ z ∧ z ≤ y
  | 3 => y ≤ 0 ∧ y ≤ x ∧ x ≤ -y ∧ y ≤ z ∧ z ≤ -y
  | 4 => 0 ≤ z ∧ -z ≤ x ∧ x ≤ z ∧ -z ≤ y ∧ y ≤ z
  | _ => z ≤ 0 ∧ z ≤ x ∧ x ≤ -z ∧ z ≤ y ∧ y ≤ -z

theorem cube_cones_cover_z3 (x y z : Int) : ∃ cid : Nat, cid < 6 ∧ inCubeCone cid x y z := by
  by_cases hxy : Int.natAbs y ≤ Int.natAbs x
  · by_cases hxz : Int.natAbs z ≤ Int.natAbs x
    · rcases Int.le_total 0 x with hx | hx
      · refine ⟨0, by decide, hx, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨1, by decide, hx, ?_, ?_, ?_, ?_⟩ <;> omega
    · rcases Int.le_total 0 z with hz | hz
      · refine ⟨4, by decide, hz, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨5, by decide, hz, ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases hyz : Int.natAbs z ≤ Int.natAbs y
    · rcases Int.le_total 0 y with hy | hy
      · refine ⟨2, by decide, hy, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨3, by decide, hy, ?_, ?_, ?_, ?_⟩ <;> omega
    · rcases Int.le_total 0 z with hz | hz
      · refine ⟨4, by decide, hz, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨5, by decide, hz, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem cube_cone_any_neg_third (cid : Nat) (x y z x' y' z' : Int)
    (hu : inCubeCone cid x y z) (hv : inCubeCone cid x' y' z')
    (hneg : x * x' + y * y' + z * z' < 0) :
    9 * (x * x' + y * y' + z * z') * (x * x' + y * y' + z * z') ≤
      (x * x + y * y + z * z) * (x' * x' + y' * y' + z' * z') := by
  cases cid with
  | zero =>
    rcases hu with ⟨u1, u2, u3, u4, u5⟩
    rcases hv with ⟨v1, v2, v3, v4, v5⟩
    exact cube_face_cone_neg_third x y z x' y' z' u1 ⟨u2, u3⟩ ⟨u4, u5⟩ v1 ⟨v2, v3⟩ ⟨v4, v5⟩ hneg
  | succ cid1 =>
    cases cid1 with
    | zero =>
      rcases hu with ⟨u1, u2, u3, u4, u5⟩
      rcases hv with ⟨v1, v2, v3, v4, v5⟩
      have h := cube_face_cone_neg_third (-x) (-y) (-z) (-x') (-y') (-z')
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by grind)
      grind
    | succ cid2 =>
      cases cid2 with
      | zero =>
        rcases hu with ⟨u1, u2, u3, u4, u5⟩
        rcases hv with ⟨v1, v2, v3, v4, v5⟩
        have h := cube_face_cone_neg_third y x z y' x' z'
          u1 ⟨u2, u3⟩ ⟨u4, u5⟩ v1 ⟨v2, v3⟩ ⟨v4, v5⟩ (by grind)
        grind
      | succ cid3 =>
        cases cid3 with
        | zero =>
          rcases hu with ⟨u1, u2, u3, u4, u5⟩
          rcases hv with ⟨v1, v2, v3, v4, v5⟩
          have h := cube_face_cone_neg_third (-y) (-x) (-z) (-y') (-x') (-z')
            (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by grind)
          grind
        | succ cid4 =>
          cases cid4 with
          | zero =>
            rcases hu with ⟨u1, u2, u3, u4, u5⟩
            rcases hv with ⟨v1, v2, v3, v4, v5⟩
            have h := cube_face_cone_neg_third z x y z' x' y'
              u1 ⟨u2, u3⟩ ⟨u4, u5⟩ v1 ⟨v2, v3⟩ ⟨v4, v5⟩ (by grind)
            grind
          | succ _ =>
            rcases hu with ⟨u1, u2, u3, u4, u5⟩
            rcases hv with ⟨v1, v2, v3, v4, v5⟩
            have h := cube_face_cone_neg_third (-z) (-x) (-y) (-z') (-x') (-y')
              (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
              (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by grind)
            grind

theorem noncentral_dkappa_six_cube_cones_cover_gap (p q a b : Int) (cid : Nat)
    (hq : 0 < q) (hpq : q < p) (hb : 0 < b)
    (hc : b * (p + 3 * q) < 4 * a * q)
    (u v : Vec4) (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v)
    (hu0 : 0 ≤ u.x0) (hv0 : 0 ≤ v.x0)
    (hsu : onSlice p q a b u) (hsv : onSlice p q a b v)
    (hcu : inCubeCone cid u.x1 u.x2 u.x3) (hcv : inCubeCone cid v.x1 v.x2 v.x3) :
    0 < dot4 u v ∧
    (4 * a * q - b * (p + 3 * q)) * (4 * a * q - b * (p + 3 * q)) * (norm2_4 u * norm2_4 v) ≤
      (3 * b * (p - q)) * (3 * b * (p - q)) * (dot4 u v * dot4 u v) := by
  let M := b * (p - q)
  let N1 := a * q - b * q
  let N2 := b * p - a * q
  have hM : 0 < M := Int.mul_pos hb (by omega)
  have hN1 : 0 < N1 := by
    have hbp : 4 * (b * q) < b * (p + 3 * q) := by
      have := Int.mul_pos hb (by omega : 0 < p - q); grind
    have h4 : 0 < 4 * N1 := by dsimp only [N1]; grind
    omega
  have hgap_eq : 3 * N1 - N2 = 4 * a * q - b * (p + 3 * q) := by dsimp only [N1, N2]; grind
  have hgap : 0 < 3 * N1 - N2 := by omega
  have hsu_b := slice_x0_lower p q a b hq hpq hb u hsu
  have hsv_b := slice_x0_lower p q a b hq hpq hb v hsv
  have hN2_nn : 0 ≤ N2 := by
    have hru_nn : 0 ≤ u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3 := by
      have := sq_nonneg u.x1; have := sq_nonneg u.x2; have := sq_nonneg u.x3; omega
    have h1 := Int.mul_nonneg (by omega : 0 ≤ M) hru_nn
    have hle : 0 ≤ N2 * norm2_4 u := by dsimp only [M, N2] at h1 ⊢; have := hsu_b.2; omega
    have hmul : norm2_4 u * 0 ≤ norm2_4 u * N2 := by grind
    exact mul_le_cancel_left_pos hu hmul
  let A := u.x0 * v.x0
  let d3 := u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
  have hA_nn : 0 ≤ A := Int.mul_nonneg hu0 hv0
  have hS_pos : 0 < norm2_4 u * norm2_4 v := Int.mul_pos hu hv
  have hA2 : N1 * N1 * (norm2_4 u * norm2_4 v) ≤ M * M * (A * A) := by
    have h1 : N1 * norm2_4 u ≤ M * (u.x0 * u.x0) := hsu_b.1
    have h2 : N1 * norm2_4 v ≤ M * (v.x0 * v.x0) := hsv_b.1
    have hp := Int.mul_le_mul h1 h2 (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (sq_nonneg u.x0))
    dsimp only [A]; grind
  have hA_pos : 0 < A := by
    have hpos : 0 < M * M * (A * A) := by
      have := Int.mul_pos (Int.mul_pos hN1 hN1) hS_pos; omega
    by_cases h0 : A = 0
    · have : M * M * (A * A) = 0 := by rw [h0]; simp
      omega
    · omega
  by_cases hd3 : 0 ≤ d3
  · have hdot : A ≤ dot4 u v := by unfold dot4; dsimp only [A, d3] at hd3 ⊢; omega
    have hdot_pos : 0 < dot4 u v := by omega
    have hle1 : (3 * N1 - N2) * (3 * N1 - N2) ≤ (3 * N1) * (3 * N1) := by
      have h1 := Int.mul_nonneg hN2_nn (by omega : 0 ≤ 6 * N1 - N2)
      have hid : (3 * N1) * (3 * N1) - (3 * N1 - N2) * (3 * N1 - N2) = N2 * (6 * N1 - N2) := by grind
      omega
    have hle2 : (3 * N1 - N2) * (3 * N1 - N2) * (norm2_4 u * norm2_4 v) ≤
        (3 * N1) * (3 * N1) * (norm2_4 u * norm2_4 v) :=
      Int.mul_le_mul_of_nonneg_right hle1 (by omega)
    have hle3 : (3 * N1) * (3 * N1) * (norm2_4 u * norm2_4 v) ≤
        (3 * M) * (3 * M) * (A * A) := by
      have := Int.mul_le_mul_of_nonneg_left hA2 (by decide : (0 : Int) ≤ 9)
      grind
    have hle4 : A * A ≤ dot4 u v * dot4 u v :=
      Int.mul_le_mul hdot hdot hA_nn (by omega)
    have hle5 : (3 * M) * (3 * M) * (A * A) ≤ (3 * M) * (3 * M) * (dot4 u v * dot4 u v) :=
      Int.mul_le_mul_of_nonneg_left hle4 (sq_nonneg (3 * M))
    rw [← hgap_eq]
    refine ⟨hdot_pos, ?_⟩
    dsimp only [M] at hle3 hle5
    grind
  · have hd3_lt : d3 < 0 := by omega
    have hcone := cube_cone_any_neg_third cid u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 hcu hcv hd3_lt
    let B := -d3
    have hB_pos : 0 < B := by dsimp only [B]; omega
    have hB2 : 9 * M * M * (B * B) ≤ N2 * N2 * (norm2_4 u * norm2_4 v) := by
      have h1 : M * (u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3) ≤ N2 * norm2_4 u := hsu_b.2
      have h2 : M * (v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3) ≤ N2 * norm2_4 v := hsv_b.2
      have hru_nn : 0 ≤ u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3 := by
        have := sq_nonneg u.x1; have := sq_nonneg u.x2; have := sq_nonneg u.x3; omega
      have hrv_nn : 0 ≤ v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3 := by
        have := sq_nonneg v.x1; have := sq_nonneg v.x2; have := sq_nonneg v.x3; omega
      have hp := Int.mul_le_mul h1 h2 (Int.mul_nonneg (by omega) hrv_nn)
        (Int.mul_nonneg hN2_nn (by omega))
      have hm := Int.mul_le_mul_of_nonneg_left hcone (sq_nonneg M)
      dsimp only [B, d3] at hm ⊢
      grind
    have hAB_sq : (3 * N1 * M * B) * (3 * N1 * M * B) ≤ (N2 * M * A) * (N2 * M * A) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hB2 (sq_nonneg N1)
      have h2 := Int.mul_le_mul_of_nonneg_left hA2 (sq_nonneg N2)
      grind
    have hAB_M : 3 * N1 * M * B ≤ N2 * M * A :=
      le_of_sq_le_sq
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        (Int.mul_nonneg (Int.mul_nonneg hN2_nn (by omega)) hA_nn)
        hAB_sq
    have hAB : 3 * N1 * B ≤ N2 * A := by
      have : M * (3 * N1 * B) ≤ M * (N2 * A) := by grind
      exact mul_le_cancel_left_pos hM this
    have hdiff_lin : (3 * N1 - N2) * A ≤ 3 * N1 * (A - B) := by grind
    have hdiff_pos : 0 < A - B := by
      have hp : 0 < (3 * N1 - N2) * A := Int.mul_pos hgap hA_pos
      have hlt : 0 < (3 * N1) * (A - B) := by omega
      exact pos_of_mul_pos_left (by omega : 0 < 3 * N1) hlt
    have hdiff_sq :
        ((3 * N1 - N2) * A) * ((3 * N1 - N2) * A) ≤
        (3 * N1 * (A - B)) * (3 * N1 * (A - B)) :=
      Int.mul_le_mul hdiff_lin hdiff_lin (Int.mul_nonneg (by omega) hA_nn)
        (Int.mul_nonneg (by omega) (by omega))
    have hchain :
        N1 * N1 * ((3 * N1 - N2) * (3 * N1 - N2) * (norm2_4 u * norm2_4 v)) ≤
        N1 * N1 * ((3 * M) * (3 * M) * ((A - B) * (A - B))) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hA2 (sq_nonneg (3 * N1 - N2))
      have h2 := Int.mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg M)
      grind
    have hres := mul_le_cancel_left_pos (Int.mul_pos hN1 hN1) hchain
    have hdot_eq : dot4 u v = A - B := by unfold dot4; dsimp only [A, B, d3]; omega
    rw [hdot_eq, ← hgap_eq]
    refine ⟨hdiff_pos, ?_⟩
    dsimp only [M] at hres
    grind

-- ===========================================================================
-- Section 5: 4 tetrahedral Voronoi cones — counterexample at (kappa+3)/4
--            and universal 4-part closure at |c| >= (3*kappa + 5)/8
-- ===========================================================================

/-- Membership in one of the 4 tetrahedral Voronoi cones on Z^3. -/
def inTetraCone (cid : Nat) (x y z : Int) : Prop :=
  match cid with
  | 0 => 0 ≤ y + z ∧ 0 ≤ x + z ∧ 0 ≤ x + y
  | 1 => 0 ≤ -y - z ∧ 0 ≤ x - z ∧ 0 ≤ x - y
  | 2 => 0 ≤ y - z ∧ 0 ≤ -x - z ∧ 0 ≤ -x + y
  | _ => 0 ≤ -y + z ∧ 0 ≤ -x + z ∧ 0 ≤ -x - y

theorem tetra_cones_cover_z3 (x y z : Int) : ∃ cid : Nat, cid < 4 ∧ inTetraCone cid x y z := by
  by_cases h0 : 0 ≤ y + z ∧ 0 ≤ x + z ∧ 0 ≤ x + y
  · exact ⟨0, by decide, h0⟩
  · by_cases h1 : 0 ≤ -y - z ∧ 0 ≤ x - z ∧ 0 ≤ x - y
    · exact ⟨1, by decide, h1⟩
    · by_cases h2 : 0 ≤ y - z ∧ 0 ≤ -x - z ∧ 0 ≤ -x + y
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, by omega, by omega, by omega⟩

/-- Exact integer refutation of the 4-tetrahedron-cone claim above (kappa + 3)/4. -/
theorem tetrahedron_4cone_counterexample_above_k3_over_4 :
    let p : Int := 325
    let q : Int := 19
    let a : Int := 100
    let b : Int := 19
    let u : Vec4 := ⟨5, -3, 3, 3⟩
    let v : Vec4 := ⟨3, 5, 0, 0⟩
    b * (p + 3 * q) < 4 * a * q ∧
    onSlice p q a b u ∧
    onSlice p q a b v ∧
    inTetraCone 0 u.x1 u.x2 u.x3 ∧
    inTetraCone 0 v.x1 v.x2 v.x3 ∧
    dot4 u v = 0 := by
  simp only [onSlice, inTetraCone, norm2_4, dot4]
  decide

private theorem tetra_case_neg_x_pos_v (u1 u2 u3 v1 v2 v3 : Int)
    (hu1 : u1 < 0) (h13 : 0 ≤ u1 + u3) (h12 : 0 ≤ u1 + u2)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3)
    (hlt : u1 * v1 + u2 * v2 + u3 * v3 < 0) :
    3 * (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) ≤
      (u1 * u1 + u2 * u2 + u3 * u3) * (v1 * v1 + v2 * v2 + v3 * v3) := by
  let m := -u1
  have hm : 0 < m := by dsimp only [m]; omega
  have hu2 : m ≤ u2 := by dsimp only [m]; omega
  have hu3 : m ≤ u3 := by dsimp only [m]; omega
  have hru : 3 * (m * m) ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
    have h2 := Int.mul_le_mul hu2 hu2 (by omega) (by omega)
    have h3 := Int.mul_le_mul hu3 hu3 (by omega) (by omega)
    have hu1sq : m * m = u1 * u1 := by dsimp only [m]; grind
    omega
  have hdm : -(u1 * v1 + u2 * v2 + u3 * v3) ≤ m * v1 := by
    have h2 := Int.mul_nonneg (by omega : 0 ≤ u2) hv2
    have h3 := Int.mul_nonneg (by omega : 0 ≤ u3) hv3
    have hmv : m * v1 = -(u1 * v1) := by dsimp only [m]; grind
    omega
  have hsq : (-(u1 * v1 + u2 * v2 + u3 * v3)) * (-(u1 * v1 + u2 * v2 + u3 * v3)) ≤ (m * v1) * (m * v1) :=
    Int.mul_le_mul hdm hdm (by omega) (Int.mul_nonneg (by omega) hv1)
  have hrv : v1 * v1 ≤ v1 * v1 + v2 * v2 + v3 * v3 := by
    have := sq_nonneg v2; have := sq_nonneg v3; omega
  have hprod := Int.mul_le_mul hru hrv (sq_nonneg v1)
    (by have := sq_nonneg u1; have := sq_nonneg u2; have := sq_nonneg u3; omega)
  have h3s := Int.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Int) ≤ 3)
  have heq1 : 3 * (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) =
      3 * ((-(u1 * v1 + u2 * v2 + u3 * v3)) * (-(u1 * v1 + u2 * v2 + u3 * v3))) := by grind
  have heq2 : 3 * ((m * v1) * (m * v1)) = 3 * (m * m) * (v1 * v1) := by grind
  omega

private theorem tetra_case_neg_x_neg_y (u1 u2 u3 v1 v2 v3 : Int)
    (hu1 : u1 < 0) (h13 : 0 ≤ u1 + u3) (h12 : 0 ≤ u1 + u2)
    (hv2 : v2 < 0) (hv12 : 0 ≤ v1 + v2) (hv23 : 0 ≤ v2 + v3)
    (hlt : u1 * v1 + u2 * v2 + u3 * v3 < 0) :
    3 * (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) ≤
      (u1 * u1 + u2 * u2 + u3 * u3) * (v1 * v1 + v2 * v2 + v3 * v3) := by
  let m := -u1; let n := -v2
  let a := u2 - m; let b := u3 - m
  let c := v1 - n; let d := v3 - n
  have hm : 0 < m := by dsimp only [m]; omega
  have hn : 0 < n := by dsimp only [n]; omega
  have ha : 0 ≤ a := by dsimp only [a, m]; omega
  have hb : 0 ≤ b := by dsimp only [b, m]; omega
  have hc : 0 ≤ c := by dsimp only [c, n]; omega
  have hd : 0 ≤ d := by dsimp only [d, n]; omega
  have hdm_id : -(u1 * v1 + u2 * v2 + u3 * v3) = m * n + m * c + a * n - (m * d + b * n + b * d) := by
    dsimp only [m, n, a, b, c, d]; grind
  have hdm : -(u1 * v1 + u2 * v2 + u3 * v3) ≤ m * n + m * c + a * n := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ m) hd
    have h2 := Int.mul_nonneg hb (by omega : 0 ≤ n)
    have h3 := Int.mul_nonneg hb hd
    omega
  have hmn_nn : 0 ≤ m * n + m * c + a * n := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ n)
    have h2 := Int.mul_nonneg (by omega : 0 ≤ m) hc
    have h3 := Int.mul_nonneg ha (by omega : 0 ≤ n)
    omega
  have hsq :
      (-(u1 * v1 + u2 * v2 + u3 * v3)) * (-(u1 * v1 + u2 * v2 + u3 * v3)) ≤
      (m * n + m * c + a * n) * (m * n + m * c + a * n) :=
    Int.mul_le_mul hdm hdm (by omega) hmn_nn
  have hru_id : u1 * u1 + u2 * u2 + u3 * u3 = (3 * m * m + 2 * m * a + a * a) + (2 * m * b + b * b) := by
    dsimp only [m, a, b]; grind
  have hru : 3 * m * m + 2 * m * a + a * a ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ 2 * m) hb
    have h2 := sq_nonneg b
    omega
  have hrv_id : v1 * v1 + v2 * v2 + v3 * v3 = (3 * n * n + 2 * n * c + c * c) + (2 * n * d + d * d) := by
    dsimp only [n, c, d]; grind
  have hrv : 3 * n * n + 2 * n * c + c * c ≤ v1 * v1 + v2 * v2 + v3 * v3 := by
    have h1 := Int.mul_nonneg (by omega : 0 ≤ 2 * n) hd
    have h2 := sq_nonneg d
    omega
  have hru_nn : 0 ≤ 3 * m * m + 2 * m * a + a * a := by
    have h1 := sq_nonneg m
    have h2 := Int.mul_nonneg (by omega : 0 ≤ m) ha
    have h3 := sq_nonneg a
    have h3m : 3 * m * m = 3 * (m * m) := by grind
    have h2m : 2 * m * a = 2 * (m * a) := by grind
    omega
  have hrv_nn : 0 ≤ 3 * n * n + 2 * n * c + c * c := by
    have h1 := sq_nonneg n
    have h2 := Int.mul_nonneg (by omega : 0 ≤ n) hc
    have h3 := sq_nonneg c
    have h3n : 3 * n * n = 3 * (n * n) := by grind
    have h2n : 2 * n * c = 2 * (n * c) := by grind
    omega
  have hcore :
      3 * (m * n + m * c + a * n) * (m * n + m * c + a * n) ≤
      (3 * m * m + 2 * m * a + a * a) * (3 * n * n + 2 * n * c + c * c) := by
    have t1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 5) (sq_nonneg (m * n))
    have t2 := sq_nonneg (a * c - m * n)
    have t3 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 2 * m) ha) (sq_nonneg c)
    have t4 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 2 * n) hc) (sq_nonneg a)
    have hid :
        (3 * m * m + 2 * m * a + a * a) * (3 * n * n + 2 * n * c + c * c) -
        3 * (m * n + m * c + a * n) * (m * n + m * c + a * n) =
        5 * ((m * n) * (m * n)) + (a * c - m * n) * (a * c - m * n) +
        (2 * m) * a * (c * c) + (2 * n) * c * (a * a) := by grind
    omega
  have hprod := Int.mul_le_mul hru hrv hrv_nn
    (by have := sq_nonneg u1; have := sq_nonneg u2; have := sq_nonneg u3; omega)
  have h3s := Int.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Int) ≤ 3)
  have heq1 : 3 * (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) =
      3 * ((-(u1 * v1 + u2 * v2 + u3 * v3)) * (-(u1 * v1 + u2 * v2 + u3 * v3))) := by grind
  have heq2 : 3 * ((m * n + m * c + a * n) * (m * n + m * c + a * n)) =
      3 * (m * n + m * c + a * n) * (m * n + m * c + a * n) := by grind
  omega

/-- Core -1/sqrt(3) bound for C_0 = {y+z >= 0, x+z >= 0, x+y >= 0}: 3*d3^2 <= r_u^2 * r_v^2. -/
private theorem tetra_cone0_neg_inv_sqrt3 (x y z x' y' z' : Int)
    (hu : inTetraCone 0 x y z) (hv : inTetraCone 0 x' y' z')
    (hneg : x * x' + y * y' + z * z' < 0) :
    3 * (x * x' + y * y' + z * z') * (x * x' + y * y' + z * z') ≤
      (x * x + y * y + z * z) * (x' * x' + y' * y' + z' * z') := by
  rcases hu with ⟨hyz, hxz, hxy⟩
  rcases hv with ⟨hyz', hxz', hxy'⟩
  by_cases hx : x < 0
  · by_cases hx' : x' < 0
    · have a1 := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -x')
      have a2 := Int.mul_nonneg (by omega : 0 ≤ y) (by omega : 0 ≤ y')
      have a3 := Int.mul_nonneg (by omega : 0 ≤ z) (by omega : 0 ≤ z')
      have ax : x * x' = (-x) * (-x') := by grind
      omega
    · have hx'0 : 0 ≤ x' := by omega
      by_cases hy' : y' < 0
      · exact tetra_case_neg_x_neg_y x y z x' y' z' hx hxz hxy hy' hxy' hyz' hneg
      · have hy'0 : 0 ≤ y' := by omega
        by_cases hz' : z' < 0
        · have h := tetra_case_neg_x_neg_y x z y x' z' y' hx hxy hxz hz' (by omega) (by omega) (by grind)
          grind
        · exact tetra_case_neg_x_pos_v x y z x' y' z' hx hxz hxy hx'0 hy'0 (by omega) hneg
  · have hx0 : 0 ≤ x := by omega
    by_cases hy : y < 0
    · by_cases hx' : x' < 0
      · have h := tetra_case_neg_x_neg_y y x z y' x' z' hy hyz (by omega) hx' (by omega) hxz' (by grind)
        grind
      · have hx'0 : 0 ≤ x' := by omega
        by_cases hy' : y' < 0
        · have a1 := Int.mul_nonneg hx0 hx'0
          have a2 := Int.mul_pos (by omega : 0 < -y) (by omega : 0 < -y')
          have a3 := Int.mul_nonneg (by omega : 0 ≤ z) (by omega : 0 ≤ z')
          have ay : y * y' = (-y) * (-y') := by grind
          omega
        · have hy'0 : 0 ≤ y' := by omega
          by_cases hz' : z' < 0
          · have h := tetra_case_neg_x_neg_y y z x y' z' x' hy (by omega) hyz hz' hyz' (by omega) (by grind)
            grind
          · have h := tetra_case_neg_x_pos_v y x z y' x' z' hy hyz (by omega) hy'0 hx'0 (by omega) (by grind)
            grind
    · have hy0 : 0 ≤ y := by omega
      by_cases hz : z < 0
      · by_cases hx' : x' < 0
        · have h := tetra_case_neg_x_neg_y z x y z' x' y' hz (by omega) (by omega) hx' (by omega) (by omega) (by grind)
          grind
        · have hx'0 : 0 ≤ x' := by omega
          by_cases hy' : y' < 0
          · have h := tetra_case_neg_x_neg_y z y x z' y' x' hz (by omega) (by omega) hy' (by omega) (by omega) (by grind)
            grind
          · have hy'0 : 0 ≤ y' := by omega
            by_cases hz' : z' < 0
            · have a1 := Int.mul_nonneg hx0 hx'0
              have a2 := Int.mul_nonneg hy0 hy'0
              have a3 := Int.mul_pos (by omega : 0 < -z) (by omega : 0 < -z')
              have az : z * z' = (-z) * (-z') := by grind
              omega
            · have h := tetra_case_neg_x_pos_v z x y z' x' y' hz (by omega) (by omega) (by omega) hx'0 hy'0 (by grind)
              grind
      · have hz0 : 0 ≤ z := by omega
        by_cases hx' : x' < 0
        · have h := tetra_case_neg_x_pos_v x' y' z' x y z hx' hxz' hxy' hx0 hy0 hz0 (by grind)
          grind
        · have hx'0 : 0 ≤ x' := by omega
          by_cases hy' : y' < 0
          · have h := tetra_case_neg_x_pos_v y' x' z' y x z hy' hyz' (by omega) hy0 hx0 hz0 (by grind)
            grind
          · have hy'0 : 0 ≤ y' := by omega
            by_cases hz' : z' < 0
            · have h := tetra_case_neg_x_pos_v z' x' y' z x y hz' (by omega) (by omega) hz0 hx0 hy0 (by grind)
              grind
            · have a1 := Int.mul_nonneg hx0 hx'0
              have a2 := Int.mul_nonneg hy0 hy'0
              have a3 := Int.mul_nonneg hz0 (by omega : 0 ≤ z')
              omega

private theorem tetra_cone_any_neg_inv_sqrt3 (cid : Nat) (x y z x' y' z' : Int)
    (hu : inTetraCone cid x y z) (hv : inTetraCone cid x' y' z')
    (hneg : x * x' + y * y' + z * z' < 0) :
    3 * (x * x' + y * y' + z * z') * (x * x' + y * y' + z * z') ≤
      (x * x + y * y + z * z) * (x' * x' + y' * y' + z' * z') := by
  cases cid with
  | zero => exact tetra_cone0_neg_inv_sqrt3 x y z x' y' z' hu hv hneg
  | succ cid1 =>
    cases cid1 with
    | zero =>
      rcases hu with ⟨u1, u2, u3⟩
      rcases hv with ⟨v1, v2, v3⟩
      have h := tetra_cone0_neg_inv_sqrt3 x (-y) (-z) x' (-y') (-z')
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by grind)
      grind
    | succ cid2 =>
      cases cid2 with
      | zero =>
        rcases hu with ⟨u1, u2, u3⟩
        rcases hv with ⟨v1, v2, v3⟩
        have h := tetra_cone0_neg_inv_sqrt3 (-x) y (-z) (-x') y' (-z')
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by grind)
        grind
      | succ _ =>
        rcases hu with ⟨u1, u2, u3⟩
        rcases hv with ⟨v1, v2, v3⟩
        have h := tetra_cone0_neg_inv_sqrt3 (-x) (-y) z (-x') (-y') z'
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by grind)
        grind

theorem noncentral_dkappa_four_tetra_cones_cover_gap (p q a b : Int) (cid : Nat)
    (hq : 0 < q) (hpq : q < p) (hb : 0 < b)
    (hc : b * (3 * p + 5 * q) ≤ 8 * a * q)
    (u v : Vec4) (hu : 0 < norm2_4 u) (hv : 0 < norm2_4 v)
    (hu0 : 0 ≤ u.x0) (hv0 : 0 ≤ v.x0)
    (hsu : onSlice p q a b u) (hsv : onSlice p q a b v)
    (hcu : inTetraCone cid u.x1 u.x2 u.x3) (hcv : inTetraCone cid v.x1 v.x2 v.x3) :
    0 < dot4 u v ∧
    norm2_4 u * norm2_4 v ≤ 5184 * (dot4 u v * dot4 u v) := by
  let M := b * (p - q)
  have hM : 0 < M := Int.mul_pos hb (by omega)
  have h38 : 3 * M ≤ 8 * (a * q - b * q) := by dsimp only [M]; grind
  have hsu_b := slice_x0_lower p q a b hq hpq hb u hsu
  have hsv_b := slice_x0_lower p q a b hq hpq hb v hsv
  have hu_x0 : 3 * norm2_4 u ≤ 8 * (u.x0 * u.x0) := by
    have h1 := Int.mul_le_mul_of_nonneg_right h38 (by omega : 0 ≤ norm2_4 u)
    have h2 : 8 * ((a * q - b * q) * norm2_4 u) ≤ 8 * (M * (u.x0 * u.x0)) :=
      Int.mul_le_mul_of_nonneg_left hsu_b.1 (by decide : (0 : Int) ≤ 8)
    have h3 : M * (3 * norm2_4 u) ≤ M * (8 * (u.x0 * u.x0)) := by grind
    exact mul_le_cancel_left_pos hM h3
  have hv_x0 : 3 * norm2_4 v ≤ 8 * (v.x0 * v.x0) := by
    have h1 := Int.mul_le_mul_of_nonneg_right h38 (by omega : 0 ≤ norm2_4 v)
    have h2 : 8 * ((a * q - b * q) * norm2_4 v) ≤ 8 * (M * (v.x0 * v.x0)) :=
      Int.mul_le_mul_of_nonneg_left hsv_b.1 (by decide : (0 : Int) ≤ 8)
    have h3 : M * (3 * norm2_4 v) ≤ M * (8 * (v.x0 * v.x0)) := by grind
    exact mul_le_cancel_left_pos hM h3
  have hu_r : 8 * (u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3) ≤ 5 * norm2_4 u := by
    unfold norm2_4 dot4 at hu_x0 ⊢; omega
  have hv_r : 8 * (v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3) ≤ 5 * norm2_4 v := by
    unfold norm2_4 dot4 at hv_x0 ⊢; omega
  let A := u.x0 * v.x0
  let d3 := u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
  let S := norm2_4 u * norm2_4 v
  have hS : 0 < S := Int.mul_pos hu hv
  have hA_nn : 0 ≤ A := Int.mul_nonneg hu0 hv0
  have hA2 : 729 * S ≤ 5184 * (A * A) := by
    have hp := Int.mul_le_mul hu_x0 hv_x0 (by omega) (by have := sq_nonneg u.x0; omega)
    have h81 := Int.mul_le_mul_of_nonneg_left hp (by decide : (0 : Int) ≤ 81)
    dsimp only [A, S]; grind
  have hA_pos : 0 < A := by
    by_cases h0 : A = 0
    · have : 5184 * (A * A) = 0 := by rw [h0]; simp
      omega
    · omega
  by_cases hd3 : 0 ≤ d3
  · have hdot : A ≤ dot4 u v := by unfold dot4; dsimp only [A, d3] at hd3 ⊢; omega
    have hsq : A * A ≤ dot4 u v * dot4 u v := Int.mul_le_mul hdot hdot hA_nn (by omega)
    have h5184 := Int.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Int) ≤ 5184)
    refine ⟨by omega, ?_⟩
    dsimp only [S] at hA2
    omega
  · have hd3_lt : d3 < 0 := by omega
    have hcone := tetra_cone_any_neg_inv_sqrt3 cid u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 hcu hcv hd3_lt
    let B := -d3
    have hB_pos : 0 < B := by dsimp only [B]; omega
    have hB2 : 5184 * (B * B) ≤ 675 * S := by
      have hru_nn : 0 ≤ u.x1 * u.x1 + u.x2 * u.x2 + u.x3 * u.x3 := by
        have := sq_nonneg u.x1; have := sq_nonneg u.x2; have := sq_nonneg u.x3; omega
      have hrv_nn : 0 ≤ v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3 := by
        have := sq_nonneg v.x1; have := sq_nonneg v.x2; have := sq_nonneg v.x3; omega
      have hp := Int.mul_le_mul hu_r hv_r (by omega) (by omega)
      have h27 := Int.mul_le_mul_of_nonneg_left hp (by decide : (0 : Int) ≤ 27)
      have h1728 := Int.mul_le_mul_of_nonneg_left hcone (by decide : (0 : Int) ≤ 1728)
      dsimp only [B, d3, S] at h1728 ⊢
      grind
    let P := 72 * A
    let Q := 72 * B
    have hP2 : 729 * S ≤ P * P := by dsimp only [P]; grind
    have hQ2 : Q * Q ≤ 676 * S := by dsimp only [Q]; grind
    have hPQ_sq : (27 * Q) * (27 * Q) ≤ (26 * P) * (26 * P) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hQ2 (by decide : (0 : Int) ≤ 729)
      have h2 := Int.mul_le_mul_of_nonneg_left hP2 (by decide : (0 : Int) ≤ 676)
      grind
    have hPQ : 27 * Q ≤ 26 * P :=
      le_of_sq_le_sq (by dsimp only [Q]; omega) (by dsimp only [P]; omega) hPQ_sq
    have hlin : P ≤ 27 * (P - Q) := by omega
    have hPQ_gt : 0 < P - Q := by dsimp only [P] at hlin; omega
    have hsq : P * P ≤ (27 * (P - Q)) * (27 * (P - Q)) :=
      Int.mul_le_mul hlin hlin (by dsimp only [P]; omega) (by omega)
    have h729 : 729 * S ≤ 729 * ((P - Q) * (P - Q)) := by grind
    have hres := mul_le_cancel_left_pos (by decide : (0 : Int) < 729) h729
    have hdot_eq : dot4 u v = A - B := by unfold dot4; dsimp only [A, B, d3]; omega
    rw [hdot_eq]
    refine ⟨by dsimp only [P, Q] at hPQ_gt; omega, ?_⟩
    dsimp only [P, Q, S] at hres
    grind

-- ===========================================================================
-- Section 6: Axiom audit (every theorem checked under standard axioms only)
-- ===========================================================================

#print axioms d6_projective_tammes_one_fifth
#print axioms peres24_r4_projective_tammes_half
#print axioms peres24_g9_packing_one_ninth
#print axioms noncentral_dkappa_k4_forces_c_zero
#print axioms noncentral_dkappa_k3_threshold
#print axioms noncentral_dkappa_k2_threshold_and_witness
#print axioms noncentral_dkappa_k2_witness
#print axioms cube_cones_cover_z3
#print axioms noncentral_dkappa_six_cube_cones_cover_gap
#print axioms tetra_cones_cover_z3
#print axioms tetrahedron_4cone_counterexample_above_k3_over_4
#print axioms noncentral_dkappa_four_tetra_cones_cover_gap
