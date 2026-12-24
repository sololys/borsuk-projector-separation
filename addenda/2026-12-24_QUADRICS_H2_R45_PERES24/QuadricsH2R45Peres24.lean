/-
  QuadricsH2R45Peres24.lean
  Standalone core Lean 4.37.1 (0 Mathlib, 0 sorry, 0 native_decide).
  Formalizes:
    1. Peres-24 (V_24 subset {-1,0,1}^4) and the 9D Walsh lift under G_9.
    2. H_2 (+) H_2 (order 2 in 9D) and Faraday R_45 (+) R_45 (order 4 in 9D via Q(-u)=Q(u)),
       both preserving G_9, fixing h_1, and swapping primary <-> dual 24-cell bijectively.
    3. Half-twist I_2 (+) H_2: 8 rays stay in Peres-24 (A u C_1), 8 land at norm^2 = 3
       (C_2 u C_3 -> Pi_4^B), and 8 land at norm^2 = 6 (B_e u B_o).
    4. Exact Peres-24 K_4 total (24) and all 6 classical quadrics at c = 0 and c = Tr(H)/4
       (including dual 24-cell jump B_e,B_o -> C_2,C_3 on Elliptic Paraboloid and 0 rays on
       Parabolic Cylinder at c = 1/4).
    5. Universal torus 3x3 determinant identity det(M_torus) = -4 * R^4 independent of r.
-/

namespace QuadricsH2R45

abbrev V4 := Int × Int × Int × Int
abbrev V9 := Int × Int × Int × Int × Int × Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def norm4 (u : V4) : Int := dot4 u u

def peres24 : List V4 :=
  [ -- A (4)
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    -- B_e (4) and B_o (4)
    (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    (1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (1, -1, -1, -1),
    -- C_1, C_2, C_3 (12)
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0) ]

/-- 9D Walsh lift z(v) = (h1, h2, h3, Q12, Q13, Q14, Q23, Q24, Q34) for ||v||^2 in {1, 2, 4}. -/
def lift9 (v : V4) : V9 :=
  let (x, y, z, w) := v
  let n := norm4 v
  let s := if n == 1 then 4 else if n == 2 then 2 else 1
  let q11 := s * x * x - 1
  let q22 := s * y * y - 1
  let q33 := s * z * z - 1
  let q44 := s * w * w - 1
  let h1 := (q11 + q22 - q33 - q44) / 2
  let h2 := (q11 - q22 + q33 - q44) / 2
  let h3 := (q11 - q22 - q33 + q44) / 2
  (h1, h2, h3, s * x * y, s * x * z, s * x * w, s * y * z, s * y * w, s * z * w)

def g9Dot (a b : V9) : Int :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9) := b
  a1 * b1 + a2 * b2 + a3 * b3 +
  2 * (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8 + a9 * b9)

def reduceEven (v : V4) : V4 :=
  let (x, y, z, w) := v
  if x % 2 == 0 && y % 2 == 0 && z % 2 == 0 && w % 2 == 0 then
    (x / 2, y / 2, z / 2, w / 2)
  else v

def opH2 (v : V4) : V4 :=
  let (x, y, z, w) := v
  reduceEven (x + y, x - y, z + w, z - w)

def opR45 (v : V4) : V4 :=
  let (x, y, z, w) := v
  reduceEven (x - y, x + y, z - w, z + w)

def opHalf (v : V4) : V4 :=
  let (x, y, z, w) := v
  (x, y, z + w, z - w)

def isPrimary (v : V4) : Bool :=
  let n := norm4 v
  n == 1 || n == 4

def isDual (v : V4) : Bool :=
  norm4 v == 2

/-- 1. H_2 (+) H_2: preserves G_9, fixes h_1, swaps primary <-> dual 24-cell, order 2 in 9D. -/
theorem h2_preserves_g9_h1_order2 :
    peres24.all (fun u =>
      let u1 := opH2 u
      let zu := lift9 u
      let z1 := lift9 u1
      let z2 := lift9 (opH2 u1)
      let (h1, _h2, _h3, q12, _q13, _q14, _q23, _q24, q34) := zu
      let (h1', h2', h3', _q12', _q13', _q14', _q23', _q24', _q34') := z1
      (if isPrimary u then isDual u1 else isPrimary u1) &&
      h1' == h1 &&
      h2' == q12 + q34 &&
      h3' == q12 - q34 &&
      z2 == zu &&
      peres24.all (fun v => g9Dot z1 (lift9 (opH2 v)) == g9Dot zu (lift9 v))) = true := by
  decide

/-- 2. R_45 (+) R_45: preserves G_9, fixes h_1, swaps primary <-> dual, flips signs at step 2, order 4 in 9D. -/
theorem r45_preserves_g9_h1_order4 :
    peres24.all (fun u =>
      let zu := lift9 u
      let u1 := opR45 u
      let u2 := opR45 u1
      let u3 := opR45 u2
      let u4 := opR45 u3
      let z1 := lift9 u1
      let z2 := lift9 u2
      let z4 := lift9 u4
      let (h1, h2, h3, q12, _q13, _q14, _q23, _q24, q34) := zu
      let (h1_1, h2_1, h3_1, _q12_1, _q13_1, _q14_1, _q23_1, _q24_1, _q34_1) := z1
      let (h1_2, h2_2, h3_2, q12_2, _q13_2, _q14_2, _q23_2, _q24_2, q34_2) := z2
      (if isPrimary u then isDual u1 else isPrimary u1) &&
      h1_1 == h1 &&
      h2_1 == -(q12 + q34) &&
      h3_1 == -(q12 - q34) &&
      h1_2 == h1 && h2_2 == -h2 && h3_2 == -h3 && q12_2 == -q12 && q34_2 == -q34 &&
      z4 == zu &&
      peres24.all (fun v => g9Dot z1 (lift9 (opR45 v)) == g9Dot zu (lift9 v))) = true := by
  decide

/-- 3. Half-twist I_2 (+) H_2 splits Peres-24 into 8 kept (A u C_1) + 8 (norm^2=3, C_2 u C_3) + 8 (norm^2=6, B_e u B_o). -/
theorem half_twist_8_8_8_split :
    let imgs := peres24.map opHalf
    let nKeep := (imgs.filter (fun v => let r := reduceEven v; norm4 r == 1 || norm4 r == 2)).length
    let n3    := (imgs.filter (fun v => norm4 v == 3)).length
    let n6    := (imgs.filter (fun v => norm4 v == 6)).length
    nKeep == 8 && n3 == 8 && n6 == 8 := by
  decide

/-- 4. The six classical quadrics on Peres-24 (a=b=c=r=p=1). -/
def qD1 (v : V4) : Int :=
  let (x, y, z, w) := v; x * x + y * y - z * z - w * w

def qHypParab (v : V4) : Int :=
  let (x, y, z, w) := v; -2 * x * x + 2 * y * y - 2 * z * w

def qSphere (v : V4) : Int :=
  let (x, y, z, w) := v; x * x + y * y + z * z - w * w

def qEllParab (v : V4) : Int :=
  let (x, y, z, w) := v; 2 * x * x + 2 * y * y - 2 * z * w

def qCone (v : V4) : Int :=
  let (x, y, z, _w) := v; x * x + y * y - z * z

def qParabCyl (v : V4) : Int :=
  let (x, _y, z, w) := v; x * x - 2 * z * w

/-- Total structural counter for unordered orthogonal K_4 tetrads (0 index panics). -/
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

/-- 4a. Peres-24 has exactly 24 maximal orthogonal K_4 tetrads. -/
theorem peres24_total_k4_is_24 : countK4 peres24 = 24 := by
  decide

/-- 4b. Complete 6-quadric table at c = 0 and c = Tr(H)/4, including primary -> dual 24-cell jump. -/
theorem quadrics_c0_and_trace_level_table :
    let d1_0    := peres24.filter (fun v => qD1 v == 0)
    let hp_0    := peres24.filter (fun v => qHypParab v == 0)
    let sp_0    := peres24.filter (fun v => qSphere v == 0)
    let sp_tr   := peres24.filter (fun v => 2 * qSphere v == norm4 v)
    let ep_0    := peres24.filter (fun v => qEllParab v == 0)
    let ep_tr   := peres24.filter (fun v => qEllParab v == norm4 v)
    let cn_0    := peres24.filter (fun v => qCone v == 0)
    let cn_tr   := peres24.filter (fun v => 4 * qCone v == norm4 v)
    let pc_0    := peres24.filter (fun v => qParabCyl v == 0)
    let pc_tr   := peres24.filter (fun v => 4 * qParabCyl v == norm4 v)
    d1_0.length == 16 && countK4 d1_0 == 12 &&
    hp_0.length == 4  && countK4 hp_0 == 1  &&
    countK4 sp_0 == 0 && sp_tr.length == 8 && countK4 sp_tr == 2 && sp_tr.all isPrimary &&
    countK4 ep_0 == 0 && ep_tr.length == 9 && countK4 ep_tr == 2 && ep_tr.all isDual &&
    countK4 cn_0 == 0 && cn_tr.length == 8 && countK4 cn_tr == 2 && cn_tr.all isPrimary &&
    countK4 pc_0 == 0 && pc_tr.length == 0 := by
  decide

/-- 5. Universal torus 3x3 determinant: det(M_torus) = -4 * R^4 independent of tube radius r. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def detTorus (R r : Int) : Int :=
  let s := R * R + r * r
  let d := R * R - r * r
  det3 1 1 (-s) 1 1 d (-s) d (d * d)

theorem torus_det_exact (R r : Int) :
    detTorus R r = -4 * (R * R) * (R * R) := by
  dsimp [detTorus, det3]
  grind

end QuadricsH2R45
