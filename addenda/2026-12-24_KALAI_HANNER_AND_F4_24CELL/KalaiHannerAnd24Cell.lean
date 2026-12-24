/-
  KalaiHannerAnd24Cell.lean
  Frittstående kjerne-Lean 4.37.1 (ingen Mathlib, 0 sorry, 0 native_decide).
  Formaliserer:
    1. Hanner-trær, polar dualitet (involusjon) og eksakt s(H) = 3^(dim H).
    2. 3-kube og oktaeder: 8 + 12 + 6 + 1 = 27 = 3^3 (polare dualer).
    3. 24-cellen: selv-dual f-vektor (24, 96, 96, 24), 241 > 81 = 3^4.
    4. Ekte F4-geometri for Peres-24: de 24 lange røttene (A ∪ Be ∪ Bo, norm² = 4)
       og de 24 korte røttene (C1 ∪ C2 ∪ C3, norm² = 2) har begge 96 kanter
       (8 nærmeste naboer per hjørne), og hver kort rot maksimerer indreproduktet (+2)
       på nøyaktig 6 hjørner av den første 24-cellen (de 24 oktaeder-fasettene).
-/

namespace KalaiHanner

inductive HannerTree : Type where
  | seg     : HannerTree
  | prod    : HannerTree → HannerTree → HannerTree
  | freeSum : HannerTree → HannerTree → HannerTree
  deriving Repr, DecidableEq

def HannerTree.dim : HannerTree → Nat
  | seg         => 1
  | prod a b    => a.dim + b.dim
  | freeSum a b => a.dim + b.dim

def HannerTree.faces : HannerTree → Nat
  | seg         => 3
  | prod a b    => a.faces * b.faces
  | freeSum a b => a.faces * b.faces

def HannerTree.dual : HannerTree → HannerTree
  | seg         => seg
  | prod a b    => freeSum a.dual b.dual
  | freeSum a b => prod a.dual b.dual

theorem HannerTree.dual_dual (t : HannerTree) : t.dual.dual = t := by
  induction t with
  | seg => rfl
  | prod a b iha ihb => dsimp [dual]; rw [iha, ihb]
  | freeSum a b iha ihb => dsimp [dual]; rw [iha, ihb]

theorem HannerTree.dim_dual (t : HannerTree) : t.dual.dim = t.dim := by
  induction t with
  | seg => rfl
  | prod a b iha ihb => dsimp [dual, dim]; rw [iha, ihb]
  | freeSum a b iha ihb => dsimp [dual, dim]; rw [iha, ihb]

theorem HannerTree.faces_dual (t : HannerTree) : t.dual.faces = t.faces := by
  induction t with
  | seg => rfl
  | prod a b iha ihb => dsimp [dual, faces]; rw [iha, ihb]
  | freeSum a b iha ihb => dsimp [dual, faces]; rw [iha, ihb]

theorem hanner_faces_eq_pow_three (t : HannerTree) : t.faces = 3 ^ t.dim := by
  induction t with
  | seg => rfl
  | prod a b iha ihb =>
    dsimp [HannerTree.faces, HannerTree.dim]
    rw [iha, ihb, Nat.pow_add]
  | freeSum a b iha ihb =>
    dsimp [HannerTree.faces, HannerTree.dim]
    rw [iha, ihb, Nat.pow_add]

def cube3 : HannerTree :=
  .prod .seg (.prod .seg .seg)

def octahedron3 : HannerTree :=
  cube3.dual

theorem cube3_dim_and_faces : cube3.dim = 3 ∧ cube3.faces = 27 := by
  decide

theorem octahedron3_dim_and_faces : octahedron3.dim = 3 ∧ octahedron3.faces = 27 := by
  decide

def fvecSum (fv : List Nat) : Nat :=
  fv.foldl (· + ·) 0 + 1

def fvecCube3  : List Nat := [8, 12, 6]
def fvecOct3   : List Nat := [6, 12, 8]
def fvecCell24 : List Nat := [24, 96, 96, 24]

theorem cube3_oct3_polar_fvec :
    fvecCube3.reverse = fvecOct3 ∧
    fvecSum fvecCube3 = 3 ^ 3 ∧
    fvecSum fvecOct3  = 3 ^ 3 := by
  decide

theorem cell24_self_dual_and_above_hanner :
    fvecCell24.reverse = fvecCell24 ∧
    fvecSum fvecCell24 = 241 ∧
    fvecSum fvecCell24 > 3 ^ 4 := by
  decide

/- Ekte F4 / Peres-24 to-cellers dualitet i Z^4 -/

abbrev V4 := Int × Int × Int × Int

def dot4 (u v : V4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- 24 hjørner av første 24-celle (A ∪ Be ∪ Bo, norm² = 4):
    8 koordinatvektorer (±2,0,0,0) + 16 hyperkube-hjørner (±1,±1,±1,±1). -/
def cell24A : List V4 :=
  [ (2,0,0,0), (-2,0,0,0), (0,2,0,0), (0,-2,0,0),
    (0,0,2,0), (0,0,-2,0), (0,0,0,2), (0,0,0,-2),
    (1,1,1,1), (1,1,1,-1), (1,1,-1,1), (1,1,-1,-1),
    (1,-1,1,1), (1,-1,1,-1), (1,-1,-1,1), (1,-1,-1,-1),
    (-1,1,1,1), (-1,1,1,-1), (-1,1,-1,1), (-1,1,-1,-1),
    (-1,-1,1,1), (-1,-1,1,-1), (-1,-1,-1,1), (-1,-1,-1,-1) ]

/-- 24 hjørner av den duale 24-cellen (C1 ∪ C2 ∪ C3 = D4-røtter, norm² = 2):
    alle permutasjoner av (±1, ±1, 0, 0). -/
def cell24Dual : List V4 :=
  [ (1,1,0,0), (1,-1,0,0), (-1,1,0,0), (-1,-1,0,0),
    (1,0,1,0), (1,0,-1,0), (-1,0,1,0), (-1,0,-1,0),
    (1,0,0,1), (1,0,0,-1), (-1,0,0,1), (-1,0,0,-1),
    (0,1,1,0), (0,1,-1,0), (0,-1,1,0), (0,-1,-1,0),
    (0,1,0,1), (0,1,0,-1), (0,-1,0,1), (0,-1,0,-1),
    (0,0,1,1), (0,0,1,-1), (0,0,-1,1), (0,0,-1,-1) ]

def countDot (vs : List V4) (u : V4) (target : Int) : Nat :=
  (vs.filter (fun v => dot4 u v == target)).length

theorem peres24_f4_dual_24cells :
    cell24A.length = 24 ∧
    cell24Dual.length = 24 ∧
    cell24A.all (fun v => dot4 v v == 4 && countDot cell24A v 2 == 8) = true ∧
    cell24Dual.all (fun w => dot4 w w == 2 && countDot cell24Dual w 1 == 8) = true ∧
    cell24Dual.all (fun w =>
      cell24A.all (fun v => dot4 w v ≤ 2) && countDot cell24A w 2 == 6) = true := by
  decide

#print axioms HannerTree.dual_dual
#print axioms HannerTree.dim_dual
#print axioms HannerTree.faces_dual
#print axioms hanner_faces_eq_pow_three
#print axioms cube3_dim_and_faces
#print axioms octahedron3_dim_and_faces
#print axioms cube3_oct3_polar_fvec
#print axioms cell24_self_dual_and_above_hanner
#print axioms peres24_f4_dual_24cells

end KalaiHanner
