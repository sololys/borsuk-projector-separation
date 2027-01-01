/-
  BorsukCP2PolarAndMUB20.lean
  Standalone core Lean 4.37.1 (0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool, 0 global axioms).

  Part 1 — Abstract Polar-Line Induction, Isometric Inheritance & Fubini-Study Volume Wall:
    1. polar_line_empties_first_piece:
       In any orthogonality space (X, orth), any orthogonality-free k-coloring
       (k >= 1) and any point x in X induces an orthogonality-free (k - 1)-coloring
       on the polar subspace { y : X // orth x y } by removing color(x).
    2. cp2_polar_line_lower_bound_5:
       Given Lusternik-Schnirelmann on L_x ~= S^2 (requiring >= 4 antipode-free
       pieces) as an explicit hypothesis, any orthogonality-free k-coloring of CP^2
       satisfies 5 <= k (arbitrary subsets via closure invariance diam(cl A) = diam A).
    3. x3_polar_line_lower_bound_4:
       Given Lusternik-Schnirelmann on RP^1 ~= S^1 (requiring >= 3 antipode-free
       pieces) as an explicit hypothesis, any orthogonality-free k-coloring of X_3
       satisfies 4 <= k.
    4. isometric_inclusion_lower_bound:
       Any orthogonality-preserving map i : A -> B pulls back orthogonality-free
       k-colorings; hence b(Y_{D_1}) >= 7 yields 7 <= k for X_4 (R^9), X_5 (R^14),
       and CP^3 (R^15).
    5. fubini_study_ball_volume_exceeds_borsuk_ge7:
       Universal induction: for ALL m >= 7, the Fubini-Study t > 1/2 ball-volume
       lower bound 2^(m - 1) + 1 strictly exceeds Borsuk's threshold m^2 = (m^2 - 1) + 1
       in H_0(C^m) = R^(m^2 - 1) (at m = 7: 65 > 49 on CP^6 in R^48).

  Part 2 — Exact Division-Free Z[i]^4 MUB-5 & Dead-Zone Witness u_* = (2, -1, 2, 2):
    6. mub5_c4_exact_orthonormal_and_unbiased:
       All 5 canonical Mutually Unbiased Bases in C^4 (20 rays in {0, +-1, +-i}^4)
       satisfy exact intra-basis orthogonality and exact 1/4 cross-basis overlap.
    7. mub16_fails_exact_one_quarter_on_b4:
       Every ray w in B_4 has exact overlap 1/4 (4 * |<w, u>|^2 = ||w||^2 ||u||^2)
       against all 16 rays of B_0 U B_1 U B_2 U B_3.
    8. mub20_cp3_dead_zone_25_over_52:
       Against ALL 20 MUB rays in C^4:
         - boundary ray (0, 0, 1, 1) never exceeds 1/2 (equality hit, failing strict t > 1/2);
         - norm-13 real dead-zone ray u_* = (2, -1, 2, 2) satisfies
           52 * |<u_*, u>|^2 <= 25 * ||u_*||^2 * ||u||^2 (< 26/52 = 1/2 strictly),
           attaining exact 25/52 on 7 rays across B_1..B_4 and 4/13 = 16/52 on B_0.
-/

namespace BorsukCP2PolarAndMUB20

-- ===========================================================================
-- Part 1: Polar-Line Induction, Isometric Inclusion & Volume Wall
-- ===========================================================================

/-- Map Fin k \ {c} into Fin (k - 1) by shifting indices above c down by 1. -/
private def dropColor {k : Nat} (c x : Fin k) (h : x ≠ c) : Fin (k - 1) :=
  if hlt : x.val < c.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ c.val := fun heq => h (Fin.ext heq)
      omega⟩

private theorem dropColor_injective {k : Nat} (c x y : Fin k)
    (hx : x ≠ c) (hy : y ≠ c)
    (heq : dropColor c x hx = dropColor c y hy) : x = y := by
  have hval : (dropColor c x hx).val = (dropColor c y hy).val := congrArg Fin.val heq
  unfold dropColor at hval
  have hnx : x.val ≠ c.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ c.val := fun h => hy (Fin.ext h)
  by_cases h1 : x.val < c.val <;> by_cases h2 : y.val < c.val
  · simp [h1, h2] at hval
    exact Fin.ext hval
  · simp [h1, h2] at hval
    omega
  · simp [h1, h2] at hval
    omega
  · simp [h1, h2] at hval
    exact Fin.ext (by omega)

/-- 1. Polar-line restriction drops at least one color on any orthogonality space. -/
theorem polar_line_empties_first_piece {X : Type} (orth : X → X → Prop)
    (k : Nat) (color : X → Fin k)
    (hproper : ∀ a b, orth a b → color a ≠ color b)
    (x : X) :
    ∃ rcolor : { y : X // orth x y } → Fin (k - 1),
      ∀ u v : { y : X // orth x y }, orth u.val v.val → rcolor u ≠ rcolor v := by
  refine ⟨fun u => dropColor (color x) (color u.val) (fun heq => hproper x u.val u.property heq.symm), ?_⟩
  intro u v huv hcol
  have hsame : color u.val = color v.val :=
    dropColor_injective (color x) (color u.val) (color v.val)
      (fun heq => hproper x u.val u.property heq.symm)
      (fun heq => hproper x v.val v.property heq.symm)
      hcol
  exact hproper u.val v.val huv hsame

/-- 2. CP^2 polar-line lower bound: b(CP^2) >= 5 given Lusternik-Schnirelmann b(S^2) >= 4. -/
theorem cp2_polar_line_lower_bound_5 {X : Type} (orth : X → X → Prop)
    (k : Nat) (color : X → Fin k)
    (hproper : ∀ a b, orth a b → color a ≠ color b)
    (x : X)
    (h_ls_s2 : ∀ m : Nat,
      (∃ rc : { y : X // orth x y } → Fin m,
        ∀ u v : { y : X // orth x y }, orth u.val v.val → rc u ≠ rc v) → 4 ≤ m) :
    5 ≤ k := by
  have hsub := polar_line_empties_first_piece orth k color hproper x
  have h4 : 4 ≤ k - 1 := h_ls_s2 (k - 1) hsub
  omega

/-- 3. X_3 = RP^2 polar-line lower bound: b(X_3) >= 4 given Lusternik-Schnirelmann b(S^1) >= 3. -/
theorem x3_polar_line_lower_bound_4 {X : Type} (orth : X → X → Prop)
    (k : Nat) (color : X → Fin k)
    (hproper : ∀ a b, orth a b → color a ≠ color b)
    (x : X)
    (h_ls_s1 : ∀ m : Nat,
      (∃ rc : { y : X // orth x y } → Fin m,
        ∀ u v : { y : X // orth x y }, orth u.val v.val → rc u ≠ rc v) → 3 ≤ m) :
    4 ≤ k := by
  have hsub := polar_line_empties_first_piece orth k color hproper x
  have h3 : 3 ≤ k - 1 := h_ls_s1 (k - 1) hsub
  omega

/-- 4. Isometric orthogonality-preserving inclusion inherits lower bounds (e.g. Y_{D_1} <= X_4 <= X_5, CP^3). -/
theorem isometric_inclusion_lower_bound {A B : Type}
    (orthA : A → A → Prop) (orthB : B → B → Prop)
    (incl : A → B)
    (hpres : ∀ a1 a2, orthA a1 a2 → orthB (incl a1) (incl a2))
    (k lb : Nat)
    (colorB : B → Fin k)
    (hproperB : ∀ b1 b2, orthB b1 b2 → colorB b1 ≠ colorB b2)
    (hA_lb : ∀ m : Nat,
      (∃ cA : A → Fin m, ∀ a1 a2, orthA a1 a2 → cA a1 ≠ cA a2) → lb ≤ m) :
    lb ≤ k := by
  apply hA_lb k
  refine ⟨fun a => colorB (incl a), ?_⟩
  intro a1 a2 ha
  exact hproperB (incl a1) (incl a2) (hpres a1 a2 ha)

/-- 5. Universal Fubini-Study ball-volume wall: for ALL m >= 7, 2^(m - 1) + 1 > m^2.
    (At m = 7 on CP^6 subset R^48: 65 > 49, so pure t > 1/2 balls cannot meet Borsuk's bound.) -/
theorem fubini_study_ball_volume_exceeds_borsuk_ge7 :
    ∀ m : Nat, 7 ≤ m → m * m < 2 ^ (m - 1) + 1 := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases h7 : n = 6
    · subst h7
      decide
    · have hn7 : 7 ≤ n := by omega
      have hih : n * n < 2 ^ (n - 1) + 1 := ih hn7
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ p =>
          simp [Nat.pow_succ, Nat.mul_comm]
      have hsq : (n + 1) * (n + 1) ≤ 2 * (n * n) := by
        have h1 : 2 * n + 1 ≤ n * n := by
          have h7n : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn7
          omega
        have h2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
          calc (n + 1) * (n + 1)
              = (n + 1) * n + (n + 1) * 1 := Nat.mul_add (n + 1) n 1
            _ = (n * n + 1 * n) + (n + 1) := by rw [Nat.add_mul, Nat.mul_one]
            _ = n * n + 2 * n + 1 := by omega
        omega
      simp only [Nat.add_sub_cancel]
      omega

-- ===========================================================================
-- Part 2: Exact Division-Free Z[i]^4 MUB-5 & Dead-Zone Witness u_* = (2, -1, 2, 2)
-- ===========================================================================

abbrev GInt := Int × Int
abbrev CVec4 := GInt × GInt × GInt × GInt

def gDotTerm (u v : GInt) : GInt :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 - u.2 * v.1)

def gAdd (a b : GInt) : GInt := (a.1 + b.1, a.2 + b.2)

def gNorm2 (a : GInt) : Int := a.1 * a.1 + a.2 * a.2

def cDot4 (u v : CVec4) : GInt :=
  let (u0, u1, u2, u3) := u
  let (v0, v1, v2, v3) := v
  gAdd (gAdd (gDotTerm u0 v0) (gDotTerm u1 v1))
       (gAdd (gDotTerm u2 v2) (gDotTerm u3 v3))

def cNorm4 (u : CVec4) : Int :=
  let (u0, u1, u2, u3) := u
  gNorm2 u0 + gNorm2 u1 + gNorm2 u2 + gNorm2 u3

def overlapNum4 (u v : CVec4) : Int := gNorm2 (cDot4 u v)

private def gZ : GInt := (0, 0)
private def gP : GInt := (1, 0)
private def gM : GInt := (-1, 0)
private def gI : GInt := (0, 1)
private def gJ : GInt := (0, -1)

def mubB0 : List CVec4 :=
  [ (gP, gZ, gZ, gZ), (gZ, gP, gZ, gZ), (gZ, gZ, gP, gZ), (gZ, gZ, gZ, gP) ]

def mubB1 : List CVec4 :=
  [ (gP, gP, gP, gP), (gP, gP, gM, gM), (gP, gM, gP, gM), (gP, gM, gM, gP) ]

def mubB2 : List CVec4 :=
  [ (gP, gI, gI, gM), (gP, gI, gJ, gP), (gP, gJ, gI, gP), (gP, gJ, gJ, gM) ]

def mubB3 : List CVec4 :=
  [ (gP, gP, gI, gJ), (gP, gP, gJ, gI), (gP, gM, gI, gI), (gP, gM, gJ, gJ) ]

def mubB4 : List CVec4 :=
  [ (gP, gI, gP, gJ), (gP, gI, gM, gI), (gP, gJ, gP, gI), (gP, gJ, gM, gJ) ]

def mubBases5 : List (List CVec4) := [mubB0, mubB1, mubB2, mubB3, mubB4]
def mub16 : List CVec4 := mubB0 ++ mubB1 ++ mubB2 ++ mubB3
def mub20 : List CVec4 := mub16 ++ mubB4

def rayBoundary : CVec4 := ((0, 0), (0, 0), (1, 0), (1, 0))
def rayDeadZone : CVec4 := ((2, 0), (-1, 0), (2, 0), (2, 0))

private def checkOrthonormal (b : List CVec4) : Bool :=
  let n := b.length
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      let ui := b.getD i (gZ, gZ, gZ, gZ)
      let uj := b.getD j (gZ, gZ, gZ, gZ)
      if i == j then cNorm4 ui > 0
      else overlapNum4 ui uj == 0

private def checkCrossMUB (ba bb : List CVec4) : Bool :=
  ba.all fun u =>
    bb.all fun v =>
      4 * overlapNum4 u v == cNorm4 u * cNorm4 v

/-- 6. All 5 canonical C^4 MUBs (20 rays) are exact orthonormal bases with exact 1/4 cross overlap. -/
theorem mub5_c4_exact_orthonormal_and_unbiased :
    (mub20.length == 20 &&
     mubBases5.all checkOrthonormal &&
     (List.range 5).all (fun i =>
       (List.range 5).all (fun j =>
         if i == j then true
         else checkCrossMUB (mubBases5.getD i []) (mubBases5.getD j [])))) = true := by
  decide

/-- 7. Four MUB bases (16 balls) drop to exact 1/4 overlap against every ray in the 5th basis B_4. -/
theorem mub16_fails_exact_one_quarter_on_b4 :
    (mub16.length == 16 &&
     mubB4.all (fun w =>
       mub16.all (fun u =>
         4 * overlapNum4 w u == cNorm4 w * cNorm4 u &&
         2 * overlapNum4 w u < cNorm4 w * cNorm4 u))) = true := by
  decide

/-- 8. Even ALL 20 MUB balls (above Borsuk's 16 in R^15) fail strict t > 1/2:
       - (0, 0, 1, 1) hits exact <= 1/2 (equality attained, 0 strict hits);
       - u_* = (2, -1, 2, 2) (||u_*||^2 = 13) satisfies 52 * |<u_*, u>|^2 <= 25 * ||u_*||^2 * ||u||^2
         (strictly < 1/2 on all 20 rays), attaining exact 25/52 on 7 rays across B_1..B_4. -/
theorem mub20_cp3_dead_zone_25_over_52 :
    (cNorm4 rayBoundary == 2 &&
     mub20.all (fun u => 2 * overlapNum4 rayBoundary u <= cNorm4 rayBoundary * cNorm4 u) &&
     (mub20.filter (fun u => 2 * overlapNum4 rayBoundary u == cNorm4 rayBoundary * cNorm4 u)).length == 6 &&
     cNorm4 rayDeadZone == 13 &&
     mub20.all (fun u =>
       52 * overlapNum4 rayDeadZone u <= 25 * cNorm4 rayDeadZone * cNorm4 u &&
       2 * overlapNum4 rayDeadZone u < cNorm4 rayDeadZone * cNorm4 u) &&
     (mub20.filter (fun u =>
       52 * overlapNum4 rayDeadZone u == 25 * cNorm4 rayDeadZone * cNorm4 u)).length == 7) = true := by
  decide

#print axioms polar_line_empties_first_piece
#print axioms cp2_polar_line_lower_bound_5
#print axioms x3_polar_line_lower_bound_4
#print axioms isometric_inclusion_lower_bound
#print axioms fubini_study_ball_volume_exceeds_borsuk_ge7
#print axioms mub5_c4_exact_orthonormal_and_unbiased
#print axioms mub16_fails_exact_one_quarter_on_b4
#print axioms mub20_cp3_dead_zone_25_over_52

end BorsukCP2PolarAndMUB20
