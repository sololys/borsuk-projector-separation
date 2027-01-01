/-
  BorsukCP2PolarAndMUB20.lean (v4.2.1)
  Standalone core Lean 4.37.1 (0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool, 0 global axioms).

  Part 1 — Non-Vacuous Closed-Cover Polar-Line Induction, Isometric Inheritance & Volume Wall:
    1. polar_line_empties_first_piece:
       In any orthogonality space (X, orth) equipped with closure (isClosed, cl) and a
       closure-invariant strict-diameter predicate strictDiam (diam(cl S) = diam(S) < sqrt(2)),
       any k-piece cover by strict-diameter sets induces a (k - 1)-piece CLOSED
       orthogonality-free cover of the polar subspace L_x = { y : X // orth x y }.
    2. cp2_polar_line_lower_bound_5:
       Given Lusternik-Schnirelmann on L_x ~= S^2 for CLOSED antipode-free covers (4 <= m)
       as an explicit non-vacuous hypothesis, any strict-diameter k-cover of CP^2 satisfies 5 <= k.
    3. x3_polar_line_lower_bound_4:
       Given Lusternik-Schnirelmann on L_x ~= RP^1 ~= S^1 for CLOSED antipode-free covers
       (3 <= m) as an explicit non-vacuous hypothesis, any strict-diameter k-cover of X_3
       satisfies 4 <= k.
    4. isometric_inclusion_lower_bound:
       Any continuous orthogonality-preserving map incl : A -> B pulls back closed
       orthogonality-free k-covers from B to A (and hence arbitrary strict-diameter k-covers
       via closure); b(Y_{D_1}) >= 7 yields 7 <= k for X_4 (R^9), X_5 (R^14), and CP^3 (R^15).
    5. fubini_study_ball_volume_exceeds_borsuk_ge7:
       Universal induction: for ALL m >= 7, the Fubini-Study t > 1/2 ball-volume
       lower bound 2^(m - 1) + 1 strictly exceeds Borsuk's threshold m^2 = (m^2 - 1) + 1
       in H_0(C^m) = R^(m^2 - 1) (at m = 7: 65 > 49 on CP^6 in R^48).

  Part 2 — Exact Division-Free Z[i]^4 MUB-5, Dead-Zone u_* = (2, -1, 2, 2) & 15D Tight Frame:
    6. mub5_c4_exact_orthonormal_and_unbiased:
       All 5 canonical Mutually Unbiased Bases in C^4 (explicit 5 x 4 = 20 rays in {0, +-1, +-i}^4)
       satisfy exact intra-basis orthogonality and exact 1/4 cross-basis overlap.
    7. mub16_fails_exact_one_quarter_on_b4:
       Every ray w in B_4 (length 4) has exact overlap 1/4 (4 * |<w, u>|^2 = ||w||^2 ||u||^2)
       against all 16 rays of B_0 U B_1 U B_2 U B_3.
    8. mub20_cp3_dead_zone_25_over_52:
       Against ALL 20 MUB rays in C^4:
         - boundary ray (0, 0, 1, 1) never exceeds 1/2 (6 ties at 1/2, 0 strict hits);
         - norm-13 real dead-zone ray u_* = (2, -1, 2, 2) satisfies
           52 * |<u_*, u>|^2 <= 25 * ||u_*||^2 * ||u||^2 (< 26/52 = 1/2 strictly),
           attaining exact 25/52 on 7 rays across B_1..B_4 and 4/13 = 16/52 on B_0.
    9. mub20_h0_c4_tight_frame_15d:
       With division-free scaling s(v) * ||v||^2 = 4, the 20 lifted traceless projectors
       Z(v) = s(v) v v^dagger - I_4 in H_0(C^4) satisfy tr(Z(v)) = 0, ||Z(v)||_F^2 = 12,
       and the exact 15D 2-design tight-frame identity across all 15 x 15 orthogonal
       basis pairs E_k, E_l of H_0(C^4):
         sum_{j=1}^{20} <Z(v_j), E_k>_F * <Z(v_j), E_l>_F = 16 * ||E_k||_F^2 * delta_{kl}.
   10. tight_frame_5basis_floor_below_sqrt_3_80:
       Exact rational counter-vector to the sign-dropped claim max x_j >= 1/4 + sqrt(3/80):
       three bases (22, 22, 6, 0)/50 and two bases (22, 22, 5, 1)/50 satisfy sum = 1 per basis,
       sum x_j^2 = 2, and sum (x_j - 1/4)^2 = 3/4 identically, yet max x_j = 11/25 = 0.44
       satisfies 5 * (4 * 22 - 50)^2 = 7220 < 7500 = 3 * 50^2 (i.e. (11/25 - 1/4)^2 < 3/80).
-/

namespace BorsukCP2PolarAndMUB20

-- ===========================================================================
-- Part 1: Non-Vacuous Closed-Cover Polar-Line Induction, Inclusion & Volume Wall
-- ===========================================================================

/-- Subspace closed predicate on the polar subspace { y : X // orth x y }. -/
def isClosedSub {X : Type} (orth : X → X → Prop) (x : X)
    (isClosed : (X → Prop) → Prop) (P : { y : X // orth x y } → Prop) : Prop :=
  ∃ S : X → Prop, isClosed S ∧ ∀ u : { y : X // orth x y }, P u ↔ S u.val

/-- Map Fin k \ {c} into Fin (k - 1) by shifting indices above c down by 1. -/
private def dropColor {k : Nat} (c x : Fin k) (h : x ≠ c) : Fin (k - 1) :=
  if hlt : x.val < c.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ c.val := fun heq => h (Fin.ext heq)
      omega⟩

/-- Map Fin (k - 1) into Fin k \ {c} by shifting indices >= c up by 1. -/
private def liftColor {k : Nat} (c : Fin k) (j : Fin (k - 1)) : Fin k :=
  if hlt : j.val < c.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val + 1, by omega⟩

private theorem liftColor_dropColor {k : Nat} (c x : Fin k) (h : x ≠ c) :
    liftColor c (dropColor c x h) = x := by
  have hne : x.val ≠ c.val := fun heq => h (Fin.ext heq)
  unfold dropColor liftColor
  by_cases hlt : x.val < c.val
  · simp [hlt]
  · have hge : ¬ (x.val - 1 < c.val) := by omega
    simp [hlt, hge]
    apply Fin.ext
    dsimp
    omega

/-- 1. Polar-line restriction over closed covers: any strict-diameter k-cover of X induces
       a CLOSED (k - 1)-piece orthogonality-free cover of L_x = { y : X // orth x y }. -/
theorem polar_line_empties_first_piece {X : Type} (orth : X → X → Prop)
    (isClosed : (X → Prop) → Prop)
    (cl : (X → Prop) → (X → Prop))
    (strictDiam : (X → Prop) → Prop)
    (h_cl_sub : ∀ S y, S y → cl S y)
    (h_cl_closed : ∀ S, isClosed (cl S))
    (h_cl_diam : ∀ S, strictDiam S → strictDiam (cl S))
    (h_diam_orth : ∀ S a b, strictDiam S → S a → S b → ¬ orth a b)
    (k : Nat) (A : Fin k → X → Prop)
    (hcover : ∀ y : X, ∃ i : Fin k, A i y)
    (hdiam : ∀ i : Fin k, strictDiam (A i))
    (x : X) :
    1 ≤ k ∧
    ∃ G : Fin (k - 1) → { y : X // orth x y } → Prop,
      (∀ j, isClosedSub orth x isClosed (G j)) ∧
      (∀ u, ∃ j, G j u) ∧
      (∀ j u v, G j u → G j v → ¬ orth u.val v.val) := by
  rcases hcover x with ⟨i0, hi0⟩
  have hk : 1 ≤ k := by
    have hlt := i0.isLt
    omega
  refine ⟨hk, fun j u => cl (A (liftColor i0 j)) u.val, ?_, ?_, ?_⟩
  · intro j
    exact ⟨cl (A (liftColor i0 j)), h_cl_closed (A (liftColor i0 j)), fun _ => Iff.rfl⟩
  · intro u
    rcases hcover u.val with ⟨i, hi⟩
    have hne : i ≠ i0 := by
      intro heq
      subst heq
      exact h_diam_orth (cl (A i)) x u.val (h_cl_diam (A i) (hdiam i))
        (h_cl_sub (A i) x hi0) (h_cl_sub (A i) u.val hi) u.property
    refine ⟨dropColor i0 i hne, ?_⟩
    dsimp only
    rw [liftColor_dropColor i0 i hne]
    exact h_cl_sub (A i) u.val hi
  · intro j u v hu hv
    exact h_diam_orth (cl (A (liftColor i0 j))) u.val v.val
      (h_cl_diam (A (liftColor i0 j)) (hdiam (liftColor i0 j))) hu hv

/-- 2. CP^2 polar-line lower bound: b(CP^2) >= 5 for arbitrary strict-diameter covers,
       given the classical non-vacuous Lusternik-Schnirelmann theorem for CLOSED covers of S^2. -/
theorem cp2_polar_line_lower_bound_5 {X : Type} (orth : X → X → Prop)
    (isClosed : (X → Prop) → Prop)
    (cl : (X → Prop) → (X → Prop))
    (strictDiam : (X → Prop) → Prop)
    (h_cl_sub : ∀ S y, S y → cl S y)
    (h_cl_closed : ∀ S, isClosed (cl S))
    (h_cl_diam : ∀ S, strictDiam S → strictDiam (cl S))
    (h_diam_orth : ∀ S a b, strictDiam S → S a → S b → ¬ orth a b)
    (k : Nat) (A : Fin k → X → Prop)
    (hcover : ∀ y : X, ∃ i : Fin k, A i y)
    (hdiam : ∀ i : Fin k, strictDiam (A i))
    (x : X)
    (h_ls_s2_closed : ∀ m : Nat,
      (∃ G : Fin m → { y : X // orth x y } → Prop,
        (∀ j, isClosedSub orth x isClosed (G j)) ∧
        (∀ u, ∃ j, G j u) ∧
        (∀ j u v, G j u → G j v → ¬ orth u.val v.val)) → 4 ≤ m) :
    5 ≤ k := by
  have ⟨hk, hsub⟩ :=
    polar_line_empties_first_piece orth isClosed cl strictDiam
      h_cl_sub h_cl_closed h_cl_diam h_diam_orth k A hcover hdiam x
  have h4 : 4 ≤ k - 1 := h_ls_s2_closed (k - 1) hsub
  omega

/-- 3. X_3 = RP^2 polar-line lower bound: b(X_3) >= 4 for arbitrary strict-diameter covers,
       given the classical non-vacuous Lusternik-Schnirelmann theorem for CLOSED covers of S^1. -/
theorem x3_polar_line_lower_bound_4 {X : Type} (orth : X → X → Prop)
    (isClosed : (X → Prop) → Prop)
    (cl : (X → Prop) → (X → Prop))
    (strictDiam : (X → Prop) → Prop)
    (h_cl_sub : ∀ S y, S y → cl S y)
    (h_cl_closed : ∀ S, isClosed (cl S))
    (h_cl_diam : ∀ S, strictDiam S → strictDiam (cl S))
    (h_diam_orth : ∀ S a b, strictDiam S → S a → S b → ¬ orth a b)
    (k : Nat) (A : Fin k → X → Prop)
    (hcover : ∀ y : X, ∃ i : Fin k, A i y)
    (hdiam : ∀ i : Fin k, strictDiam (A i))
    (x : X)
    (h_ls_s1_closed : ∀ m : Nat,
      (∃ G : Fin m → { y : X // orth x y } → Prop,
        (∀ j, isClosedSub orth x isClosed (G j)) ∧
        (∀ u, ∃ j, G j u) ∧
        (∀ j u v, G j u → G j v → ¬ orth u.val v.val)) → 3 ≤ m) :
    4 ≤ k := by
  have ⟨hk, hsub⟩ :=
    polar_line_empties_first_piece orth isClosed cl strictDiam
      h_cl_sub h_cl_closed h_cl_diam h_diam_orth k A hcover hdiam x
  have h3 : 3 ≤ k - 1 := h_ls_s1_closed (k - 1) hsub
  omega

/-- 4. Continuous isometric orthogonality-preserving inclusion inherits closed-cover lower bounds
       (e.g. Y_{D_1} <= X_4 <= X_5 and Y_{D_1} <= X_4 <= CP^3 with lb = 7). -/
theorem isometric_inclusion_lower_bound {A B : Type}
    (orthA : A → A → Prop) (orthB : B → B → Prop)
    (isClosedA : (A → Prop) → Prop)
    (isClosedB : (B → Prop) → Prop)
    (clB : (B → Prop) → (B → Prop))
    (strictDiamB : (B → Prop) → Prop)
    (h_cl_sub : ∀ S y, S y → clB S y)
    (h_cl_closed : ∀ S, isClosedB (clB S))
    (h_cl_diam : ∀ S, strictDiamB S → strictDiamB (clB S))
    (h_diam_orth : ∀ S a b, strictDiamB S → S a → S b → ¬ orthB a b)
    (incl : A → B)
    (hcont : ∀ S, isClosedB S → isClosedA (fun a => S (incl a)))
    (hpres : ∀ a1 a2, orthA a1 a2 → orthB (incl a1) (incl a2))
    (k lb : Nat) (AB : Fin k → B → Prop)
    (hcoverB : ∀ y : B, ∃ i : Fin k, AB i y)
    (hdiamB : ∀ i : Fin k, strictDiamB (AB i))
    (hA_lb_closed : ∀ m : Nat,
      (∃ GA : Fin m → A → Prop,
        (∀ i, isClosedA (GA i)) ∧
        (∀ a, ∃ i, GA i a) ∧
        (∀ i a1 a2, GA i a1 → GA i a2 → ¬ orthA a1 a2)) → lb ≤ m) :
    lb ≤ k := by
  apply hA_lb_closed k
  refine ⟨fun i a => clB (AB i) (incl a), ?_, ?_, ?_⟩
  · intro i
    exact hcont (clB (AB i)) (h_cl_closed (AB i))
  · intro a
    rcases hcoverB (incl a) with ⟨i, hi⟩
    exact ⟨i, h_cl_sub (AB i) (incl a) hi⟩
  · intro i a1 a2 ha1 ha2 horth
    exact h_diam_orth (clB (AB i)) (incl a1) (incl a2)
      (h_cl_diam (AB i) (hdiamB i)) ha1 ha2 (hpres a1 a2 horth)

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
-- Part 2: Exact Division-Free Z[i]^4 MUB-5, Dead-Zone & 15D Tight Frame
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

/-- 6. All 5 canonical C^4 MUBs (explicit 5 x 4 = 20 rays) are exact orthonormal bases
       with exact 1/4 cross-basis overlap. -/
theorem mub5_c4_exact_orthonormal_and_unbiased :
    (mubBases5.length == 5 &&
     mubBases5.all (fun b => b.length == 4) &&
     mub20.length == 20 &&
     mubBases5.all checkOrthonormal &&
     (List.range 5).all (fun i =>
       (List.range 5).all (fun j =>
         if i == j then true
         else checkCrossMUB (mubBases5.getD i []) (mubBases5.getD j [])))) = true := by
  decide

/-- 7. Four MUB bases (16 balls) drop to exact 1/4 overlap against all 4 rays of B_4. -/
theorem mub16_fails_exact_one_quarter_on_b4 :
    (mub16.length == 16 &&
     mubB4.length == 4 &&
     mubB4.all (fun w =>
       mub16.all (fun u =>
         4 * overlapNum4 w u == cNorm4 w * cNorm4 u &&
         2 * overlapNum4 w u < cNorm4 w * cNorm4 u))) = true := by
  decide

/-- 8. Even ALL 20 MUB balls (above Borsuk's 16 in R^15) fail strict t > 1/2:
       - (0, 0, 1, 1) hits exact <= 1/2 (6 ties, 0 strict hits);
       - u_* = (2, -1, 2, 2) (||u_*||^2 = 13) satisfies 52 * |<u_*, u>|^2 <= 25 * ||u_*||^2 * ||u||^2
         (strictly < 1/2 on all 20 rays), attaining exact 25/52 on 7 rays across B_1..B_4. -/
theorem mub20_cp3_dead_zone_25_over_52 :
    (mub20.length == 20 &&
     cNorm4 rayBoundary == 2 &&
     mub20.all (fun u => 2 * overlapNum4 rayBoundary u <= cNorm4 rayBoundary * cNorm4 u) &&
     (mub20.filter (fun u => 2 * overlapNum4 rayBoundary u == cNorm4 rayBoundary * cNorm4 u)).length == 6 &&
     cNorm4 rayDeadZone == 13 &&
     mub20.all (fun u =>
       52 * overlapNum4 rayDeadZone u <= 25 * cNorm4 rayDeadZone * cNorm4 u &&
       2 * overlapNum4 rayDeadZone u < cNorm4 rayDeadZone * cNorm4 u) &&
     (mub20.filter (fun u =>
       52 * overlapNum4 rayDeadZone u == 25 * cNorm4 rayDeadZone * cNorm4 u)).length == 7) = true := by
  decide

/-- Division-free scaling factor s(v) satisfying s(v) * ||v||^2 = 4 on mub20. -/
def scale4 (u : CVec4) : Int :=
  if cNorm4 u == 1 then 4 else 1

/-- Real and imaginary parts of v_a * conj(v_b). -/
private def outerRe (a b : GInt) : Int := a.1 * b.1 + a.2 * b.2
private def outerIm (a b : GInt) : Int := a.2 * b.1 - a.1 * b.2

/-- Exact integer inner products <Z(v), E_k>_F for all 15 orthogonal Hermitian basis
    matrices E_0..E_14 of H_0(C^4):
      0..2  : Walsh diagonals (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1)  (||E_k||_F^2 = 4)
      3..8  : Real symmetric e_{ab} + e_{ba} for (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)  (||E_k||_F^2 = 2)
      9..14 : Imaginary Hermitian i*e_{ab} - i*e_{ba} for same 6 pairs               (||E_k||_F^2 = 2) -/
def lift15Proj (u : CVec4) : List Int :=
  let (u0, u1, u2, u3) := u
  let s := scale4 u
  let z0 := s * gNorm2 u0 - 1
  let z1 := s * gNorm2 u1 - 1
  let z2 := s * gNorm2 u2 - 1
  let z3 := s * gNorm2 u3 - 1
  [ z0 + z1 - z2 - z3,
    z0 - z1 + z2 - z3,
    z0 - z1 - z2 + z3,
    2 * s * outerRe u0 u1, 2 * s * outerRe u0 u2, 2 * s * outerRe u0 u3,
    2 * s * outerRe u1 u2, 2 * s * outerRe u1 u3, 2 * s * outerRe u2 u3,
    2 * s * outerIm u0 u1, 2 * s * outerIm u0 u2, 2 * s * outerIm u0 u3,
    2 * s * outerIm u1 u2, 2 * s * outerIm u1 u3, 2 * s * outerIm u2 u3 ]

def basis15Norm2 : List Int :=
  [4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private def traceZ (u : CVec4) : Int :=
  let (u0, u1, u2, u3) := u
  let s := scale4 u
  (s * gNorm2 u0 - 1) + (s * gNorm2 u1 - 1) + (s * gNorm2 u2 - 1) + (s * gNorm2 u3 - 1)

private def scaledFrobNorm4Z (u : CVec4) : Int :=
  let p := lift15Proj u
  let d0 := p.getD 0 0
  let d1 := p.getD 1 0
  let d2 := p.getD 2 0
  let offSq := (List.range 12).foldl (fun acc i =>
    let v := p.getD (i + 3) 0
    acc + v * v) 0
  d0 * d0 + d1 * d1 + d2 * d2 + 2 * offSq

private def frameGramEntry (projs : List (List Int)) (k l : Nat) : Int :=
  projs.foldl (fun acc p => acc + p.getD k 0 * p.getD l 0) 0

/-- 9. Exact 15D 2-design tight-frame identity for the 20 C^4 MUBs in H_0(C^4):
       - Division-free scaling s(v) * ||v||^2 = 4, tr(Z(v)) = 0, ||Z(v)||_F^2 = 12 (4 * 12 = 48);
       - Full 15 x 15 Gram check: sum_{j=1}^{20} <Z(v_j), E_k>_F <Z(v_j), E_l>_F = 16 ||E_k||_F^2 delta_{kl}. -/
theorem mub20_h0_c4_tight_frame_15d :
    (let projs := mub20.map lift15Proj
     mub20.length == 20 &&
     basis15Norm2.length == 15 &&
     mub20.all (fun u =>
       scale4 u * cNorm4 u == 4 &&
       traceZ u == 0 &&
       scaledFrobNorm4Z u == 48) &&
     (List.range 15).all (fun k =>
       (List.range 15).all (fun l =>
         let g := frameGramEntry projs k l
         if k == l then g == 16 * basis15Norm2.getD k 0
         else g == 0))) = true := by
  decide

/-- Five-basis exact rational counter-vector over D = 50:
    3 bases of (22, 22, 6, 0)/50 and 2 bases of (22, 22, 5, 1)/50. -/
def counterBases50 : List (List Int) :=
  [ [22, 22, 6, 0],
    [22, 22, 6, 0],
    [22, 22, 6, 0],
    [22, 22, 5, 1],
    [22, 22, 5, 1] ]

/-- 10. Exact rational refutation of the sign-dropped tight-frame lower bound 1/4 + sqrt(3/80):
        counterBases50 satisfies sum = 1 per basis across all 5 bases, sum x_j^2 = 2, and
        sum (x_j - 1/4)^2 = 3/4 identically, yet max x_j = 22/50 = 11/25 = 0.44 satisfies
        5 * (4 * 22 - 50)^2 = 7220 < 7500 = 3 * 50^2 (i.e. (max - 1/4)^2 < 3/80). -/
theorem tight_frame_5basis_floor_below_sqrt_3_80 :
    (let flat := counterBases50.foldl (fun acc b => acc ++ b) []
     let sumSq := flat.foldl (fun acc x => acc + x * x) 0
     let devSq := flat.foldl (fun acc x => acc + (4 * x - 50) * (4 * x - 50)) 0
     counterBases50.length == 5 &&
     counterBases50.all (fun b => b.length == 4 && b.foldl (· + ·) 0 == 50) &&
     flat.length == 20 &&
     flat.all (fun x => 0 <= x && x <= 22) &&
     sumSq == 2 * 50 * 50 &&
     devSq == 12 * 50 * 50 &&
     5 * (4 * 22 - 50) * (4 * 22 - 50) < 3 * 50 * 50) = true := by
  decide

#print axioms polar_line_empties_first_piece
#print axioms cp2_polar_line_lower_bound_5
#print axioms x3_polar_line_lower_bound_4
#print axioms isometric_inclusion_lower_bound
#print axioms fubini_study_ball_volume_exceeds_borsuk_ge7
#print axioms mub5_c4_exact_orthonormal_and_unbiased
#print axioms mub16_fails_exact_one_quarter_on_b4
#print axioms mub20_cp3_dead_zone_25_over_52
#print axioms mub20_h0_c4_tight_frame_15d
#print axioms tight_frame_5basis_floor_below_sqrt_3_80

end BorsukCP2PolarAndMUB20
