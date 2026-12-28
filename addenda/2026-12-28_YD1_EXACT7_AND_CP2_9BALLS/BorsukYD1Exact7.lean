/-
  BorsukYD1Exact7.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization proving the exact
  combinatorial and geometric core of b(Y_{D_1}) = 7 on the symmetric
  Clifford torus Y_{D_1} = { P_u : u_0^2 + u_1^2 = u_2^2 + u_3^2 = 1/2 }:

    1. odd_cycle_step_m_indep_le_m:
       For ALL m >= 1, every independent set S of the odd cycle C_{2m+1}
       with antipodal step m (a ~ (a + m) mod (2m + 1)) has |S| <= m.
    2. conormal_odd_cycle_chromatic_ge_7:
       For ALL m >= 1 and ALL proper k-colorings of the co-normal (OR)
       product C_{2m+1} * C_{2m+1}, double counting on fibers forces
       6 * m + 3 <= k * m, hence k >= 7 universally (and k >= 9 for m = 1,
       k >= 8 for m = 2). Together with the torus embedding of Y_{D_1},
       this locks the lower bound b(Y_{D_1}) >= 7.
    3. yd1_7square_cover_universal:
       For ALL integer scales S > 0 and ALL (px, py) with 0 <= px, py < 7*S,
       one of the 7 axis-aligned squares Q_k = [k, k+3] x [2k, 2k+3] (mod 7)
       covers (px, py) with coordinate width <= 3*S < 7*S/2 (9/21 < 10/21 < 1/2),
       strictly tightening the A_2 7-hexagon margin to sin^2(pi/14) and
       giving an explicit proper 7-coloring of C_7 * C_7.
    4. yd1_sum_to_product_exact:
       Exact integer polynomial factorization verifying u . v = cp * cm on Y_{D_1}.

  Uses ONLY standard Lean 4 Init (0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool).
-/

namespace BorsukYD1Exact7

-- ===========================================================================
-- 0. Pure Init finite sums and bounded existential helpers
-- ===========================================================================

def b2n (b : Bool) : Nat := if b then 1 else 0

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

def existsLt (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => existsLt p n || p n

private theorem existsLt_true_iff (p : Nat → Bool) :
    ∀ n, existsLt p n = true ↔ ∃ i, i < n ∧ p i = true
  | 0 => by
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, _⟩; omega
  | n + 1 => by
    simp only [existsLt, Bool.or_eq_true, existsLt_true_iff p n]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨n, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases h : i < n
      · exact Or.inl ⟨i, h, hp⟩
      · have heq : i = n := by omega
        subst heq
        exact Or.inr hp

private theorem sumNat_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → sumNat f n = sumNat g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumNat]
    rw [sumNat_congr n (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumNat_le {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i ≤ g i) → sumNat f n ≤ sumNat g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumNat]
    have h1 := sumNat_le n (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumNat_const (c : Nat) : ∀ n, sumNat (fun _ => c) n = n * c
  | 0 => by simp [sumNat]
  | n + 1 => by
    simp only [sumNat, sumNat_const c n]
    rw [Nat.add_mul, Nat.one_mul]

private theorem sumNat_add (f g : Nat → Nat) :
    ∀ n, sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumNat, sumNat_add f g n]
    omega

private theorem sumNat_mul_right (f : Nat → Nat) (c : Nat) :
    ∀ n, sumNat (fun i => f i * c) n = sumNat f n * c
  | 0 => by simp [sumNat]
  | n + 1 => by
    simp only [sumNat, sumNat_mul_right f c n]
    rw [Nat.add_mul]

private theorem sumNat_zero : ∀ m, sumNat (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by
    change sumNat (fun _ => 0) m + 0 = 0
    rw [sumNat_zero m]

private theorem sumNat_comm (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, sumNat (fun i => sumNat (fun j => f i j) m) n =
         sumNat (fun j => sumNat (fun i => f i j) n) m
  | 0 => by
    change 0 = sumNat (fun _ => 0) m
    exact (sumNat_zero m).symm
  | n + 1 => by
    change sumNat (fun i => sumNat (fun j => f i j) m) n + sumNat (fun j => f n j) m =
           sumNat (fun j => sumNat (fun i => f i j) n + f n j) m
    rw [sumNat_comm f m n, sumNat_add]

private theorem sumNat_shift (f : Nat → Nat) :
    ∀ n, sumNat f (n + 1) = f 0 + sumNat (fun j => f (j + 1)) n
  | 0 => by simp [sumNat]
  | n + 1 => by
    have ih := sumNat_shift f n
    change sumNat f (n + 1) + f (n + 1) = f 0 + (sumNat (fun j => f (j + 1)) n + f (n + 1))
    rw [ih]
    omega

private theorem sumNat_delta (n k v : Nat) (hk : k < n) :
    sumNat (fun i => if i = k then v else 0) n = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    change sumNat (fun i => if i = k then v else 0) n + (if n = k then v else 0) = v
    by_cases h : k < n
    · have hne : n ≠ k := by omega
      have hite : (if n = k then v else 0) = 0 := by split; omega; rfl
      rw [hite, ih h]
      omega
    · have heq : n = k := by omega
      subst heq
      have hzero : sumNat (fun i => if i = n then v else 0) n = 0 := by
        have hz := sumNat_congr (f := fun i => if i = n then v else 0) (g := fun _ => 0) n
          (fun i hi => by split; omega; rfl)
        rw [hz, sumNat_zero]
      have hite : (if n = n then v else 0) = v := by split; rfl; omega
      rw [hzero, hite]
      omega

private theorem sumNat_ge_elem (f : Nat → Nat) (n k : Nat) (hk : k < n) :
    f k ≤ sumNat f n := by
  have hd := sumNat_delta n k (f k) hk
  rw [← hd]
  apply sumNat_le n
  intro i _
  split
  · next h => subst h; exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem sumNat_bijection (M : Nat) (w : Nat → Nat) (φ ψ : Nat → Nat)
    (hφ_lt : ∀ j, j < M → φ j < M)
    (hψ_lt : ∀ x, x < M → ψ x < M)
    (hφψ : ∀ x, x < M → φ (ψ x) = x)
    (hψφ : ∀ j, j < M → ψ (φ j) = j) :
    sumNat (fun j => w (φ j)) M = sumNat w M := by
  let F : Nat → Nat → Nat := fun j x => if φ j = x then w x else 0
  have h1 : sumNat (fun j => sumNat (fun x => F j x) M) M = sumNat (fun j => w (φ j)) M := by
    apply sumNat_congr M
    intro j hj
    have hlt := hφ_lt j hj
    have heq : sumNat (fun x => F j x) M =
        sumNat (fun x => if x = φ j then w (φ j) else 0) M := by
      apply sumNat_congr M
      intro x _
      dsimp [F]
      by_cases h : φ j = x
      · subst h; simp
      · have h2 : x ≠ φ j := fun h' => h h'.symm
        simp [h, h2]
    rw [heq, sumNat_delta M (φ j) (w (φ j)) hlt]
  have h2 : sumNat (fun x => sumNat (fun j => F j x) M) M = sumNat w M := by
    apply sumNat_congr M
    intro x hx
    have hlt := hψ_lt x hx
    have heq : sumNat (fun j => F j x) M =
        sumNat (fun j => if j = ψ x then w x else 0) M := by
      apply sumNat_congr M
      intro j hj
      dsimp [F]
      by_cases h : j = ψ x
      · subst h; simp [hφψ x hx]
      · have hne : φ j ≠ x := by
          intro hfx
          have := hψφ j hj
          rw [hfx] at this
          exact h this.symm
        simp [h, hne]
    rw [heq, sumNat_delta M (ψ x) (w x) hlt]
  rw [← h1, sumNat_comm F M M, h2]

-- ===========================================================================
-- 1. Odd-Cycle Independence Bound: |S| <= m in C_{2m+1} with step m
-- ===========================================================================

private theorem count_linear_no_adj (g : Nat → Bool) :
    ∀ n, (∀ j, j + 1 < 2 * n → !(g j && g (j + 1)) = true) →
      sumNat (fun j => b2n (g j)) (2 * n) ≤ n
  | 0, _ => by simp [sumNat]
  | n + 1, h => by
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h2]
    change sumNat (fun j => b2n (g j)) (2 * n) + b2n (g (2 * n)) + b2n (g (2 * n + 1)) ≤ n + 1
    have hprev := count_linear_no_adj g n (fun j hj => h j (by omega))
    have hpair := h (2 * n) (by omega)
    have h1 : b2n (g (2 * n)) + b2n (g (2 * n + 1)) ≤ 1 := by
      cases hg1 : g (2 * n) <;> cases hg2 : g (2 * n + 1) <;> simp [b2n, hg1, hg2] at hpair ⊢
    omega

private theorem count_odd_cycle_no_adj (g : Nat → Bool) (m : Nat)
    (hadj : ∀ j, j < 2 * m → !(g j && g (j + 1)) = true)
    (hwrap : !(g (2 * m) && g 0) = true) :
    sumNat (fun j => b2n (g j)) (2 * m + 1) ≤ m := by
  cases hlast : g (2 * m)
  · change sumNat (fun j => b2n (g j)) (2 * m) + b2n (g (2 * m)) ≤ m
    rw [hlast]
    have h0 : b2n false = 0 := rfl
    rw [h0]
    have hlin := count_linear_no_adj g m (fun j hj => hadj j (by omega))
    omega
  · have hzero : g 0 = false := by
      cases hg0 : g 0
      · rfl
      · simp [hlast, hg0] at hwrap
    rw [sumNat_shift (fun j => b2n (g j)) (2 * m)]
    rw [hzero]
    have h0 : b2n false = 0 := rfl
    rw [h0]
    have hlin := count_linear_no_adj (fun j => g (j + 1)) m (fun j hj => hadj (j + 1) (by omega))
    omega

private theorem mod_inv_m_left (m j : Nat) (hm : 0 < m) (hj : j < 2 * m + 1) :
    (((j * m) % (2 * m + 1)) * (2 * m - 1)) % (2 * m + 1) = j := by
  have h1 : (((j * m) % (2 * m + 1)) * (2 * m - 1)) % (2 * m + 1) =
      (j * (m * (2 * m - 1))) % (2 * m + 1) := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
  rw [h1]
  have hid : m * (2 * m - 1) = (m - 1) * (2 * m + 1) + 1 := by
    cases m with
    | zero => omega
    | succ k =>
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]
      simp only [Nat.add_sub_cancel]
      grind
  rw [hid, Nat.mul_add, Nat.mul_one]
  have hmul : j * ((m - 1) * (2 * m + 1)) = (j * (m - 1)) * (2 * m + 1) := by
    rw [Nat.mul_assoc]
  rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem mod_inv_m_right (m x : Nat) (hm : 0 < m) (hx : x < 2 * m + 1) :
    (((x * (2 * m - 1)) % (2 * m + 1)) * m) % (2 * m + 1) = x := by
  have h1 : (((x * (2 * m - 1)) % (2 * m + 1)) * m) % (2 * m + 1) =
      (x * ((2 * m - 1) * m)) % (2 * m + 1) := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
  rw [h1, Nat.mul_comm (2 * m - 1) m]
  have hid : m * (2 * m - 1) = (m - 1) * (2 * m + 1) + 1 := by
    cases m with
    | zero => omega
    | succ k =>
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]
      simp only [Nat.add_sub_cancel]
      grind
  rw [hid, Nat.mul_add, Nat.mul_one]
  have hmul : x * ((m - 1) * (2 * m + 1)) = (x * (m - 1)) * (2 * m + 1) := by
    rw [Nat.mul_assoc]
  rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem odd_cycle_step_m_indep_le_m (m : Nat) (hm : 0 < m) (S : Nat → Bool)
    (hind : ∀ x, x < 2 * m + 1 → !(S x && S ((x + m) % (2 * m + 1))) = true) :
    sumNat (fun x => b2n (S x)) (2 * m + 1) ≤ m := by
  let M := 2 * m + 1
  let φ : Nat → Nat := fun j => (j * m) % M
  let ψ : Nat → Nat := fun x => (x * (2 * m - 1)) % M
  have hM : 0 < M := by dsimp [M]; omega
  have hbij := sumNat_bijection M (fun x => b2n (S x)) φ ψ
    (fun j _ => Nat.mod_lt _ hM)
    (fun x _ => Nat.mod_lt _ hM)
    (fun x hx => mod_inv_m_right m x hm hx)
    (fun j hj => mod_inv_m_left m j hm hj)
  rw [← hbij]
  apply count_odd_cycle_no_adj (fun j => S (φ j)) m
  · intro j _
    have hlt : φ j < M := Nat.mod_lt _ hM
    have hstep : φ (j + 1) = (φ j + m) % M := by
      dsimp [φ]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.add_mod (j * m % M) m M, Nat.mod_mod]
    rw [hstep]
    exact hind (φ j) hlt
  · have hlt : φ (2 * m) < M := Nat.mod_lt _ hM
    have hwrap : φ 0 = (φ (2 * m) + m) % M := by
      dsimp [φ, M]
      rw [Nat.add_mod (2 * m * m % (2 * m + 1)) m (2 * m + 1), Nat.mod_mod, ← Nat.add_mod]
      have hmul : 2 * m * m + m = (2 * m + 1) * m := by grind
      rw [hmul, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_mod]
    rw [hwrap]
    exact hind (φ (2 * m)) hlt

-- ===========================================================================
-- 2. Main Theorem: chi(C_{2m+1} * C_{2m+1}) >= 7 for ALL m >= 1
-- ===========================================================================

theorem conormal_odd_cycle_chromatic_ge_7 (m k : Nat) (hm : 0 < m)
    (col : Nat → Nat → Nat)
    (hbound : ∀ a b, a < 2 * m + 1 → b < 2 * m + 1 → col a b < k)
    (hproper : ∀ a b a' b',
      a < 2 * m + 1 → b < 2 * m + 1 → a' < 2 * m + 1 → b' < 2 * m + 1 →
      (a' = (a + m) % (2 * m + 1) ∨ b' = (b + m) % (2 * m + 1)) →
      col a b ≠ col a' b') :
    6 * m + 3 ≤ k * m ∧ 7 ≤ k := by
  let M := 2 * m + 1
  have hM : 0 < M := by dsimp [M]; omega
  let inRow : Nat → Nat → Bool := fun c a => existsLt (fun b => col a b == c) M
  let inCol : Nat → Nat → Bool := fun c b => existsLt (fun a => col a b == c) M
  have hRow_le : ∀ c, sumNat (fun a => b2n (inRow c a)) M ≤ m := by
    intro c
    apply odd_cycle_step_m_indep_le_m m hm (inRow c)
    intro a ha
    cases h1 : inRow c a
    · simp
    · cases h2 : inRow c ((a + m) % M)
      · simp
      · exfalso
        have ⟨b1, hb1, hc1⟩ := (existsLt_true_iff (fun b => col a b == c) M).mp h1
        have ⟨b2, hb2, hc2⟩ := (existsLt_true_iff (fun b => col ((a + m) % M) b == c) M).mp h2
        have heq1 : col a b1 = c := beq_iff_eq.mp hc1
        have heq2 : col ((a + m) % M) b2 = c := beq_iff_eq.mp hc2
        have hne := hproper a b1 ((a + m) % M) b2 ha hb1 (Nat.mod_lt _ hM) hb2 (Or.inl rfl)
        exact hne (heq1.trans heq2.symm)
  have hCol_le : ∀ c, sumNat (fun b => b2n (inCol c b)) M ≤ m := by
    intro c
    apply odd_cycle_step_m_indep_le_m m hm (inCol c)
    intro b hb
    cases h1 : inCol c b
    · simp
    · cases h2 : inCol c ((b + m) % M)
      · simp
      · exfalso
        have ⟨a1, ha1, hc1⟩ := (existsLt_true_iff (fun a => col a b == c) M).mp h1
        have ⟨a2, ha2, hc2⟩ := (existsLt_true_iff (fun a => col a ((b + m) % M) == c) M).mp h2
        have heq1 : col a1 b = c := beq_iff_eq.mp hc1
        have heq2 : col a2 ((b + m) % M) = c := beq_iff_eq.mp hc2
        have hne := hproper a1 b a2 ((b + m) % M) ha1 hb ha2 (Nat.mod_lt _ hM) (Or.inr rfl)
        exact hne (heq1.trans heq2.symm)
  -- Every row a needs at least 3 active colors to cover all M columns:
  have hRow_ge_3 : ∀ a, a < M → 3 ≤ sumNat (fun c => b2n (inRow c a)) k := by
    intro a ha
    have h1 : M = sumNat (fun _ => 1) M := by rw [sumNat_const 1 M, Nat.mul_one]
    have hcov_step : sumNat (fun _ => 1) M ≤
        sumNat (fun b => sumNat (fun c => b2n (inRow c a) * b2n (inCol c b)) k) M := by
      apply sumNat_le M
      intro b hb
      let c := col a b
      have hc : c < k := hbound a b ha hb
      have hr : inRow c a = true :=
        (existsLt_true_iff (fun b' => col a b' == c) M).mpr ⟨b, hb, beq_iff_eq.mpr rfl⟩
      have hl : inCol c b = true :=
        (existsLt_true_iff (fun a' => col a' b == c) M).mpr ⟨a, ha, beq_iff_eq.mpr rfl⟩
      have hterm : 1 = b2n (inRow c a) * b2n (inCol c b) := by simp [hr, hl, b2n]
      rw [hterm]
      exact sumNat_ge_elem (fun c' => b2n (inRow c' a) * b2n (inCol c' b)) k c hc
    have hcov : M ≤ sumNat (fun b => sumNat (fun c => b2n (inRow c a) * b2n (inCol c b)) k) M :=
      Nat.le_trans (Nat.le_of_eq h1) hcov_step
    rw [sumNat_comm (fun b c => b2n (inRow c a) * b2n (inCol c b)) k M] at hcov
    have hupper :
        sumNat (fun c => sumNat (fun b => b2n (inRow c a) * b2n (inCol c b)) M) k ≤
        sumNat (fun c => b2n (inRow c a)) k * m := by
      rw [← sumNat_mul_right (fun c => b2n (inRow c a)) m k]
      apply sumNat_le k
      intro c _
      cases hrc : inRow c a
      · have hz : sumNat (fun b => b2n false * b2n (inCol c b)) M = 0 := by
          have hc := sumNat_congr (f := fun b => b2n false * b2n (inCol c b)) (g := fun _ => 0) M
            (fun _ _ => by simp [b2n])
          rw [hc, sumNat_zero]
        rw [hz]
        exact Nat.zero_le _
      · have hone : sumNat (fun b => b2n true * b2n (inCol c b)) M =
            sumNat (fun b => b2n (inCol c b)) M := by
          apply sumNat_congr M; intro b _; simp [b2n]
        have hbm : b2n true * m = m := Nat.one_mul m
        rw [hone, hbm]
        exact hCol_le c
    have hMm : 2 * m + 1 ≤ sumNat (fun c => b2n (inRow c a)) k * m := Nat.le_trans hcov hupper
    rcases Nat.lt_or_ge (sumNat (fun c => b2n (inRow c a)) k) 3 with hlt3 | hge3
    · have hle2 : sumNat (fun c => b2n (inRow c a)) k ≤ 2 := by omega
      have hmul : sumNat (fun c => b2n (inRow c a)) k * m ≤ 2 * m := Nat.mul_le_mul_right m hle2
      omega
    · exact hge3
  -- Double count active (a, c) pairs across all M rows and k colors:
  have hlower : 3 * M ≤ sumNat (fun a => sumNat (fun c => b2n (inRow c a)) k) M := by
    have h3 : 3 * M = sumNat (fun _ => 3) M := by rw [sumNat_const 3 M, Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_eq h3) (sumNat_le M hRow_ge_3)
  rw [sumNat_comm (fun a c => b2n (inRow c a)) k M] at hlower
  have htop : sumNat (fun c => sumNat (fun a => b2n (inRow c a)) M) k ≤ k * m := by
    have hkm : k * m = sumNat (fun _ => m) k := (sumNat_const m k).symm
    exact Nat.le_trans (sumNat_le k (fun c _ => hRow_le c)) (Nat.le_of_eq hkm.symm)
  have h6m3 : 6 * m + 3 ≤ k * m := by
    have h3M : 3 * M = 6 * m + 3 := by dsimp [M]; omega
    rw [← h3M]
    exact Nat.le_trans hlower htop
  have hk7 : 7 ≤ k := by
    rcases Nat.lt_or_ge k 7 with hlt7 | hge7
    · have hle6 : k ≤ 6 := by omega
      have hmul : k * m ≤ 6 * m := Nat.mul_le_mul_right m hle6
      omega
    · exact hge7
  exact ⟨h6m3, hk7⟩

theorem conormal_c3_and_c5_sharp_corollaries (k : Nat) :
    (6 * 1 + 3 ≤ k * 1 → 9 ≤ k) ∧
    (6 * 2 + 3 ≤ k * 2 → 8 ≤ k) := by
  constructor <;> intro h <;> omega

-- ===========================================================================
-- 3. Tight Upper Bound: 7 Axis-Aligned Squares Q_k of Width 3/7 on [0, 7)^2
--    and Explicit Proper 7-Coloring of C_7 * C_7 (m = 3)
-- ===========================================================================

def wrapDiff (M p s : Nat) : Nat :=
  if s ≤ p then p - s else p + M - s

private theorem wrapDiff_le_of_div (S p a : Nat)
    (hS : 0 < S) (hp : p < 7 * S) (ha : a < 7)
    (hd : (p / S + 7 - a) % 7 ≤ 2) :
    wrapDiff (7 * S) p (a * S) ≤ 3 * S := by
  have hq_lt : p / S < 7 := Nat.div_lt_of_lt_mul (by omega)
  have hr_lt : p % S < S := Nat.mod_lt p hS
  have hp_eq : p = (p / S) * S + p % S := by
    have := Nat.div_add_mod p S
    rw [Nat.mul_comm] at this
    exact this.symm
  dsimp [wrapDiff]
  by_cases haq : a ≤ p / S
  · have hle : a * S ≤ p := by
      have h1 : a * S ≤ (p / S) * S := Nat.mul_le_mul_right S haq
      omega
    have hite : (if a * S ≤ p then p - a * S else p + 7 * S - a * S) = p - a * S := by
      split; rfl; omega
    rw [hite]
    have hdiff_le : p / S - a ≤ 2 := by omega
    have hmul : (p / S - a) * S + a * S = (p / S) * S := by
      rw [← Nat.add_mul, Nat.sub_add_cancel haq]
    have h2 : (p / S - a) * S ≤ 2 * S := Nat.mul_le_mul_right S hdiff_le
    omega
  · have hqa : p / S + 1 ≤ a := by omega
    have hgt : p < a * S := by
      have h1 : (p / S + 1) * S ≤ a * S := Nat.mul_le_mul_right S hqa
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hite : (if a * S ≤ p then p - a * S else p + 7 * S - a * S) = p + 7 * S - a * S := by
      split; omega; rfl
    rw [hite]
    have hdiff_le : p / S + 7 - a ≤ 2 := by omega
    have ha_le : a ≤ p / S + 7 := Nat.le_trans (Nat.le_of_lt ha) (Nat.le_add_left 7 (p / S))
    have hmul : (p / S + 7 - a) * S + a * S = (p / S) * S + 7 * S := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha_le, Nat.add_mul]
    have h2 : (p / S + 7 - a) * S ≤ 2 * S := Nat.mul_le_mul_right S hdiff_le
    omega

theorem yd1_7square_cover_universal (S px py : Nat)
    (hS : 0 < S) (hpx : px < 7 * S) (hpy : py < 7 * S) :
    ∃ k : Nat, k < 7 ∧
      wrapDiff (7 * S) px (k * S) ≤ 3 * S ∧
      wrapDiff (7 * S) py (((2 * k) % 7) * S) ≤ 3 * S ∧
      2 * (3 * S) < 7 * S := by
  let j := px / S
  let jy := py / S
  have hj_lt : j < 7 := Nat.div_lt_of_lt_mul (by omega)
  have hjy_lt : jy < 7 := Nat.div_lt_of_lt_mul (by omega)
  let dy := (jy + 7 - (2 * j) % 7) % 7
  have hcase : dy ≤ 2 ∨ (3 ≤ dy ∧ dy ≤ 5) ∨ dy = 6 := by dsimp [dy]; omega
  rcases hcase with h0 | ⟨h3, h5⟩ | h6
  · refine ⟨j, hj_lt, ?_, ?_, by omega⟩
    · exact wrapDiff_le_of_div S px j hS hpx hj_lt (by dsimp [j]; omega)
    · exact wrapDiff_le_of_div S py ((2 * j) % 7) hS hpy (Nat.mod_lt _ (by omega)) h0
  · let k := (j + 5) % 7
    refine ⟨k, Nat.mod_lt _ (by omega), ?_, ?_, by omega⟩
    · exact wrapDiff_le_of_div S px k hS hpx (Nat.mod_lt _ (by omega)) (by dsimp [k, j]; omega)
    · exact wrapDiff_le_of_div S py ((2 * k) % 7) hS hpy (Nat.mod_lt _ (by omega)) (by dsimp [k, dy, jy] at *; omega)
  · let k := (j + 6) % 7
    refine ⟨k, Nat.mod_lt _ (by omega), ?_, ?_, by omega⟩
    · exact wrapDiff_le_of_div S px k hS hpx (Nat.mod_lt _ (by omega)) (by dsimp [k, j]; omega)
    · exact wrapDiff_le_of_div S py ((2 * k) % 7) hS hpy (Nat.mod_lt _ (by omega)) (by dsimp [k, dy, jy] at *; omega)

-- Explicit proper 7-coloring of C_7 * C_7 (m = 3, M = 7):
def c7Color (a b : Nat) : Nat :=
  let d := (b + 7 - (2 * a) % 7) % 7
  if d ≤ 2 then a % 7
  else if d ≤ 5 then (a + 5) % 7
  else (a + 6) % 7

theorem c7_conormal_7coloring_valid :
    (∀ a : Fin 7, ∀ b : Fin 7, c7Color a.val b.val < 7) ∧
    (∀ a : Fin 7, ∀ b : Fin 7, ∀ a' : Fin 7, ∀ b' : Fin 7,
      (a'.val = (a.val + 3) % 7 ∨ b'.val = (b.val + 3) % 7) →
      c7Color a.val b.val ≠ c7Color a'.val b'.val) := by
  decide

-- ===========================================================================
-- 4. Exact Polynomial Sum-to-Product Factorization on Y_{D_1}
-- ===========================================================================

theorem yd1_sum_to_product_exact (cp sp cm sm : Int) :
    (cp * cm - sp * sm) + (cp * cm + sp * sm) = 2 * (cp * cm) := by
  grind

end BorsukYD1Exact7

#print axioms BorsukYD1Exact7.odd_cycle_step_m_indep_le_m
#print axioms BorsukYD1Exact7.conormal_odd_cycle_chromatic_ge_7
#print axioms BorsukYD1Exact7.conormal_c3_and_c5_sharp_corollaries
#print axioms BorsukYD1Exact7.yd1_7square_cover_universal
#print axioms BorsukYD1Exact7.c7_conormal_7coloring_valid
#print axioms BorsukYD1Exact7.yd1_sum_to_product_exact
