import Mathlib

/-!
# The polynomial core of R4: `k` folds solve degree `2k+1`

Abstract form of the surjectivity argument in `paper/r4_note.tex` (proof of Theorem 2).
`P n` below is `Polynomial.degreeLT K n` (polynomials of degree `< n`).

* `step_surj`: if `Q` has degree 2 and is coprime to `R` (with `deg R ≤ m+1`), every polynomial of
  degree `≤ m+2` is `Q * A + R * B` with `deg A ≤ m`, `deg B ≤ 1`.
* `chainN`, `chainΔ`: the recursion `N_{j+1} = Q_j N_j + ν β_j Δ_j`, `Δ_{j+1} = D_j Δ_j`.
* `chain_surj`: every polynomial of degree `≤ 2j+2` is some `N_j`.
* `tail_surj`: `t * P_{n+1} + K * Δ = P_{n+2}` for a linear `t` with `Δ(root t) ≠ 0`.
* `eliminant_surj`: every polynomial of degree `≤ 2k+1` is an eliminant `t N_{k-1} - c Δ_{k-1}`.
-/

open Polynomial

namespace OrigamiMultifold

variable {K : Type*} [Field K]

instance (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv K n).symm

lemma finrank_degreeLT' (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]

/-- membership in `degreeLT K n` via `natDegree`. -/
lemma mem_degreeLT_iff_natDegree {p : K[X]} {n : ℕ} :
    p ∈ degreeLT K n ↔ p = 0 ∨ p.natDegree < n := by
  rw [mem_degreeLT]
  by_cases hp : p = 0
  · simp [hp, WithBot.bot_lt_coe]
  · simp only [hp, false_or]
    exact natDegree_lt_iff_degree_lt hp |>.symm

lemma mul_mem_degreeLT {p q : K[X]} {a b : ℕ} (hp : p = 0 ∨ p.natDegree ≤ a)
    (hq : q ∈ degreeLT K (b + 1)) : p * q ∈ degreeLT K (a + b + 1) := by
  rw [mem_degreeLT_iff_natDegree] at hq ⊢
  rcases hp with hp | hp
  · simp [hp]
  rcases hq with hq | hq
  · simp [hq]
  by_cases h0 : p * q = 0
  · exact Or.inl h0
  right
  calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
    _ < a + b + 1 := by omega

/-- **Step lemma.** `Q` of degree 2 coprime to `R`, `deg R ≤ m+1`: the map
`(A, B) ↦ Q A + R B` from `P_{m+1} × P_2` to `P_{m+3}` is onto. -/
theorem step_surj (Q R : K[X]) (m : ℕ) (hQ : Q.natDegree = 2) (hQR : IsCoprime Q R)
    (hR : R = 0 ∨ R.natDegree ≤ m + 1) :
    ∀ p ∈ degreeLT K (m + 3), ∃ A ∈ degreeLT K (m + 1), ∃ B ∈ degreeLT K 2,
      p = Q * A + R * B := by
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hQ; exact absurd hQ (by norm_num)
  -- the linear map
  let ψ : (degreeLT K (m + 1) × degreeLT K 2) →ₗ[K] K[X] :=
    (LinearMap.mulLeft K Q ∘ₗ (degreeLT K (m + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
    (LinearMap.mulLeft K R ∘ₗ (degreeLT K 2).subtype ∘ₗ LinearMap.snd K _ _)
  have hψ : ∀ v, ψ v ∈ degreeLT K (m + 3) := by
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    show Q * A + R * B ∈ degreeLT K (m + 3)
    refine Submodule.add_mem _ ?_ ?_
    · have := mul_mem_degreeLT (a := 2) (b := m) (Or.inr hQ.le) hA
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    · have := mul_mem_degreeLT (a := m + 1) (b := 1) hR hB
      simpa [Nat.add_assoc] using this
  let φ := LinearMap.codRestrict (degreeLT K (m + 3)) ψ hψ
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ hv
    have h0 : Q * A + R * B = 0 := by
      have := congrArg Subtype.val hv
      simpa [φ, ψ] using this
    -- Q ∣ R * B, hence Q ∣ B, hence B = 0 (degree), hence A = 0
    have hdvd : Q ∣ B * R := ⟨-A, by linear_combination h0⟩
    have hQB : Q ∣ B := hQR.dvd_of_dvd_mul_right hdvd
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := natDegree_le_of_dvd hQB hne
      rcases (mem_degreeLT_iff_natDegree.mp hB) with h | h
      · exact hne h
      · omega
    have hA0 : A = 0 := by
      rw [hB0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hQ0
    ext1 <;> simp [hA0, hB0]
  have hdim : Module.finrank K (degreeLT K (m + 1) × degreeLT K 2) =
      Module.finrank K (degreeLT K (m + 3)) := by
    rw [Module.finrank_prod, finrank_degreeLT', finrank_degreeLT', finrank_degreeLT']
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  intro p hp
  obtain ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hv⟩ := hsurj ⟨p, hp⟩
  refine ⟨A, hA, B, hB, ?_⟩
  have := congrArg Subtype.val hv
  simpa [φ, ψ] using this.symm

/-! ### The chain recursion -/

/-- `Δ_0 = h`, `Δ_{j+1} = D_j Δ_j`. -/
noncomputable def chainΔ (h : K[X]) (D : ℕ → K[X]) : ℕ → K[X]
  | 0 => h
  | j + 1 => D j * chainΔ h D j

/-- `N_0 = N0`, `N_{j+1} = Q_j N_j + ν β_j Δ_j`. -/
noncomputable def chainN (h ν N0 : K[X]) (Q D β : ℕ → K[X]) : ℕ → K[X]
  | 0 => N0
  | j + 1 => Q j * chainN h ν N0 Q D β j + ν * β j * chainΔ h D j

lemma chainN_congr (h ν N0 : K[X]) (Q D β β' : ℕ → K[X]) (j : ℕ)
    (hβ : ∀ i < j, β i = β' i) : chainN h ν N0 Q D β j = chainN h ν N0 Q D β' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [chainN]
    rw [ih (fun i hi => hβ i (Nat.lt_succ_of_lt hi)), hβ j (Nat.lt_succ_self j)]

lemma chainΔ_natDegree (h : K[X]) (D : ℕ → K[X]) (hh : h = 0 ∨ h.natDegree ≤ 1)
    (hD : ∀ j, D j = 0 ∨ (D j).natDegree ≤ 2) (j : ℕ) :
    chainΔ h D j = 0 ∨ (chainΔ h D j).natDegree ≤ 2 * j + 1 := by
  induction j with
  | zero => simpa [chainΔ] using hh
  | succ j ih =>
    simp only [chainΔ]
    rcases hD j with h0 | h0
    · left; simp [h0]
    rcases ih with h1 | h1
    · left; simp [h1]
    right
    calc (D j * chainΔ h D j).natDegree ≤ (D j).natDegree + (chainΔ h D j).natDegree :=
          natDegree_mul_le
      _ ≤ 2 * (j + 1) + 1 := by omega

/-- **Chain surjectivity.** Under the coprimality hypotheses, every polynomial of degree
`≤ 2j+2` is `N_j` for suitable `N0 ∈ P_3` and `β_i ∈ P_2` (`i < j`). -/
theorem chain_surj (h ν : K[X]) (Q D : ℕ → K[X]) (hh : h = 0 ∨ h.natDegree ≤ 1)
    (hν : ν = 0 ∨ ν.natDegree ≤ 2) (hD : ∀ j, D j = 0 ∨ (D j).natDegree ≤ 2)
    (hQ : ∀ j, (Q j).natDegree = 2) (hcop : ∀ j, IsCoprime (Q j) (ν * chainΔ h D j)) :
    ∀ j, ∀ p ∈ degreeLT K (2 * j + 3), ∃ N0 ∈ degreeLT K 3, ∃ β : ℕ → K[X],
      (∀ i, β i ∈ degreeLT K 2) ∧ p = chainN h ν N0 Q D β j := by
  intro j
  induction j with
  | zero =>
    intro p hp
    exact ⟨p, by simpa using hp, fun _ => 0, fun _ => Submodule.zero_mem _, rfl⟩
  | succ j ih =>
    intro p hp
    -- degree bound for R = ν Δ_j
    have hR : ν * chainΔ h D j = 0 ∨ (ν * chainΔ h D j).natDegree ≤ (2 * j + 2) + 1 := by
      rcases hν with h0 | h0
      · left; simp [h0]
      rcases chainΔ_natDegree h D hh hD j with h1 | h1
      · left; simp [h1]
      right
      calc (ν * chainΔ h D j).natDegree ≤ ν.natDegree + (chainΔ h D j).natDegree :=
            natDegree_mul_le
        _ ≤ 2 * j + 2 + 1 := by omega
    have hp' : p ∈ degreeLT K ((2 * j + 2) + 3) := by
      have : 2 * (j + 1) + 3 = (2 * j + 2) + 3 := by ring
      rwa [this] at hp
    obtain ⟨A, hA, B, hB, hpAB⟩ := step_surj (Q j) _ (2 * j + 2) (hQ j) (hcop j) hR p hp'
    have hA' : A ∈ degreeLT K (2 * j + 3) := by simpa using hA
    obtain ⟨N0, hN0, β, hβ, hAN⟩ := ih A hA'
    refine ⟨N0, hN0, Function.update β j B, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst hi; simpa using hB
      · simpa [Function.update_of_ne hi] using hβ i
    · simp only [chainN]
      rw [← chainN_congr h ν N0 Q D β (Function.update β j B) j
            (fun i hi => (Function.update_of_ne (Nat.ne_of_lt hi) B β).symm),
          ← hAN, Function.update_self, hpAB]
      ring

/-! ### The tail -/

/-- **Tail lemma.** If `t` is linear with root `r` and `Δ(r) ≠ 0`, then every polynomial of degree
`≤ n+1` is `t * A + c * Δ` with `deg A ≤ n` and `c` a constant (`deg Δ ≤ n+1`). -/
theorem tail_surj (t Δ : K[X]) (n : ℕ) (ht : t.natDegree = 1) (r : K) (hr : t.IsRoot r)
    (hΔr : Δ.eval r ≠ 0) (hΔ : Δ = 0 ∨ Δ.natDegree ≤ n + 1) :
    ∀ p ∈ degreeLT K (n + 2), ∃ A ∈ degreeLT K (n + 1), ∃ c : K, p = t * A + C c * Δ := by
  intro p hp
  set c := p.eval r / Δ.eval r with hc
  have hroot : (p - C c * Δ).IsRoot r := by
    simp [IsRoot, hc, hΔr]
  -- t = a (X - r)
  have ht0 : t ≠ 0 := by intro h; rw [h, natDegree_zero] at ht; exact absurd ht (by norm_num)
  have hXr : (X - C r) ∣ p - C c * Δ := dvd_iff_isRoot.mpr hroot
  have htX : t = C t.leadingCoeff * (X - C r) := by
    have hdvd : (X - C r) ∣ t := dvd_iff_isRoot.mpr hr
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact ht0 hu
    have hdeg : u.natDegree = 0 := by
      have := congrArg natDegree hu
      rw [natDegree_mul (X_sub_C_ne_zero r) hu0, natDegree_X_sub_C, ht] at this
      omega
    rw [eq_C_of_natDegree_eq_zero hdeg] at hu
    have hlc : t.leadingCoeff = u.coeff 0 := by
      rw [hu, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, leadingCoeff_C]
    rw [hlc, hu]; ring
  obtain ⟨q, hq⟩ := hXr
  have hlc0 : t.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ht0
  refine ⟨C (t.leadingCoeff)⁻¹ * q, ?_, c, ?_⟩
  · -- degree of q
    rw [mem_degreeLT_iff_natDegree]
    by_cases hq0 : q = 0
    · left; simp [hq0]
    right
    have hpc : p - C c * Δ ∈ degreeLT K (n + 2) := by
      refine Submodule.sub_mem _ hp ?_
      have := mul_mem_degreeLT (a := 0) (b := n + 1) (p := C c) (q := Δ)
        (Or.inr (by simp)) (by
          rw [mem_degreeLT_iff_natDegree]; rcases hΔ with h | h
          · exact Or.inl h
          · exact Or.inr (by omega))
      simpa using this
    rw [hq, mem_degreeLT_iff_natDegree] at hpc
    rcases hpc with h | h
    · exact absurd ((mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero r)) hq0
    rw [natDegree_mul (X_sub_C_ne_zero r) hq0, natDegree_X_sub_C] at h
    calc (C t.leadingCoeff⁻¹ * q).natDegree ≤ q.natDegree := natDegree_C_mul_le _ _
      _ < n + 1 := by omega
  · have hp' : p = (X - C r) * q + C c * Δ := by rw [← hq]; ring
    have hinv : C t.leadingCoeff * C t.leadingCoeff⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hlc0, C_1]
    have key : t * (C t.leadingCoeff⁻¹ * q) = (X - C r) * q := by
      calc t * (C t.leadingCoeff⁻¹ * q)
          = (C t.leadingCoeff * (X - C r)) * (C t.leadingCoeff⁻¹ * q) :=
            congrArg (· * (C t.leadingCoeff⁻¹ * q)) htX
        _ = (X - C r) * q * (C t.leadingCoeff * C t.leadingCoeff⁻¹) := by ring
        _ = (X - C r) * q := by rw [hinv, mul_one]
    rw [key, hp']

/-! ### Main algebraic theorem -/

/-- **Surjectivity of the eliminant (abstract R4).** For `k ≥ 1` folds: with the coprimality
hypotheses of the paper, every polynomial `f` of degree `≤ 2k+1` can be written as
`t * N_{k-1} - c * Δ_{k-1}` (the eliminant), for suitable head datum `N0 ∈ P_3`, step data
`β_i ∈ P_2` and a constant tail datum `c`. -/
theorem eliminant_surj (k : ℕ) (h ν t : K[X]) (Q D : ℕ → K[X]) (hh : h = 0 ∨ h.natDegree ≤ 1)
    (hν : ν = 0 ∨ ν.natDegree ≤ 2) (hD : ∀ j, D j = 0 ∨ (D j).natDegree ≤ 2)
    (hQ : ∀ j, (Q j).natDegree = 2) (hcop : ∀ j, IsCoprime (Q j) (ν * chainΔ h D j))
    (ht : t.natDegree = 1) (r : K) (hr : t.IsRoot r) (hΔr : (chainΔ h D k).eval r ≠ 0) :
    ∀ f ∈ degreeLT K (2 * k + 4), ∃ N0 ∈ degreeLT K 3, ∃ β : ℕ → K[X],
      (∀ i, β i ∈ degreeLT K 2) ∧ ∃ c : K,
        f = t * chainN h ν N0 Q D β k - C c * chainΔ h D k := by
  intro f hf
  have hΔ := chainΔ_natDegree h D hh hD k
  obtain ⟨A, hA, c, hfA⟩ := tail_surj t (chainΔ h D k) (2 * k + 2) ht r hr hΔr
    (by rcases hΔ with h0 | h0; exact Or.inl h0; exact Or.inr (by omega)) f (by simpa using hf)
  obtain ⟨N0, hN0, β, hβ, hAN⟩ := chain_surj h ν Q D hh hν hD hQ hcop k A (by simpa using hA)
  exact ⟨N0, hN0, β, hβ, -c, by rw [hfA, hAN]; simp⟩

end OrigamiMultifold
