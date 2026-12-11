import OrigamiMultifold.SpanInduction
import OrigamiMultifold.AlignmentFormulas

/-!
# The concrete `k`-fold of R4 over `ℝ` (Theorem 2 of `paper/r4_note.tex`)

Creases `F_0, …, F_k` (`k` steps, `k+1` creases) with normals `n_0 = (X, 1)`, `n_{j+1} = J n_j`,
so consecutive creases are perpendicular (AL1) for every value `x` of the slope parameter.
Data: head direction `hd`, point `O_h`, constant `c_H` (= `hd·O_h + w_H`); step lines `L_j, M_j`
(directions `L j`, `M j`, offsets `wL j`, `wM j`); tail direction `τ`, point `O_t`, constant `c_T`.

* `R4_surj`: every real polynomial of degree `≤ 2k+3` is the eliminant `E` of suitable data
  (directions satisfying explicit non-degeneracy / coprimality hypotheses, true for generic
  directions, see Lemma 7 of the paper).
* `R4_solution`: at every real root `x₀` of `E` where the denominators do not vanish, the creases
  `F_j : n_j(x₀)·X + w_j = 0` with `w_j = N_j(x₀)/Δ_j(x₀)` satisfy all the alignments:
  AL6 at the head, AL1 + AL10 at every step, AL6 at the tail.
-/

open Polynomial

namespace OrigamiMultifold

/-- Crease normals: `n 0 = (X, 1)`, `n (j+1) = J (n j)`. -/
noncomputable def nrm : ℕ → ℝ[X] × ℝ[X]
  | 0 => (X, 1)
  | j + 1 => (-(nrm j).2, (nrm j).1)

/-- `a · n` for a constant vector `a`. -/
noncomputable def dot (a : ℝ × ℝ) (n : ℝ[X] × ℝ[X]) : ℝ[X] := C a.1 * n.1 + C a.2 * n.2

/-- `ν = |n_j|² = X² + 1`. -/
noncomputable def νX : ℝ[X] := X ^ 2 + 1

lemma nrm_cases (j : ℕ) :
    nrm j = (X, 1) ∨ nrm j = (-1, X) ∨ nrm j = (-X, -1) ∨ nrm j = (1, -X) := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    simp only [nrm]
    rcases ih with h | h | h | h <;> rw [h] <;> simp

lemma nrm_sq (j : ℕ) : (nrm j).1 ^ 2 + (nrm j).2 ^ 2 = νX := by
  rcases nrm_cases j with h | h | h | h <;> rw [h] <;> simp [νX] <;> ring

lemma degree_le_one_of_mem {p : ℝ[X]} (hp : p ∈ degreeLT ℝ 2) : p.degree ≤ 1 := by
  rcases mem_degreeLT_iff_natDegree.mp hp with h | h
  · simp [h]
  · exact degree_le_of_natDegree_le (n := 1) (by omega)

lemma lin_form {p : ℝ[X]} (hp : p ∈ degreeLT ℝ 2) : p = C (p.coeff 1) * X + C (p.coeff 0) :=
  eq_X_add_C_of_degree_le_one (degree_le_one_of_mem hp)

lemma lin_mem (a b : ℝ) : C a * X + C b ∈ degreeLT ℝ 2 := by
  rw [mem_degreeLT_iff_natDegree]
  by_cases h0 : C a * X + C b = 0
  · exact Or.inl h0
  · exact Or.inr (by have := natDegree_linear_le (a := a) (b := b); omega)

/-- `o ↦ o · n_j` is onto `P_1`. -/
lemma dot_surj (j : ℕ) : ∀ p ∈ degreeLT ℝ 2, ∃ o : ℝ × ℝ, dot o (nrm j) = p := by
  intro p hp
  have hp' := lin_form hp
  rcases nrm_cases j with h | h | h | h <;> rw [h]
  · exact ⟨(p.coeff 1, p.coeff 0), by rw [hp']; simp [dot]⟩
  · exact ⟨(-p.coeff 0, p.coeff 1), by rw [hp']; simp [dot] <;> ring⟩
  · exact ⟨(-p.coeff 1, -p.coeff 0), by rw [hp']; simp [dot] <;> ring⟩
  · exact ⟨(p.coeff 0, -p.coeff 1), by rw [hp']; simp [dot] <;> ring⟩

/-- Linear form of `a · n_j`, and the determinant of two such forms. -/
lemma dot_pair_form (j : ℕ) (a b : ℝ × ℝ) : ∃ u₁ u₀ v₁ v₀ : ℝ,
    dot a (nrm j) = C u₁ * X + C u₀ ∧ dot b (nrm j) = C v₁ * X + C v₀ ∧
    u₁ * v₀ - u₀ * v₁ = a.1 * b.2 - a.2 * b.1 ∧ (¬(a.1 = 0 ∧ a.2 = 0) → ¬(u₁ = 0 ∧ u₀ = 0)) := by
  rcases nrm_cases j with h | h | h | h <;> rw [h]
  · exact ⟨a.1, a.2, b.1, b.2, by simp [dot], by simp [dot], by ring, fun h0 h1 => h0 h1⟩
  · refine ⟨a.2, -a.1, b.2, -b.1, by simp [dot] <;> ring, by simp [dot] <;> ring, by ring, ?_⟩
    intro h0 ⟨h1, h2⟩; exact h0 ⟨by linarith, h1⟩
  · refine ⟨-a.1, -a.2, -b.1, -b.2, by simp [dot] <;> ring, by simp [dot] <;> ring, by ring, ?_⟩
    intro h0 ⟨h1, h2⟩; exact h0 ⟨by linarith, by linarith⟩
  · refine ⟨-a.2, a.1, -b.2, b.1, by simp [dot] <;> ring, by simp [dot] <;> ring, by ring, ?_⟩
    intro h0 ⟨h1, h2⟩; exact h0 ⟨h2, by linarith⟩

lemma mem_degreeLT_of_coeff {q : ℝ[X]} {n : ℕ} (hq : q ∈ degreeLT ℝ (n + 1))
    (hc : q.coeff n = 0) : q ∈ degreeLT ℝ n := by
  rw [mem_degreeLT_iff_natDegree] at hq ⊢
  rcases hq with h | h
  · exact Or.inl h
  by_cases h0 : q = 0
  · exact Or.inl h0
  right
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
  · exact h'
  · exfalso; apply h0
    rw [← leadingCoeff_eq_zero, leadingCoeff, h', hc]

/-- **Head/tail data span `P_2`.** For a nonzero linear form `ℓ = a₁ X + a₀`, every `p` of degree
`≤ 2` is `c ν - 2 λ ℓ` with `c` constant and `λ` linear. -/
lemma head_span (a₁ a₀ : ℝ) (ha : ¬(a₁ = 0 ∧ a₀ = 0)) :
    ∀ p ∈ degreeLT ℝ 3, ∃ c : ℝ, ∃ lam ∈ degreeLT ℝ 2,
      p = C c * νX - 2 * lam * (C a₁ * X + C a₀) := by
  intro p hp
  have hν3 : C (1 : ℝ) * νX ∈ degreeLT ℝ 3 := by
    rw [mem_degreeLT]; simp only [map_one, one_mul, νX]
    calc (X ^ 2 + 1 : ℝ[X]).degree ≤ 2 := by
          refine (degree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (degree_one_le).trans (by norm_num)
      _ < 3 := by norm_num
  by_cases h1 : a₁ = 0
  · -- constant form a₀ ≠ 0
    have h0 : a₀ ≠ 0 := fun h => ha ⟨h1, h⟩
    set c := p.coeff 2
    have hmem : p - C c * νX ∈ degreeLT ℝ 2 := by
      refine mem_degreeLT_of_coeff (Submodule.sub_mem _ hp ?_) ?_
      · have := Submodule.smul_mem _ c hν3
        simpa [smul_eq_C_mul] using this
      · simp [c, νX, coeff_X_pow, coeff_one]
    refine ⟨c, -C (1 / (2 * a₀)) * (p - C c * νX), ?_, ?_⟩
    · have := Submodule.smul_mem _ (-(1 / (2 * a₀))) hmem
      simpa [smul_eq_C_mul, neg_mul] using this
    · rw [h1, map_zero, zero_mul, zero_add]
      have : (2 : ℝ[X]) * C (1 / (2 * a₀)) * C a₀ = 1 := by
        rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul, ← C_1]; congr 1; field_simp
      linear_combination (-(p - C c * νX)) * this
  · -- genuine linear form, root r = -a₀/a₁
    set r := -a₀ / a₁ with hr
    have hν0 : (X ^ 2 + 1 : ℝ[X]).eval r ≠ 0 := by simp; positivity
    set c := p.eval r / (X ^ 2 + 1 : ℝ[X]).eval r
    have hroot : (p - C c * νX).IsRoot r := by
      simp only [IsRoot, eval_sub, eval_mul, eval_C, νX, c]
      field_simp
      ring
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hform : C a₁ * X + C a₀ = C a₁ * (X - C r) := by
      have hc : C a₁ * C r = C (-a₀) := by rw [← C_mul, hr]; congr 1; field_simp
      rw [mul_sub, hc, C_neg, sub_neg_eq_add]
    have hqmem : q ∈ degreeLT ℝ 2 := by
      have hmem : p - C c * νX ∈ degreeLT ℝ 3 := by
        refine Submodule.sub_mem _ hp ?_
        have := Submodule.smul_mem _ c hν3
        simpa [smul_eq_C_mul] using this
      rw [hq, mem_degreeLT_iff_natDegree] at hmem
      rw [mem_degreeLT_iff_natDegree]
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      right
      rcases hmem with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero r)) hq0
      rw [natDegree_mul (X_sub_C_ne_zero r) hq0, natDegree_X_sub_C] at h
      omega
    refine ⟨c, -C (1 / (2 * a₁)) * q, ?_, ?_⟩
    · have := Submodule.smul_mem _ (-(1 / (2 * a₁))) hqmem
      simpa [smul_eq_C_mul, neg_mul] using this
    · rw [hform]
      have hp' : p = C c * νX + (X - C r) * q := by rw [← hq]; ring
      have : (2 : ℝ[X]) * C (1 / (2 * a₁)) * C a₁ = 1 := by
        rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul, ← C_1]; congr 1; field_simp
      rw [hp']
      linear_combination (-((X - C r) * q)) * this

/-- **Step data span `P_1`.** If the forms `u = u₁X + u₀`, `v = v₁X + v₀` are independent,
every `β` of degree `≤ 1` is `u wL + v wM`. -/
lemma step_span (u₁ u₀ v₁ v₀ : ℝ) (hdet : u₁ * v₀ - u₀ * v₁ ≠ 0) :
    ∀ β ∈ degreeLT ℝ 2, ∃ wL wM : ℝ,
      β = (C u₁ * X + C u₀) * C wL + (C v₁ * X + C v₀) * C wM := by
  intro β hβ
  rw [lin_form hβ]
  set b₁ := β.coeff 1
  set b₀ := β.coeff 0
  set δ := u₁ * v₀ - u₀ * v₁ with hδ
  refine ⟨(b₁ * v₀ - v₁ * b₀) / δ, (u₁ * b₀ - u₀ * b₁) / δ, ?_⟩
  have e1 : u₁ * ((b₁ * v₀ - v₁ * b₀) / δ) +
      v₁ * ((u₁ * b₀ - u₀ * b₁) / δ) = b₁ := by field_simp; rw [hδ]; ring
  have e0 : u₀ * ((b₁ * v₀ - v₁ * b₀) / δ) +
      v₀ * ((u₁ * b₀ - u₀ * b₁) / δ) = b₀ := by field_simp; rw [hδ]; ring
  calc C b₁ * X + C b₀
      = C (u₁ * ((b₁ * v₀ - v₁ * b₀) / δ) +
          v₁ * ((u₁ * b₀ - u₀ * b₁) / δ)) * X +
        C (u₀ * ((b₁ * v₀ - v₁ * b₀) / δ) +
          v₀ * ((u₁ * b₀ - u₀ * b₁) / δ)) := by rw [e1, e0]
    _ = _ := by simp only [C_add, C_mul]; ring

/-! ### The concrete polynomials -/

/-- Directions of the data. -/
structure Dirs where
  hd : ℝ × ℝ
  L : ℕ → ℝ × ℝ
  M : ℕ → ℝ × ℝ
  τ : ℝ × ℝ

namespace Dirs

variable (d : Dirs)

noncomputable def Δ0 : ℝ[X] := 2 * dot d.hd (nrm 0)
noncomputable def D (j : ℕ) : ℝ[X] := 2 * dot (d.L j) (nrm (j + 1)) * dot (d.M j) (nrm (j + 1))
noncomputable def Q (j : ℕ) : ℝ[X] :=
  -(dot (d.M j) (nrm j) * dot (d.L j) (nrm (j + 1)) + dot (d.M j) (nrm (j + 1)) * dot (d.L j) (nrm j))
noncomputable def β (wL wM : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  dot (d.M j) (nrm (j + 1)) * C (wL j) + dot (d.L j) (nrm (j + 1)) * C (wM j)
noncomputable def N0 (cH : ℝ) (oH : ℝ × ℝ) : ℝ[X] :=
  νX * C cH - 2 * dot oH (nrm 0) * dot d.hd (nrm 0)
noncomputable def t (k : ℕ) : ℝ[X] := 2 * dot d.τ (nrm k)
noncomputable def qT (k : ℕ) (cT : ℝ) (oT : ℝ × ℝ) : ℝ[X] :=
  νX * C cT - 2 * dot oT (nrm k) * dot d.τ (nrm k)
noncomputable def Δ (j : ℕ) : ℝ[X] := chainΔ d.Δ0 d.D j
noncomputable def N (cH : ℝ) (oH : ℝ × ℝ) (wL wM : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  chainN d.Δ0 νX (d.N0 cH oH) d.Q d.D (d.β wL wM) j
/-- The eliminant of the `(k+1)`-fold. -/
noncomputable def E (k : ℕ) (cH : ℝ) (oH : ℝ × ℝ) (wL wM : ℕ → ℝ) (cT : ℝ) (oT : ℝ × ℝ) : ℝ[X] :=
  d.t k * d.N cH oH wL wM k - d.qT k cT oT * d.Δ k

end Dirs

lemma Δ0_mem (d : Dirs) : d.Δ0 = 0 ∨ d.Δ0.natDegree ≤ 1 := by
  obtain ⟨u₁, u₀, -, -, hu, -, -, -⟩ := dot_pair_form 0 d.hd d.hd
  rw [Dirs.Δ0, hu]
  have := lin_mem u₁ u₀
  have h2 := Submodule.smul_mem _ (2 : ℝ) this
  rw [smul_eq_C_mul] at h2
  rcases mem_degreeLT_iff_natDegree.mp h2 with h | h
  · left; simpa using h
  · right; simp only [map_ofNat] at h; omega

lemma D_mem (d : Dirs) (j : ℕ) : d.D j = 0 ∨ (d.D j).natDegree ≤ 2 := by
  obtain ⟨u₁, u₀, v₁, v₀, hu, hv, -, -⟩ := dot_pair_form (j + 1) (d.L j) (d.M j)
  rw [Dirs.D, hu, hv]
  by_cases h0 : 2 * (C u₁ * X + C u₀) * (C v₁ * X + C v₀) = 0
  · exact Or.inl h0
  right
  have h1 : (C u₁ * X + C u₀).natDegree ≤ 1 := natDegree_linear_le
  have h2 : (C v₁ * X + C v₀).natDegree ≤ 1 := natDegree_linear_le
  calc (2 * (C u₁ * X + C u₀) * (C v₁ * X + C v₀)).natDegree
      ≤ (2 * (C u₁ * X + C u₀)).natDegree + (C v₁ * X + C v₀).natDegree := natDegree_mul_le
    _ ≤ ((2 : ℝ[X]).natDegree + (C u₁ * X + C u₀).natDegree) + (C v₁ * X + C v₀).natDegree := by
        gcongr; exact natDegree_mul_le
    _ ≤ 2 := by simp only [natDegree_ofNat]; omega

lemma νX_mem : (νX : ℝ[X]) = 0 ∨ (νX : ℝ[X]).natDegree ≤ 2 := by
  right; unfold νX
  calc (X ^ 2 + 1 : ℝ[X]).natDegree ≤ max (X ^ 2 : ℝ[X]).natDegree (1 : ℝ[X]).natDegree :=
        natDegree_add_le _ _
    _ ≤ 2 := by simp

/-- **R4, polynomial form.** For directions satisfying the non-degeneracy hypotheses, every real
polynomial `f` of degree `≤ 2k+3` is the eliminant of the `(k+1)`-fold for suitable offsets. -/
theorem R4_surj (k : ℕ) (d : Dirs) (hh : ¬(d.hd.1 = 0 ∧ d.hd.2 = 0))
    (hτ : ¬(d.τ.1 = 0 ∧ d.τ.2 = 0))
    (hLM : ∀ j, (d.M j).1 * (d.L j).2 - (d.M j).2 * (d.L j).1 ≠ 0)
    (hQ : ∀ j, (d.Q j).natDegree = 2) (hcop : ∀ j, IsCoprime (d.Q j) (νX * d.Δ j))
    (ht : (d.t k).natDegree = 1) (r : ℝ) (hr : (d.t k).IsRoot r) (hΔr : (d.Δ k).eval r ≠ 0) :
    ∀ f ∈ degreeLT ℝ (2 * k + 4), ∃ cH oH wL wM cT oT, d.E k cH oH wL wM cT oT = f := by
  intro f hf
  obtain ⟨N0', hN0', β', hβ', c, hf'⟩ :=
    eliminant_surj k d.Δ0 νX (d.t k) d.Q d.D (Δ0_mem d) νX_mem (D_mem d) hQ hcop ht r hr hΔr f hf
  -- head
  obtain ⟨a₁, a₀, -, -, ha, -, -, ha0⟩ := dot_pair_form 0 d.hd d.hd
  obtain ⟨cH, lam, hlam, hN0eq⟩ := head_span a₁ a₀ (ha0 hh) N0' hN0'
  obtain ⟨oH, hoH⟩ := dot_surj 0 lam hlam
  have hN0 : d.N0 cH oH = N0' := by
    rw [Dirs.N0, hoH, ha, hN0eq]; ring
  -- steps
  have hstep : ∀ j, ∃ w : ℝ × ℝ, d.β (fun i => w.1) (fun i => w.2) j = β' j := by
    intro j
    obtain ⟨u₁, u₀, v₁, v₀, hu, hv, hdet, -⟩ := dot_pair_form (j + 1) (d.M j) (d.L j)
    obtain ⟨wL, wM, hw⟩ := step_span u₁ u₀ v₁ v₀ (by rw [hdet]; exact hLM j) (β' j) (hβ' j)
    exact ⟨(wL, wM), by simp only [Dirs.β, hu, hv]; exact hw.symm⟩
  choose w hw using hstep
  set wL : ℕ → ℝ := fun j => (w j).1
  set wM : ℕ → ℝ := fun j => (w j).2
  have hβeq : d.β wL wM = β' := by
    funext j
    have := hw j
    simpa [Dirs.β, wL, wM] using this
  -- tail: realise the constant c
  obtain ⟨b₁, b₀, -, -, hb, -, -, hb0⟩ := dot_pair_form k d.τ d.τ
  obtain ⟨cT, lamT, hlamT, hceq⟩ := head_span b₁ b₀ (hb0 hτ) (C c) (by
    rw [mem_degreeLT]; exact (degree_C_le).trans_lt (by norm_num))
  obtain ⟨oT, hoT⟩ := dot_surj k lamT hlamT
  have hqT : d.qT k cT oT = C c := by
    rw [Dirs.qT, hoT, hb, hceq]; ring
  refine ⟨cH, oH, wL, wM, cT, oT, ?_⟩
  rw [Dirs.E, Dirs.N, hN0, hβeq, hqT, hf']
  rfl

/-! ### Solutions: every root gives creases satisfying all the alignments -/

/-- coordinates of the crease normals at `x₀`. -/
noncomputable def n₁ (j : ℕ) (x₀ : ℝ) : ℝ := (nrm j).1.eval x₀
noncomputable def n₂ (j : ℕ) (x₀ : ℝ) : ℝ := (nrm j).2.eval x₀

lemma n_succ (j : ℕ) (x₀ : ℝ) : n₁ (j + 1) x₀ = -n₂ j x₀ ∧ n₂ (j + 1) x₀ = n₁ j x₀ := by
  simp [n₁, n₂, nrm]

lemma eval_dot (a : ℝ × ℝ) (j : ℕ) (x₀ : ℝ) :
    (dot a (nrm j)).eval x₀ = a.1 * n₁ j x₀ + a.2 * n₂ j x₀ := by
  simp [dot, n₁, n₂]

lemma ν_pos (j : ℕ) (x₀ : ℝ) : n₁ j x₀ ^ 2 + n₂ j x₀ ^ 2 ≠ 0 := by
  have h := congrArg (eval x₀) (nrm_sq j)
  simp only [eval_add, eval_pow, νX, eval_X, eval_one] at h
  rw [n₁, n₂, h]; positivity

/-- **R4, geometric form.** Let `x₀` be a root of the eliminant at which `Δ_j(x₀) ≠ 0` for all
`j ≤ k` and `t(x₀) ≠ 0`. Put `w_j = N_j(x₀)/Δ_j(x₀)` and `F_j : n_j(x₀)·X + w_j = 0`. Then
(head) the reflection of `O_h` in `F_0` lies on `H : hd·X + (cH - hd·O_h) = 0`;
(steps) `F_j ⟂ F_{j+1}` and the reflection in `F_{j+1}` of `F_j ∩ L_j` lies on `M_j`;
(tail) the reflection of `O_t` in `F_k` lies on `T : τ·X + (cT - τ·O_t) = 0`. -/
theorem R4_solution (k : ℕ) (d : Dirs) (cH : ℝ) (oH : ℝ × ℝ) (wL wM : ℕ → ℝ) (cT : ℝ)
    (oT : ℝ × ℝ) (x₀ : ℝ) (hE : (d.E k cH oH wL wM cT oT).eval x₀ = 0)
    (hΔ : ∀ j ≤ k, (d.Δ j).eval x₀ ≠ 0) :
    let w : ℕ → ℝ := fun j => (d.N cH oH wL wM j).eval x₀ / (d.Δ j).eval x₀
    -- head AL6
    (d.hd.1 * refl₁ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
        d.hd.2 * refl₂ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 + (cH - (d.hd.1 * oH.1 + d.hd.2 * oH.2)) = 0) ∧
    -- steps: AL1 (perpendicular normals) and AL10
    (∀ j < k, n₁ j x₀ * n₁ (j + 1) x₀ + n₂ j x₀ * n₂ (j + 1) x₀ = 0 ∧
      (d.M j).1 * refl₁ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j)) +
        (d.M j).2 * refl₂ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j)) + wM j = 0) ∧
    -- tail AL6 (needs `t(x₀) ≠ 0` only to read `w_k` off the eliminant; here we use `E(x₀) = 0`)
    (d.τ.1 * refl₁ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
        d.τ.2 * refl₂ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 + (cT - (d.τ.1 * oT.1 + d.τ.2 * oT.2)) = 0) := by
  intro w
  have hΔ0 : (d.Δ 0).eval x₀ ≠ 0 := hΔ 0 (Nat.zero_le k)
  refine ⟨?_, ?_, ?_⟩
  · -- head: Δ_0 w_0 = N_0
    rw [al6_iff _ _ _ _ _ _ _ _ (ν_pos 0 x₀)]
    have hw0 : (d.Δ 0).eval x₀ * w 0 = (d.N cH oH wL wM 0).eval x₀ := by
      simp only [w]; field_simp
    simp only [Dirs.Δ, Dirs.N, chainΔ, chainN, Dirs.Δ0, Dirs.N0, eval_mul, eval_sub, eval_ofNat,
      eval_C, eval_dot, νX, eval_add, eval_pow, eval_X, eval_one] at hw0
    have hsq := congrArg (eval x₀) (nrm_sq 0)
    simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
    simp only [n₁, n₂] at hw0 ⊢
    rw [hsq]
    linear_combination hw0
  · intro j hj
    have hns := n_succ j x₀
    refine ⟨by rw [hns.1, hns.2]; ring, ?_⟩
    have hΔj : (d.Δ j).eval x₀ ≠ 0 := hΔ j hj.le
    have hΔj1 : (d.Δ (j + 1)).eval x₀ ≠ 0 := hΔ (j + 1) hj
    -- D_j(x₀) ≠ 0, so the factor (L·n') is nonzero
    have hDj : (d.D j).eval x₀ ≠ 0 := by
      intro h0; apply hΔj1
      simp only [Dirs.Δ, chainΔ, eval_mul] at h0 ⊢; rw [h0, zero_mul]
    have hdet : n₁ j x₀ * (d.L j).2 - n₂ j x₀ * (d.L j).1 ≠ 0 := by
      intro h0; apply hDj
      simp only [Dirs.D, eval_mul, eval_ofNat, eval_dot, hns.1, hns.2]
      have : (d.L j).1 * -n₂ j x₀ + (d.L j).2 * n₁ j x₀ = 0 := by linear_combination h0
      rw [this]; ring
    rw [hns.1, hns.2, al10_iff _ _ _ _ _ _ _ _ _ _ (ν_pos j x₀) hdet]
    -- the recursion at x₀: Δ_{j+1} w_{j+1} = Q_j N_j + ν β_j Δ_j, Δ_{j+1} = D_j Δ_j
    have hrec : (d.Δ (j + 1)).eval x₀ * w (j + 1) =
        (d.Q j).eval x₀ * (d.N cH oH wL wM j).eval x₀ +
          (νX.eval x₀) * (d.β wL wM j).eval x₀ * (d.Δ j).eval x₀ := by
      simp only [w]; field_simp
      simp only [Dirs.N, Dirs.Δ, chainN, eval_add, eval_mul]
    have hΔsucc : (d.Δ (j + 1)).eval x₀ = (d.D j).eval x₀ * (d.Δ j).eval x₀ := by
      simp [Dirs.Δ, chainΔ]
    have hNj : (d.N cH oH wL wM j).eval x₀ = w j * (d.Δ j).eval x₀ := by
      simp only [w]; field_simp
    rw [hΔsucc, hNj] at hrec
    have hrec' : (d.D j).eval x₀ * w (j + 1) =
        (d.Q j).eval x₀ * w j + νX.eval x₀ * (d.β wL wM j).eval x₀ := by
      have := hrec
      apply mul_right_cancel₀ hΔj
      linear_combination this
    have hsq := congrArg (eval x₀) (nrm_sq j)
    simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
    simp only [Dirs.D, Dirs.Q, Dirs.β, νX, eval_mul, eval_add, eval_neg, eval_ofNat, eval_C,
      eval_dot, eval_pow, eval_X, eval_one, hns.1, hns.2] at hrec'
    simp only [n₁, n₂] at hrec' hsq ⊢
    rw [hsq]
    linear_combination hrec'
  · -- tail: from E(x₀) = 0 and Δ_k(x₀) ≠ 0
    have hΔk : (d.Δ k).eval x₀ ≠ 0 := hΔ k le_rfl
    rw [al6_iff _ _ _ _ _ _ _ _ (ν_pos k x₀)]
    have hNk : (d.N cH oH wL wM k).eval x₀ = w k * (d.Δ k).eval x₀ := by
      simp only [w]; field_simp
    simp only [Dirs.E, eval_sub, eval_mul, hNk] at hE
    have hE' : (d.t k).eval x₀ * w k = (d.qT k cT oT).eval x₀ := by
      apply mul_right_cancel₀ hΔk; linear_combination hE
    have hsq := congrArg (eval x₀) (nrm_sq k)
    simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
    simp only [Dirs.t, Dirs.qT, νX, eval_mul, eval_sub, eval_ofNat, eval_C, eval_dot, eval_add,
      eval_pow, eval_X, eval_one] at hE'
    simp only [n₁, n₂] at hE' hsq ⊢
    rw [hsq]
    linear_combination hE'

/-! ### Converse: every solution comes from a root (no spurious solutions) -/

/-- **R4, converse.** Let `(x₀; w_0, …, w_k)` be any real configuration with non-vertical `F_0`
satisfying all the alignments, where each point `F_j ∩ L_j` exists (`n_j(x₀)·J n_L ≠ 0`). Then,
with no division, `N_j(x₀) = Δ_j(x₀) w_j` for all `j ≤ k`, hence `E(x₀) = 0`; and the offsets are
forced wherever `Δ_j(x₀) ≠ 0`. -/
theorem R4_converse (k : ℕ) (d : Dirs) (cH : ℝ) (oH : ℝ × ℝ) (wL wM : ℕ → ℝ) (cT : ℝ)
    (oT : ℝ × ℝ) (x₀ : ℝ) (w : ℕ → ℝ)
    (hhead : d.hd.1 * refl₁ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
        d.hd.2 * refl₂ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
          (cH - (d.hd.1 * oH.1 + d.hd.2 * oH.2)) = 0)
    (hmeet : ∀ j < k, n₁ j x₀ * (d.L j).2 - n₂ j x₀ * (d.L j).1 ≠ 0)
    (hstep : ∀ j < k, (d.M j).1 * refl₁ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j)) +
        (d.M j).2 * refl₂ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d.L j).1 (d.L j).2 (wL j)) + wM j = 0)
    (htail : d.τ.1 * refl₁ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
        d.τ.2 * refl₂ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
          (cT - (d.τ.1 * oT.1 + d.τ.2 * oT.2)) = 0) :
    (∀ j ≤ k, (d.N cH oH wL wM j).eval x₀ = (d.Δ j).eval x₀ * w j) ∧
      (∀ j ≤ k, (d.Δ j).eval x₀ ≠ 0 → w j = (d.N cH oH wL wM j).eval x₀ / (d.Δ j).eval x₀) ∧
      (d.E k cH oH wL wM cT oT).eval x₀ = 0 := by
  have hN : ∀ j ≤ k, (d.N cH oH wL wM j).eval x₀ = (d.Δ j).eval x₀ * w j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := (al6_iff _ _ _ _ _ _ _ _ (ν_pos 0 x₀)).mp hhead
      have hsq := congrArg (eval x₀) (nrm_sq 0)
      simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
      simp only [Dirs.Δ, Dirs.N, chainΔ, chainN, Dirs.Δ0, Dirs.N0, eval_mul, eval_sub,
        eval_ofNat, eval_C, eval_dot, νX, eval_add, eval_pow, eval_X, eval_one]
      simp only [n₁, n₂] at h ⊢
      rw [← hsq]
      linear_combination -h
    | succ j ih =>
      intro hj
      have ihj := ih (Nat.le_of_succ_le hj)
      have hns := n_succ j x₀
      have h := hstep j hj
      rw [hns.1, hns.2, al10_iff _ _ _ _ _ _ _ _ _ _ (ν_pos j x₀) (hmeet j hj)] at h
      have hsq := congrArg (eval x₀) (nrm_sq j)
      simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
      have hN1 : (d.N cH oH wL wM (j + 1)).eval x₀ = (d.Q j).eval x₀ *
          (d.N cH oH wL wM j).eval x₀ + νX.eval x₀ * (d.β wL wM j).eval x₀ * (d.Δ j).eval x₀ := by
        simp [Dirs.N, Dirs.Δ, chainN]
      have hΔ1 : (d.Δ (j + 1)).eval x₀ = (d.D j).eval x₀ * (d.Δ j).eval x₀ := by
        simp [Dirs.Δ, chainΔ]
      rw [hN1, hΔ1, ihj]
      simp only [Dirs.D, Dirs.Q, Dirs.β, νX, eval_mul, eval_add, eval_neg, eval_ofNat, eval_C,
        eval_dot, eval_pow, eval_X, eval_one, hns.1, hns.2]
      simp only [n₁, n₂] at h hsq ⊢
      rw [← hsq]
      linear_combination (-(eval x₀ (d.Δ j))) * h
  refine ⟨hN, fun j hj hΔ => by rw [hN j hj]; field_simp, ?_⟩
  have hNk := hN k le_rfl
  have h := (al6_iff _ _ _ _ _ _ _ _ (ν_pos k x₀)).mp htail
  have hsq := congrArg (eval x₀) (nrm_sq k)
  simp only [eval_add, eval_pow, νX, eval_X, eval_one] at hsq
  simp only [Dirs.E, eval_sub, eval_mul, hNk]
  simp only [Dirs.t, Dirs.qT, νX, eval_mul, eval_sub, eval_ofNat, eval_C, eval_dot, eval_add,
    eval_pow, eval_X, eval_one]
  simp only [n₁, n₂] at h hsq ⊢
  rw [← hsq]
  linear_combination (eval x₀ (d.Δ k)) * h

end OrigamiMultifold
