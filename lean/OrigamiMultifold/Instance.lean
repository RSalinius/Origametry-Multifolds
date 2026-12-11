import OrigamiMultifold.Construction

/-!
# R4 without hypotheses: an explicit choice of directions that works for every `k`

Directions `hd = (1,-2)`, `L_j = (-1,2)`, `M_j = (2,1)`, `τ = (1,1)` (found by
`scripts/lean_certificates.py`). Then `Q_j = ±(-3X²-8X+3)`, every `D_j = ±2(2X+1)(X-2)`,
`Δ_0 = 2(X-2)`, and the tail form is `±2(X±1)`. All hypotheses of `R4_surj` are discharged with
explicit Bézout certificates, so:

* `R4_explicit`: **for every `k`, every real polynomial of degree `≤ 2k+3` is the eliminant of the
  `(k+1)`-fold with these directions** (offsets depending on `f`);
* `R4_explicit_roots`: moreover, at every real root `x₀ ∉ {2, -1/2}` of `f` the creases
  `F_j : n_j(x₀)·X + w_j = 0` satisfy all the alignments (AL6 head, AL1+AL10 steps, AL6 tail).
  (The two excluded values can be avoided by translating `f` first.)
-/

open Polynomial

namespace OrigamiMultifold

/-- The explicit directions. -/
noncomputable def d₀ : Dirs := ⟨(1, -2), fun _ => (-1, 2), fun _ => (2, 1), (1, 1)⟩

noncomputable def Qe : ℝ[X] := -3 * X ^ 2 - 8 * X + 3
noncomputable def Dp : ℝ[X] := 2 * (2 * X + 1) * (X - 2)

lemma C2 : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2

lemma nrm_succ (j : ℕ) : nrm (j + 1) = (-(nrm j).2, (nrm j).1) := rfl

lemma d₀_Q (j : ℕ) : d₀.Q j = Qe ∨ d₀.Q j = -Qe := by
  simp only [Dirs.Q, nrm_succ]
  rcases nrm_cases j with h | h | h | h <;> rw [h] <;> [left; right; left; right] <;>
    simp [dot, d₀, Qe, C2] <;> ring

lemma d₀_D (j : ℕ) : d₀.D j = Dp ∨ d₀.D j = -Dp := by
  simp only [Dirs.D, nrm_succ]
  rcases nrm_cases j with h | h | h | h <;> rw [h] <;> [left; right; left; right] <;>
    simp [dot, d₀, Dp, C2] <;> ring

lemma d₀_Δ0 : d₀.Δ0 = 2 * X - 4 := by simp [Dirs.Δ0, dot, d₀, nrm, C2]; ring

lemma d₀_t (k : ℕ) : d₀.t k = 2 * (X + 1) ∨ d₀.t k = 2 * (X - 1) ∨ d₀.t k = -(2 * (X + 1)) ∨
    d₀.t k = 2 * (1 - X) := by
  simp only [Dirs.t]
  rcases nrm_cases k with h | h | h | h <;> rw [h] <;> simp [dot, d₀] <;> ring_nf <;> simp

/-- `IsCoprime` from an integer certificate `a Q + b l = 50`. -/
lemma isCoprime_of_cert {Q l a b : ℝ[X]} (h : a * Q + b * l = 50) : IsCoprime Q l := by
  have h50 : C (1 / 50 : ℝ) * 50 = 1 := by
    rw [show (50 : ℝ[X]) = C 50 from (map_ofNat C 50).symm, ← C_mul]; norm_num
  exact ⟨C (1 / 50) * a, C (1 / 50) * b, by linear_combination C (1 / 50 : ℝ) * h + h50⟩

lemma cop_ν : IsCoprime Qe νX :=
  isCoprime_of_cert (a := 4 * X + 3) (b := 12 * X + 41) (by simp only [Qe, νX]; ring)

lemma cop_Δ0 : IsCoprime Qe (2 * X - 4) :=
  isCoprime_of_cert (a := -2) (b := -3 * X - 14) (by simp only [Qe]; ring)

lemma cop_Dp : IsCoprime Qe Dp :=
  isCoprime_of_cert (a := 6 - 4 * X) (b := -3 * X - 8) (by simp only [Qe, Dp]; ring)

lemma cop_Δ (j : ℕ) : IsCoprime Qe (d₀.Δ j) := by
  induction j with
  | zero => simpa [Dirs.Δ, chainΔ, d₀_Δ0] using cop_Δ0
  | succ j ih =>
    simp only [Dirs.Δ, chainΔ] at ih ⊢
    refine IsCoprime.mul_right ?_ ih
    rcases d₀_D j with h | h <;> rw [h]
    · exact cop_Dp
    · exact cop_Dp.neg_right

lemma d₀_hQ (j : ℕ) : (d₀.Q j).natDegree = 2 := by
  have hQe : Qe.natDegree = 2 := by unfold Qe; compute_degree!
  rcases d₀_Q j with h | h <;> rw [h]
  · exact hQe
  · rw [natDegree_neg]; exact hQe

lemma d₀_hcop (j : ℕ) : IsCoprime (d₀.Q j) (νX * d₀.Δ j) := by
  have hc : IsCoprime Qe (νX * d₀.Δ j) := IsCoprime.mul_right cop_ν (cop_Δ j)
  rcases d₀_Q j with h | h <;> rw [h]
  · exact hc
  · exact hc.neg_left

lemma d₀_LM (j : ℕ) : (d₀.M j).1 * (d₀.L j).2 - (d₀.M j).2 * (d₀.L j).1 ≠ 0 := by
  simp [d₀]; norm_num

/-- `Δ_j(x) ≠ 0` away from `2` and `-1/2`. -/
lemma d₀_Δ_eval (j : ℕ) (x : ℝ) (h2 : x ≠ 2) (h12 : x ≠ -1 / 2) : (d₀.Δ j).eval x ≠ 0 := by
  induction j with
  | zero =>
    simp only [Dirs.Δ, chainΔ, d₀_Δ0, eval_sub, eval_mul, eval_ofNat, eval_X]
    intro h; apply h2; linarith
  | succ j ih =>
    simp only [Dirs.Δ, chainΔ, eval_mul] at ih ⊢
    refine mul_ne_zero ?_ ih
    have hDp : Dp.eval x ≠ 0 := by
      simp only [Dp, eval_mul, eval_add, eval_sub, eval_ofNat, eval_X, eval_one]
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · intro h; apply h12; linarith
      · intro h; apply h2; linarith
    rcases d₀_D j with h | h <;> rw [h]
    · exact hDp
    · rw [eval_neg]; exact neg_ne_zero.mpr hDp

/-- **R4, unconditional polynomial form.** For every `k`, every real polynomial of degree
`≤ 2k+3` is the eliminant of the `(k+1)`-fold with the directions `d₀`. -/
theorem R4_explicit (k : ℕ) :
    ∀ f ∈ degreeLT ℝ (2 * k + 4), ∃ cH oH wL wM cT oT, d₀.E k cH oH wL wM cT oT = f := by
  have hh : ¬((d₀.hd).1 = 0 ∧ (d₀.hd).2 = 0) := by simp [d₀]
  have hτ : ¬((d₀.τ).1 = 0 ∧ (d₀.τ).2 = 0) := by simp [d₀]
  -- the tail form is linear with root ±1, where Δ_k does not vanish
  have key : ∃ r : ℝ, (d₀.t k).natDegree = 1 ∧ (d₀.t k).IsRoot r ∧ (d₀.Δ k).eval r ≠ 0 := by
    rcases d₀_t k with h | h | h | h <;> rw [h]
    · refine ⟨-1, by compute_degree!, by simp, d₀_Δ_eval k _ (by norm_num) (by norm_num)⟩
    · refine ⟨1, by compute_degree!, by simp, d₀_Δ_eval k _ (by norm_num) (by norm_num)⟩
    · refine ⟨-1, by rw [natDegree_neg]; compute_degree!, by simp,
        d₀_Δ_eval k _ (by norm_num) (by norm_num)⟩
    · refine ⟨1, by compute_degree!, by simp, d₀_Δ_eval k _ (by norm_num) (by norm_num)⟩
  obtain ⟨r, ht, hr, hΔr⟩ := key
  exact R4_surj k d₀ hh hτ d₀_LM d₀_hQ d₀_hcop ht r hr hΔr

/-- **R4, unconditional geometric form.** For every `k` and every real polynomial `f` of degree
`≤ 2k+3` there are data for the `(k+1)`-fold with directions `d₀` whose eliminant is `f`, and at
every real root `x₀ ∉ {2, -1/2}` of `f` the creases built from `x₀` satisfy every alignment. -/
theorem R4_explicit_roots (k : ℕ) (f : ℝ[X]) (hf : f ∈ degreeLT ℝ (2 * k + 4)) :
    ∃ cH oH wL wM cT oT, d₀.E k cH oH wL wM cT oT = f ∧
      ∀ x₀ : ℝ, f.eval x₀ = 0 → x₀ ≠ 2 → x₀ ≠ -1 / 2 →
        let w : ℕ → ℝ := fun j => (d₀.N cH oH wL wM j).eval x₀ / (d₀.Δ j).eval x₀
        (d₀.hd.1 * refl₁ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
            d₀.hd.2 * refl₂ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
              (cH - (d₀.hd.1 * oH.1 + d₀.hd.2 * oH.2)) = 0) ∧
        (∀ j < k, n₁ j x₀ * n₁ (j + 1) x₀ + n₂ j x₀ * n₂ (j + 1) x₀ = 0 ∧
          (d₀.M j).1 * refl₁ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
              (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j))
              (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j)) +
            (d₀.M j).2 * refl₂ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
              (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j))
              (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j)) + wM j = 0) ∧
        (d₀.τ.1 * refl₁ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
            d₀.τ.2 * refl₂ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
              (cT - (d₀.τ.1 * oT.1 + d₀.τ.2 * oT.2)) = 0) := by
  obtain ⟨cH, oH, wL, wM, cT, oT, hE⟩ := R4_explicit k f hf
  refine ⟨cH, oH, wL, wM, cT, oT, hE, ?_⟩
  intro x₀ hx h2 h12
  exact R4_solution k d₀ cH oH wL wM cT oT x₀ (by rw [hE]; exact hx)
    (fun j _ => d₀_Δ_eval j x₀ h2 h12)

/-- **R4, unconditional converse.** If `d₀.E k … = f`, every real configuration satisfying all the
alignments (with the points `F_j ∩ L_j` defined) has slope parameter a root of `f`. -/
theorem R4_explicit_converse (k : ℕ) (f : ℝ[X]) (cH : ℝ) (oH : ℝ × ℝ) (wL wM : ℕ → ℝ) (cT : ℝ)
    (oT : ℝ × ℝ) (hE : d₀.E k cH oH wL wM cT oT = f) (x₀ : ℝ) (w : ℕ → ℝ)
    (hhead : d₀.hd.1 * refl₁ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
        d₀.hd.2 * refl₂ (n₁ 0 x₀) (n₂ 0 x₀) (w 0) oH.1 oH.2 +
          (cH - (d₀.hd.1 * oH.1 + d₀.hd.2 * oH.2)) = 0)
    (hmeet : ∀ j < k, n₁ j x₀ * (d₀.L j).2 - n₂ j x₀ * (d₀.L j).1 ≠ 0)
    (hstep : ∀ j < k, (d₀.M j).1 * refl₁ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j)) +
        (d₀.M j).2 * refl₂ (n₁ (j + 1) x₀) (n₂ (j + 1) x₀) (w (j + 1))
          (meet₁ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j))
          (meet₂ (n₁ j x₀) (n₂ j x₀) (w j) (d₀.L j).1 (d₀.L j).2 (wL j)) + wM j = 0)
    (htail : d₀.τ.1 * refl₁ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
        d₀.τ.2 * refl₂ (n₁ k x₀) (n₂ k x₀) (w k) oT.1 oT.2 +
          (cT - (d₀.τ.1 * oT.1 + d₀.τ.2 * oT.2)) = 0) :
    f.eval x₀ = 0 := by
  rw [← hE]
  exact (R4_converse k d₀ cH oH wL wM cT oT x₀ w hhead hmeet hstep htail).2.2

end OrigamiMultifold
