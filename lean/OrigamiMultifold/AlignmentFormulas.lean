import Mathlib

/-!
# The alignment formulas of R4 (Lemmas 5 and 6 of `paper/r4_note.tex`)

Lines are `n₁ X + n₂ Y + w = 0` over a field `K`; `ν = n₁² + n₂²` (nonzero).
Reflection of a point `P` in the line `(n, w)`:  `ρ(P) = P - 2 (n·P + w)/ν · n`.

* `al6_iff`: `ρ_F(O)` lies on `H = (h, w_H)` iff `2 (h·n) w = ν (h·O + w_H) - 2 (n·O)(h·n)`.
* `al10_iff`: with `F' = (n', w')`, `n' = J n = (-n₂, n₁)` (so `F ⟂ F'`, alignment AL1) and lines
  `L = (l, w_L)`, `M = (μ, w_M)` with `l·n' ≠ 0`: the reflection in `F'` of `F ∩ L` lies on `M` iff
  `D w' = Q w + ν β`, where `D = 2 (l·n')(μ·n')`, `Q = -[(μ·n)(l·n') + (μ·n')(l·n)]`,
  `β = (μ·n') w_L + (l·n') w_M`.
-/

namespace OrigamiMultifold

variable {K : Type*} [Field K]

/-- Reflection of the point `(p₁, p₂)` in the line `n₁ X + n₂ Y + w = 0`, first coordinate. -/
def refl₁ (n₁ n₂ w p₁ p₂ : K) : K := p₁ - 2 * (n₁ * p₁ + n₂ * p₂ + w) / (n₁ ^ 2 + n₂ ^ 2) * n₁
/-- second coordinate. -/
def refl₂ (n₁ n₂ w p₁ p₂ : K) : K := p₂ - 2 * (n₁ * p₁ + n₂ * p₂ + w) / (n₁ ^ 2 + n₂ ^ 2) * n₂

/-- Key identity behind Lemma 5. -/
lemma al6_key (n₁ n₂ w o₁ o₂ h₁ h₂ wH : K) (hν : n₁ ^ 2 + n₂ ^ 2 ≠ 0) :
    (h₁ * refl₁ n₁ n₂ w o₁ o₂ + h₂ * refl₂ n₁ n₂ w o₁ o₂ + wH) * (n₁ ^ 2 + n₂ ^ 2) =
      (n₁ ^ 2 + n₂ ^ 2) * (h₁ * o₁ + h₂ * o₂ + wH) -
        2 * (n₁ * o₁ + n₂ * o₂ + w) * (h₁ * n₁ + h₂ * n₂) := by
  unfold refl₁ refl₂
  set ν := n₁ ^ 2 + n₂ ^ 2 with hν'
  field_simp
  ring

/-- **Lemma 5 (AL6).** -/
theorem al6_iff (n₁ n₂ w o₁ o₂ h₁ h₂ wH : K) (hν : n₁ ^ 2 + n₂ ^ 2 ≠ 0) :
    h₁ * refl₁ n₁ n₂ w o₁ o₂ + h₂ * refl₂ n₁ n₂ w o₁ o₂ + wH = 0 ↔
      2 * (h₁ * n₁ + h₂ * n₂) * w =
        (n₁ ^ 2 + n₂ ^ 2) * (h₁ * o₁ + h₂ * o₂ + wH) -
          2 * (n₁ * o₁ + n₂ * o₂) * (h₁ * n₁ + h₂ * n₂) := by
  have key := al6_key n₁ n₂ w o₁ o₂ h₁ h₂ wH hν
  constructor
  · intro hc
    rw [hc, zero_mul] at key
    linear_combination key
  · intro hc
    have h0 : (h₁ * refl₁ n₁ n₂ w o₁ o₂ + h₂ * refl₂ n₁ n₂ w o₁ o₂ + wH) *
        (n₁ ^ 2 + n₂ ^ 2) = 0 := by rw [key]; linear_combination -hc
    exact (mul_eq_zero.mp h0).resolve_right hν

/-- Intersection of `n₁ X + n₂ Y + w = 0` with `l₁ X + l₂ Y + wL = 0` (Cramer), first coordinate. -/
def meet₁ (n₁ n₂ w l₁ l₂ wL : K) : K := (n₂ * wL - l₂ * w) / (n₁ * l₂ - n₂ * l₁)
/-- second coordinate. -/
def meet₂ (n₁ n₂ w l₁ l₂ wL : K) : K := (l₁ * w - n₁ * wL) / (n₁ * l₂ - n₂ * l₁)

lemma meet_on_lines (n₁ n₂ w l₁ l₂ wL : K) (hd : n₁ * l₂ - n₂ * l₁ ≠ 0) :
    n₁ * meet₁ n₁ n₂ w l₁ l₂ wL + n₂ * meet₂ n₁ n₂ w l₁ l₂ wL + w = 0 ∧
    l₁ * meet₁ n₁ n₂ w l₁ l₂ wL + l₂ * meet₂ n₁ n₂ w l₁ l₂ wL + wL = 0 := by
  unfold meet₁ meet₂
  set d := n₁ * l₂ - n₂ * l₁ with hdd
  constructor
  · field_simp; rw [hdd]; ring
  · field_simp; rw [hdd]; ring

/-- Key identity behind Lemma 6: `cond · ν · det = -(D w' - Q w - ν β)`. -/
lemma al10_key (n₁ n₂ w w' l₁ l₂ wL m₁ m₂ wM : K) (hν : n₁ ^ 2 + n₂ ^ 2 ≠ 0)
    (hd : n₁ * l₂ - n₂ * l₁ ≠ 0) :
    (m₁ * refl₁ (-n₂) n₁ w' (meet₁ n₁ n₂ w l₁ l₂ wL) (meet₂ n₁ n₂ w l₁ l₂ wL) +
        m₂ * refl₂ (-n₂) n₁ w' (meet₁ n₁ n₂ w l₁ l₂ wL) (meet₂ n₁ n₂ w l₁ l₂ wL) + wM) *
        ((n₁ ^ 2 + n₂ ^ 2) * (n₁ * l₂ - n₂ * l₁)) =
      -(2 * (l₁ * (-n₂) + l₂ * n₁) * (m₁ * (-n₂) + m₂ * n₁) * w' +
        ((m₁ * n₁ + m₂ * n₂) * (l₁ * (-n₂) + l₂ * n₁) +
            (m₁ * (-n₂) + m₂ * n₁) * (l₁ * n₁ + l₂ * n₂)) * w -
        (n₁ ^ 2 + n₂ ^ 2) * ((m₁ * (-n₂) + m₂ * n₁) * wL + (l₁ * (-n₂) + l₂ * n₁) * wM)) := by
  have hν' : (-n₂) ^ 2 + n₁ ^ 2 ≠ 0 := by
    have : (-n₂) ^ 2 + n₁ ^ 2 = n₁ ^ 2 + n₂ ^ 2 := by ring
    rw [this]; exact hν
  unfold refl₁ refl₂ meet₁ meet₂
  set d := n₁ * l₂ - n₂ * l₁ with hdd
  set ν' := (-n₂) ^ 2 + n₁ ^ 2 with hν''
  have hνν : n₁ ^ 2 + n₂ ^ 2 = ν' := by rw [hν'']; ring
  rw [hνν]
  field_simp
  rw [hdd, hν'']
  ring

/-- **Lemma 6 (AL1 + AL10).** `F = (n, w)`, `F' = (n', w')` with `n' = (-n₂, n₁)` (so `F ⟂ F'`);
the reflection in `F'` of `F ∩ L` lies on `M` iff `D w' = Q w + ν β`. Here `l·n' = n₁ l₂ - n₂ l₁ ≠ 0`
(i.e. `F` meets `L`). -/
theorem al10_iff (n₁ n₂ w w' l₁ l₂ wL m₁ m₂ wM : K) (hν : n₁ ^ 2 + n₂ ^ 2 ≠ 0)
    (hd : n₁ * l₂ - n₂ * l₁ ≠ 0) :
    m₁ * refl₁ (-n₂) n₁ w' (meet₁ n₁ n₂ w l₁ l₂ wL) (meet₂ n₁ n₂ w l₁ l₂ wL) +
        m₂ * refl₂ (-n₂) n₁ w' (meet₁ n₁ n₂ w l₁ l₂ wL) (meet₂ n₁ n₂ w l₁ l₂ wL) + wM = 0 ↔
      2 * (l₁ * (-n₂) + l₂ * n₁) * (m₁ * (-n₂) + m₂ * n₁) * w' =
        -((m₁ * n₁ + m₂ * n₂) * (l₁ * (-n₂) + l₂ * n₁) +
            (m₁ * (-n₂) + m₂ * n₁) * (l₁ * n₁ + l₂ * n₂)) * w +
        (n₁ ^ 2 + n₂ ^ 2) * ((m₁ * (-n₂) + m₂ * n₁) * wL + (l₁ * (-n₂) + l₂ * n₁) * wM) := by
  have key := al10_key n₁ n₂ w w' l₁ l₂ wL m₁ m₂ wM hν hd
  constructor
  · intro hc
    rw [hc, zero_mul] at key
    linear_combination key
  · intro hc
    have h0 := key
    rw [show (2 * (l₁ * (-n₂) + l₂ * n₁) * (m₁ * (-n₂) + m₂ * n₁) * w' +
        ((m₁ * n₁ + m₂ * n₂) * (l₁ * (-n₂) + l₂ * n₁) +
            (m₁ * (-n₂) + m₂ * n₁) * (l₁ * n₁ + l₂ * n₂)) * w -
        (n₁ ^ 2 + n₂ ^ 2) * ((m₁ * (-n₂) + m₂ * n₁) * wL + (l₁ * (-n₂) + l₂ * n₁) * wM)) = 0
        by linear_combination hc, neg_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hν hd)

end OrigamiMultifold
