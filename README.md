# Multifold origami — Open Problem 4.2 of *Origametry*

*[Versión en español](README.es.md)*

Research on T. Hull's question (*Origametry*, §4.6, Open Problem 4.2): can every polynomial
equation of degree n with real roots be solved with a k_n-fold (k_n simultaneous creases) where
k_n < n − 2? The bound n − 2 is due to Alperin and Lang (2009), via Lill's method.

## Main results

- **Upper bound: k_n ≤ ⌊n/2⌋.** k simultaneous folds solve every real polynomial equation of degree
  ≤ 2k + 1, using only alignments from the Alperin–Lang list:
  - AL6 (fold a point onto a line) on the first and last crease;
  - between consecutive creases, AL1 (perpendicular) together with AL10 with two *distinct* lines.

  Alperin and Lang used AL10 only with equal lines, which gives one parameter per crease instead of
  two. The data are rational in the coefficients. Example: 2^(1/5) with two folds.
- **Formalised in Lean 4 / Mathlib** (`lean/`): no `sorry`, only the standard axioms. The theorem
  `R4_explicit_roots` fixes explicit directions and states:
  - for every k, every real polynomial of degree ≤ 2k + 3 is the eliminant of the (k + 1)-fold;
  - at every real root (≠ 2, −1/2) the creases satisfy all the alignments.
- **Lower bound: k_n ≥ ⌈log₁₆ n⌉**, in the model where each step yields an isolated solution (e.g. a regular
  one, the Alperin–Lang criterion). The proof:
  - the alignment equations have degree ≤ 4, so by the refined Bézout theorem a k-fold step gives
    field extensions of degree ≤ 16^k;
  - a composition-factor argument with totally real S_n polynomials then forces 16^k ≥ n.
- **Optimality in the linear framework (computer-assisted):** if crease directions are fixed by AL1
  and every other alignment is linear in the offsets, k folds reach at most degree 2k + 2.
- **Nonlinear attempts:** chains of AL8 steps (generalising König–Nedrenco's septic) and hybrids gain
  degree quickly. A 3-fold hybrid is dominant onto degree 13, but inverting it needs an algebraic
  function of degree ≳ 6000 (numerical), so it is not expected to be solvable by single folds.

So, in the stated models, **⌈log₁₆ n⌉ ≤ k_n ≤ ⌊n/2⌋**.

The full write-up is [`paper/r4_note.tex`](paper/r4_note.tex) ([PDF](paper/r4_note.pdf)). The conference
version for 9OSME, shorter and in the official template, is
[`paper/9osme/r4_9osme.tex`](paper/9osme/r4_9osme.tex) ([PDF](paper/9osme/r4_9osme.pdf)). The full note is
the reference version; the conference version omits the longer computational remarks.

## Repository layout

- `paper/` — the note (LaTeX + PDF).
- `lean/` — Lean 4 formalisation (`OrigamiMultifold/*.lean`).
  - `SpanInduction.lean`: the polynomial core.
  - `AlignmentFormulas.lean`: the AL6 / AL10 formulas.
  - `Construction.lean`: the concrete k-fold over ℝ.
  - `Instance.lean`: the hypothesis-free statement.
- `scripts/` — Python (SymPy) and Julia (HomotopyContinuation.jl) computations. Outputs are in
  `scripts/data/`.
- `docs/` — working documents in Spanish: results log (`RESULTADOS.md`), literature report
  (`LITERATURA.md`), priority search, citations and plan.
- `AGENTS.md` — problem statement, Alperin–Lang notation AL1–AL10 and working rules (Spanish).

## Reproducing

The Python scripts need Python 3.12 with SymPy (and numpy/mpmath for some scripts).

```powershell
cd scripts; python lill.py; python al_multifold.py
```

```powershell
cd scripts; python al10_chain.py; python al10_verify.py; python r4_example_quintic.py
```

```powershell
cd scripts; python al_degrees.py
```

The commands above check, in order:
1. the reproduction of the Alperin–Lang (n − 2)-fold;
2. k folds → degree 2k + 1 (exact) and the explicit quintic;
3. the degrees of the alignment equations (δ = 4).

The Lean project uses toolchain `leanprover/lean4:v4.37.0-rc1` and Mathlib. `lake build`
fetches Mathlib if it is not already present (a download of several GB).

```powershell
cd lean; lake build
```

## Literature

- Alperin, Lang, *One-, two-, and multi-fold origami axioms*, Origami⁴ (2009).
- Hull, *Origametry*, CUP (2020).
- Nishimura, *Forum Math.* 27 (2015).
- König, Nedrenco, *Forum Geom.* 16 (2016).
- Lucero, *Int. J. Geom.* 7 (2018) and *Forum Geom.* 19 (2019).

See `docs/LITERATURA.md`.
