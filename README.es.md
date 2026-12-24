# Origami multipliegue — Open Problem 4.2 de *Origametry*

*[English version](README.md)*

Investigación sobre la pregunta de T. Hull (*Origametry*, §4.6, OP 4.2): ¿se resuelve toda ecuación
de grado n con raíces reales con k_n < n − 2 pliegues simultáneos? La cota n − 2 es de
Alperin–Lang (2009), vía el método de Lill.

## Resultados principales

- **Cota superior: k_n ≤ ⌊n/2⌋.** k pliegues simultáneos resuelven toda ecuación real de grado
  ≤ 2k + 1, sólo con alineaciones de la lista de Alperin–Lang:
  - AL6 en el primer y en el último pliegue;
  - entre pliegues consecutivos, AL1 junto con AL10 con dos rectas *distintas*.

  Alperin–Lang usaban AL10 sólo con rectas iguales, lo que da un parámetro por pliegue en vez de dos.
  Los datos son racionales en los coeficientes. Ejemplo: 2^(1/5) con 2 pliegues.
- **Formalizado en Lean 4 / Mathlib** (`lean/`): sin `sorry`, sólo con los axiomas estándar. El
  teorema `R4_explicit_roots` fija unas direcciones explícitas y afirma:
  - para todo k, todo polinomio real de grado ≤ 2k + 3 es el eliminante del (k + 1)-fold;
  - en toda raíz real (≠ 2, −1/2), los pliegues cumplen todas las alineaciones.
- **Cota inferior: k_n ≥ ⌈log₁₆ n⌉**, en el modelo donde cada paso da una solución aislada (por ejemplo,
  regular: el criterio de Alperin–Lang). La demostración:
  - las ecuaciones de alineación tienen grado ≤ 4, así que por el Bézout refinado un paso de k
    pliegues da extensiones de grado ≤ 16^k;
  - un argumento de factores de composición con polinomios totalmente reales de grupo Sₙ obliga
    entonces a 16^k ≥ n.
- **Optimalidad en el marco lineal (con ayuda del ordenador):** si las direcciones de los pliegues se
  fijan con AL1 y las demás alineaciones son lineales en los desplazamientos, k pliegues no pasan de
  grado 2k + 2.
- **Intentos no lineales:** las cadenas de pasos AL8 (que generalizan la séptica de König–Nedrenco) y
  los híbridos suben el grado deprisa. Un híbrido de 3 pliegues es dominante sobre el grado 13, pero
  invertirlo requiere una función algebraica de grado ≳ 6000 (numérico), así que no se espera que
  sea resoluble con pliegues simples.

Así, en los modelos indicados, **⌈log₁₆ n⌉ ≤ k_n ≤ ⌊n/2⌋**.

La nota completa es [`paper/r4_note.tex`](paper/r4_note.tex) ([PDF](paper/r4_note.pdf)). La versión para
9OSME, más corta y con la plantilla oficial, es
[`paper/9osme/r4_9osme.tex`](paper/9osme/r4_9osme.tex) ([PDF](paper/9osme/r4_9osme.pdf)). La nota completa es
la versión de referencia; la de congreso omite las observaciones computacionales largas.

## Estructura

- `paper/` — la nota (LaTeX + PDF).
- `lean/` — formalización en Lean 4 (`OrigamiMultifold/*.lean`).
- `scripts/` — cálculos en Python (SymPy) y Julia (HomotopyContinuation.jl). Las salidas están en
  `scripts/data/`.
- `docs/` — registro de resultados (`RESULTADOS.md`), literatura (`LITERATURA.md`), búsqueda de
  prioridad, citas y plan.
- `AGENTS.md` — el problema, la notación AL1–AL10 de Alperin–Lang y las reglas de trabajo.

## Reproducir

```powershell
cd scripts; python lill.py; python al_multifold.py
```

```powershell
cd scripts; python al10_chain.py; python al10_verify.py; python r4_example_quintic.py
```

```powershell
cd lean; lake build
```
