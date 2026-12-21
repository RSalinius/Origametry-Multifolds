# AGENTS.md — Origami multipliegue (Hull, *Origametry*, Open Problem 4.2)

## El problema

**OP 4.2** (Hull, *Origametry*, 2020, §4.6): ¿se puede mejorar la cota del Teorema 4.6? Es decir,
¿existe k_n con k_n < n − 2 tal que toda ecuación polinómica de grado n con raíces reales se
resuelva con un k_n-fold (k_n pliegues simultáneos)?

**Teorema 4.6** (Alperin–Lang 2009, *One-, Two-, and Multi-Fold Origami Axioms*, Origami⁴, §8.2,
"Theorem 1"): toda ecuación de grado n con soluciones reales se resuelve con n − 2 pliegues
simultáneos. Construcción (método de Lill): el camino-bala tiene n segmentos y n − 1 giros; los
n − 2 segmentos interiores son los pliegues F_1..F_{n−2}; AL6 para F_1 (foco O) y F_{n−2} (foco T);
AL1 + AL10 en cada uno de los n − 3 giros interiores ⇒ 2(n − 3) + 2 = 2(n − 2) ecuaciones para
2(n − 2) grados de libertad. Reproducido en `scripts/al_multifold.py` (ver `docs/RESULTADOS.md`).

Lectura correcta del problema: la pregunta literal ya tiene respuesta para n = 5 (Nishimura: k_5 = 2)
y para la séptica genérica (König–Nedrenco: 2 pliegues). Lo abierto es una mejora **para todo n**
(k_n ≤ n − 2 − c(n) con c(n) → ∞, o k_n = o(n)) y cualquier **cota inferior** no trivial.

## Notación de Alperin–Lang (Fig. 4)

Pliegues F_a, F_b; FL_F(X) = imagen de X por la reflexión en F; L_F = la recta del pliegue F;
"≅" = incidencia/coincidencia. Sufijo a/b = sobre qué pliegue actúa la forma no simétrica.

| Alineación | Condición | Ec. |
|---|---|---|
| AL1 | FL_{Fa}(L_{Fb}) ≅ L_{Fb}: F_b invariante por F_a ⇔ **F_a ⊥ F_b** (o iguales) | 1 |
| AL2 | FL_{Fa}(L) ≅ L: F_a ⊥ L | 1 |
| AL3 | L_{Fa} ≅ P: F_a pasa por P | 1 |
| AL4 | FL_{Fa}(L) ≅ L_{Fb} | 1 |
| AL5 | FL_{Fa}(P) ≅ L_{Fb}: el reflejo de P cae en F_b | 1 |
| AL6 | FL_{Fa}(P) ≅ L: punto sobre recta (Beloch; F_a tangente a la parábola (P, L)) | 1 |
| AL7 | FL_{Fa}(P) ≅ FL_{Fb}(L) | 1 |
| AL8 | FL_{Fa}(P_1) ≅ FL_{Fb}(P_2) | 2 |
| AL9 | FL_{Fa}(L_1) ≅ FL_{Fb}(L_2) | 2 |
| AL10 | FL_{Fb}(F_a ∩ L_1) ≅ L_2; con L_1 = L_2: **F_a ∩ F_b está en L_1** | 1 |

AL1, AL8, AL9 son simétricas; las otras 7 tienen formas a/b (17 tipos). Recuento de AL: 489 axiomas de
2 pliegues no separables con AL10, 203 sin AL10 (el resumen del artículo dice "15 alineaciones" y
"over 200": no cuadra con el cuerpo). Definición 13: un N-fold axiom es un conjunto minimal de
alineaciones que define un número finito de N-tuplas de pliegues.

Convención de Lill del proyecto (`scripts/lill.py`): f = c_0 xⁿ + … + c_n; tortuga P_0 = O,
d_0 = (1, 0), P_{k+1} = P_k + c_k d_k, d_{k+1} = rot90(d_k); recta ℓ_k por P_k con dirección d_k;
T = P_{n+1}; bala X_k = P_k − x·b_{k−1}·d_k (Horner b_0 = c_0, b_k = x b_{k−1} + c_k); X_n = T ⇔ f(x) = 0.

## Estado del arte (detalle en `docs/LITERATURA.md`)

- Cota superior general: n − 2 (Alperin–Lang 2009; reformulada por Lucero 2019: n pliegues ⇒ grado ≤ n + 2).
- n = 5: 2 pliegues (Nishimura 2015, AL4a6ab). n = 7 genérico: 2 pliegues (König–Nedrenco, AL6ab8).
- No se conoce ninguna mejora publicada para n general ni ninguna cota inferior publicada.
- **Resultado propio (R4, 2026-11-29): k_n ≤ ⌊n/2⌋**, con AL6 + (AL1, AL10 con L_1 ≠ L_2)^{k−1} + AL6
  (`scripts/al10_*.py`). Cota inferior propia (R2, en papel): k_n ≥ log n / (2 log δ).
- Proyecto hermano (OP 4.1, `C:\Users\Gamer\Desktop\Lean Origami`, **sólo lectura**): teorema Lean
  `prime_le_of_inTower` (torres de pasos de grado ≤ D sólo dan primos ≤ D en la clausura normal) y
  obstrucciones para ócticas con 2 pliegues.

## Reglas de trabajo

- Comunicación con el usuario en español.
- Registrar cada resultado en `docs/RESULTADOS.md` con estado: **exacto** (álgebra exacta / certificado),
  **numérico** (no certificado) o **conjetura**; script que lo reproduce y fecha.
- Escepticismo con la literatura: marcar lo no verificado. Distinguir "corte concreto obstruido" de
  "imposible en general".
- Python 3.12 + SymPy 1.14, python-flint 0.9.0, numpy, mpmath. Con python-flint instalado,
  `sympy.factor_list(..., modulus=p)` requiere `SYMPY_GROUND_TYPES=python`.
- Julia 1.13 + HomotopyContinuation.jl: escribir siempre archivos `.jl` (PowerShell rompe las comillas
  de `julia -e`). La monodromía/HC es numérica: no la presentes como certificada.
- MiKTeX disponible para LaTeX.
- Proyecto Lean ya creado en `lean/` (Mathlib copiado del proyecto hermano, sin descargas). Pedir permiso
  antes de cualquier descarga o instalación.
- No modificar nada en el repositorio de Lean Origami.
- Commits directos a `master` cuando el usuario lo pida; sin PRs.
- Lecturas extensas y ejecuciones largas: delegar en subagentes; ejecuciones > 2 min en segundo plano.

## Estructura

- `scripts/lill.py` — Lill, bala, sistema del (n − 2)-fold, cadena AL1+AL10 (con autotest).
- `scripts/al_multifold.py` — verificación de la construcción de Alperin–Lang (n = 3..8).
- `scripts/al10_chain.py`, `al10_proof_check.py`, `al10_verify.py`, `al10_export_hc.py` — R4.
- `scripts/export_hc.py`, `scripts/hc/*.jl` — recuento numérico de soluciones complejas.
- `scripts/data/` — salidas JSON.
- `lean/` — formalización Lean 4/Mathlib de R4 (`OrigamiMultifold/*.lean`; Mathlib copiado localmente en
  `lean/.lake`, no versionado). Compilar con `cd lean; lake build`.
- `paper/r4_note.tex` — nota con R4 y la cota inferior.
- `paper/9osme/r4_9osme.tex` — versión para 9OSME (plantilla oficial; compilar con pdflatex + bibtex).
- `docs/` — literatura, resultados, plan.
