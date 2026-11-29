# Registro de resultados — Open Problem 4.2

Cada entrada: afirmación, estado (**exacto** / **numérico** / **conjetura**), script y fecha.

## R1. Reproducción de la construcción de Alperin–Lang (n − 2 pliegues) — exacto, 2026-11-29

Scripts: `scripts/lill.py` (autotest), `scripts/al_multifold.py` → `scripts/data/al_multifold.json`.

- Convención de Lill y fórmula del camino-bala X_k = P_k − x·b_{k−1}·d_k (Horner) verificadas
  simbólicamente: ángulos rectos e incidencias para todo x, y |X_n − T| = |f(x)|.
- Sistema: n − 2 rectas incógnita (u_j, v_j, w_j) en una carta afín aleatoria; ecuaciones
  AL6a (grado 2), (AL1, AL10) × (n − 3) (bilineales), AL6b (grado 2).
- Para n = 3, 4, 5, 6, 7, 8: **#ecuaciones = 2(n − 2) = #grados de libertad**; los pliegues leídos del
  camino-bala de cada raíz (polinomios con raíces racionales distintas) satisfacen todas las ecuaciones
  exactamente y el jacobiano tiene rango completo (soluciones aisladas y regulares).
- **Eliminación exacta.** AL6a ⇔ F_1 tangente a la parábola (O, L_1), parametrizada racionalmente por el
  pie t del perpendicular desde O (un punto de ℓ_1); cada par (AL1, AL10) determina F_{j+1} a partir de
  F_j de forma única y lineal (perpendicular por F_j ∩ ℓ_{j+1}); queda la condición AL6b, R(t) = 0.
  Resultado: **R(t) = const · c_0ⁿ f(−t/c_0)**, sin factores espurios ni denominadores (n = 3..8).
  La cadena es una realización geométrica del esquema de Horner: cada pliegue intermedio sube en 1
  el grado en t.
- Caso degenerado: si la bala pasa por un vértice de la tortuga (algún b_j = 0, p. ej. la raíz −3 del
  caso n = 5), un segmento de la bala tiene longitud 0 y "la recta X_jX_{j+1}" no está definida, pero
  la cadena (perpendicular por el punto) sí y la solución sigue siendo regular.
- **Recuento completo** (`scripts/export_hc.py`, `scripts/hc/count_al.jl`, `inspect_al.jl`;
  HomotopyContinuation, homotopía de grado total 2^{2(n−2)}) — **numérico**: n = 6 y 7 dan exactamente
  n soluciones regulares (las raíces) más **una solución espuria singular de multiplicidad alta: todos
  los pliegues iguales a la recta del infinito** (comprobado exactamente: anula todas las ecuaciones,
  porque la recta del infinito es tangente a toda parábola y AL1/AL10 degeneran). En n = 5, HC perdió la
  raíz degenerada −3 (regular según el jacobiano exacto): fallo de camino, no de modelo.
- Salvedad de lectura del texto: en §8.1 del borrador de Alperin–Lang las condiciones AL10 están
  intercambiadas (ver `LITERATURA.md`); la versión correcta es la implementada.

## R2. Cota inferior logarítmica — argumento en papel, 2026-11-29 (pendiente de formalizar)

**Modelo.** Un *paso de k pliegues* sobre un cuerpo F: datos (puntos y rectas) con coordenadas en F y
un k-fold axiom (Def. 13 de Alperin–Lang) cuyas alineaciones dan 2k ecuaciones polinómicas en las 2k
coordenadas de los pliegues, de grado ≤ δ, con un conjunto finito de soluciones (el axioma exige
finitud). Hipótesis (H): las alineaciones son del tipo AL1–AL10 (cada una con ≤ 2 pliegues), lo que da
una δ absoluta. Hay que calcular δ en las coordenadas de recta de AL (xX + yY + 1 = 0): el
encargo propone δ = 4; está pendiente comprobarlo para AL1–AL10.

**Paso 1 (Bézout).** El número de soluciones aisladas de 2k ecuaciones de grado ≤ δ es ≤ δ^{2k}
(Bézout refinado de Fulton, válido aunque haya componentes de dimensión positiva). El conjunto de
soluciones es estable por Gal(F̄/F), así que cada solución genera una extensión de grado
≤ N_k := δ^{2k}. Mejor cota real: N_1 = 3 (Huzita–Justin), N_2 ≤ 21 (cálculo de Gröbner de AL; es
computacional, no un teorema).

**Paso 2 (torres).** Todo número construible con pasos de ≤ k pliegues está en una torre
K = K_0 ⊂ … ⊂ K_m con [K_i : K_{i−1}] ≤ N_k. El grupo G de la clausura normal tiene una serie
subnormal cuyos factores son subgrupos de productos de grupos ⊂ S_{N_k}; por Jordan–Hölder, todo factor
de composición de G lo es de un subgrupo de S_{N_k}.

**Paso 3 (grupo simétrico).** Si x es raíz de un polinomio de grado n ≥ 5 con grupo Sₙ, la clausura
normal de K(x) es la de cuerpo de descomposición: su grupo es Sₙ, un cociente de G, y entonces Aₙ es
factor de composición de G. Luego Aₙ es factor de composición de algún H ≤ S_{N_k}, y
n!/2 ≤ |H| ≤ N_k!. Como (n − 1)! < n!/2 para n ≥ 3, **N_k ≥ n**.
(El argumento con primos de `TowerObstruction.lean` da N_k ≥ p, el mayor primo ≤ n; este es algo más
fuerte.)

**Conclusión (bajo H).** Si los pasos de ≤ k pliegues resuelven toda ecuación de grado n (n ≥ 5) sobre
ℚ con raíces reales, entonces δ^{2k} ≥ n, es decir **k_n ≥ log n / (2 log δ)**; con δ = 4,
k_n ≥ log₁₆ n. Para aplicarlo hacen falta polinomios sobre ℚ totalmente reales con grupo Sₙ, que
existen para todo n (resultado estándar: irreducibilidad de Hilbert en un abierto real); ver la cita.
Vale tanto para un único k-fold como para pasos iterados (la definición de Lucero).

- Con N_2 ≤ 21 (hipótesis computacional de AL): el 2-fold no resuelve la ecuación general de grado
  **n ≥ 22**, una unidad mejor que el n ≥ 23 del proyecto hermano. Es un posible seguimiento allí (no
  se ha tocado ese repositorio).
- Pendiente: (i) calcular δ para AL1–AL10, o mejor una cota multihomogénea; (ii) cita de los polinomios
  totalmente reales con grupo Sₙ; (iii) qué pasa si un N-fold axiom usa alineaciones con composiciones
  de varias reflexiones (Def. 13 no lo excluye: δ crecería con la longitud de la composición, y la cota
  seguiría siendo logarítmica si esa longitud está acotada por k).
- Formalizable en Lean reutilizando la idea de `prime_le_of_inTower` (proponerlo antes de crear el
  proyecto).

## R3. Tramos de longitud cero (coeficientes nulos) — exacto (álgebra elemental), 2026-11-29

Si c_k = 0 para k en un tramo, entonces P_k = P_{k+1} = A y b_k = x·b_{k−1}, y de la fórmula del
camino-bala sale X_{k+1} − A = x·R(X_k − A), con R el giro de 90°. Dentro de un tramo de coeficientes
nulos, la bala es una **espiral de semejanza** de centro A, ángulo 90° y razón x (la raíz): los pliegues
alternan entre dos direcciones perpendiculares, F_{j+2} ∥ F_j, y F_{j+2} = h_{A,−x²}(F_j). No ahorra
pliegues en el esquema de Alperin–Lang (cada giro sigue costando AL1 + AL10), pero dice dónde buscar
una alineación que salte varios giros (ver `PLAN.md`, A2).
