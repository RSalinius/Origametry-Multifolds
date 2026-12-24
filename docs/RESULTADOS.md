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

### R2' — versión rigurosa (2026-12-09)

Script: `scripts/al_degrees.py` (exacto); citas en `docs/CITAS_cota_inferior.md`.

**δ = 4 (exacto).** En las coordenadas de recta de Alperin–Lang ((X, Y) ↔ xX + yY + 1 = 0;
el origen se aparta de los pliegues de un paso con una traslación racional), tras quitar
denominadores, los grados totales en las coordenadas de los pliegues son:

| Grado | Alineaciones |
|---|---|
| 1 | A4, A5, AL2, AL3 |
| 2 | A1, A2, A3, AL1, AL6 |
| 3 | AL4, AL5, AL10 |
| 4 | AL7, AL8, AL9 |

Quitar denominadores |n|² conserva toda solución regular con |n|² ≠ 0.

**Modelo M.**
- *Paso de k pliegues sobre F ⊂ ℝ:* datos en F; 2k ecuaciones de la lista {A1–A5, AL1–AL10} en las
  2k coordenadas de los pliegues; el paso produce una solución real **regular** (jacobiano no
  singular). Es el criterio de Alperin–Lang, que descartan las combinaciones sin 4 valores singulares
  no nulos, y lo cumplen las construcciones de R4.
- *Construcción:* sucesión finita de pasos con ≤ k pliegues, más intersecciones de rectas (grado 1).

**Proposición (exacta en el modelo M).**
(i) Cada paso de k pliegues da una extensión de grado ≤ 4^{2k} = 16^k.
(ii) Si las construcciones con pasos de ≤ k pliegues resuelven toda ecuación de grado n con raíces
reales sobre ℚ, entonces 16^k ≥ n. Es decir, **k_n ≥ ⌈log₁₆ n⌉**.

*Demostración.*
(i) Una solución regular es un punto aislado de la variedad compleja. Gal(F̄/F) permuta los puntos
aislados, y su número es ≤ ∏ grados ≤ 4^{2k} por el Bézout refinado (Fulton, *Intersection Theory*,
Ex. 8.4.6 y Thm. 12.3, en versión afín por homogeneización). Así, [F(solución) : F] ≤ 16^k.
(ii) Sea f ∈ ℚ[x] de grado n, con n raíces reales y grupo Sₙ. Existe: se toma g = Tₙ + εx (Chebyshev
perturbado), que es de Morse y tal que g − t tiene n raíces reales para t en un intervalo I. Por
Serre, *Topics in Galois Theory*, Thm. 4.4.1, Gal(g − T / ℚ(T)) = Sₙ. Por la irreducibilidad de
Hilbert (Prop. 3.3.5 y Prop. 3.4.3), un intervalo no cabe en un conjunto delgado, así que hay t ∈ I ∩ ℚ
con grupo Sₙ. Una raíz x de f está en una torre con pasos de grado ≤ N = 16^k. El grupo de la
clausura normal tiene una serie subnormal cuyos factores son subgrupos de productos de subgrupos de
S_N. Aₙ (n ≥ 5) es factor de composición, así que es factor de composición de un H ≤ S_N, y
n!/2 ≤ N!. Como (n − 1)! < n!/2, se concluye N ≥ n. ∎

**Observaciones.**
- La escala de k_n queda entre **log₁₆ n** y **n/2** (R4), ambas cotas demostradas en sus modelos.
- Fuera del modelo M (soluciones no regulares, o alineaciones que componen reflexiones en varios
  pliegues) la cota no está demostrada. La Def. 13 de Alperin–Lang es más laxa que M.
- Con la cota computacional de 21 soluciones para los 2FA (no es un teorema), el argumento por
  factores de composición da que 2 pliegues no resuelven el grado general n ≥ 22, en vez de n ≥ 23.

## R3. Tramos de longitud cero (coeficientes nulos) — exacto (álgebra elemental), 2026-11-29

Si c_k = 0 para k en un tramo, entonces P_k = P_{k+1} = A y b_k = x·b_{k−1}, y de la fórmula del
camino-bala sale X_{k+1} − A = x·R(X_k − A), con R el giro de 90°. Dentro de un tramo de coeficientes
nulos, la bala es una **espiral de semejanza** de centro A, ángulo 90° y razón x (la raíz): los pliegues
alternan entre dos direcciones perpendiculares, F_{j+2} ∥ F_j, y F_{j+2} = h_{A,−x²}(F_j). No ahorra
pliegues en el esquema de Alperin–Lang (cada giro sigue costando AL1 + AL10), pero dice dónde buscar
una alineación que salte varios giros (ver `PLAN.md`, A2).

## R4. **k pliegues resuelven grado 2k + 1: k_n ≤ ⌊n/2⌋** — demostración + verificación exacta, 2026-11-29

Scripts: `scripts/al10_chain.py` (dominancia, k = 1..6; `data/al10_chain.json`),
`scripts/al10_proof_check.py` (lemas con direcciones simbólicas), `scripts/al10_verify.py`
(extremo a extremo, exacto), `scripts/al10_export_hc.py` + `scripts/hc/count_al10.jl` (recuento, numérico).

**Construcción (el "k-fold AL10 general").** Pliegues F_1..F_k; datos: punto O_h y recta H, rectas
L_j, M_j (j = 1..k−1), punto O_t y recta T.
- AL6 (cabeza): el reflejo de O_h en F_1 está en H.
- Para j = 1..k−1: **AL1** F_j ⊥ F_{j+1}, y **AL10 con L_1 ≠ L_2**: el reflejo en F_{j+1} del punto
  F_j ∩ L_j está en M_j.
- AL6 (cola): el reflejo de O_t en F_k está en T.

En total 1 + 2(k − 1) + 1 = 2k condiciones para 2k grados de libertad, todas alineaciones de
Alperin–Lang entre pares de pliegues. Alperin–Lang usan el caso L_j = M_j, y por eso necesitan n − 2
pliegues: con L_j = M_j cada pliegue aporta un parámetro, y con L_j ≠ M_j aporta dos.

**Teorema (R4).** Para todo k ≥ 1 y todo polinomio real f de grado n ≤ 2k + 1, existen datos con
coordenadas en ℚ(coeficientes de f) tales que las soluciones reales de ese k-fold son exactamente las
raíces reales de f: x es la pendiente de F_1 (normal (x, 1)). Por tanto
**k_n ≤ ⌈(n − 1)/2⌉ = ⌊n/2⌋** (n ≥ 3), frente a n − 2 del Teorema 4.6.
Casos: n = 5 → 2 pliegues (nueva prueba del teorema de Nishimura, con el 2FA AL16ab10a); n = 6, 7 → 3;
n = 8, 9 → 4.

**Demostración.** Por AL1, todas las direcciones quedan fijadas por x: normales alternas (x, 1) y
(1, −x). Con las direcciones fijas, cada alineación es **lineal** en los desplazamientos w_j de los
pliegues y en los desplazamientos de los datos (`al10_proof_check.py`, simbólico):
- (H) cabeza: ν_H(x)·w_1 = q_1(x), con ν_H lineal fijo (sólo depende de la dirección de H) y q_1
  recorriendo **todo** P_2 (polinomios de grado ≤ 2) al variar O_h y el desplazamiento de H;
- (S) paso: D_j(x)·w_{j+1} = Q_j(x)·w_j + (1 + x²)·β_j(x), con D_j = 2λ_jμ_j (formas lineales de las
  direcciones de L_j y M_j), Q_j cuadrático fijo y β_j recorriendo **todo** P_1 al variar los
  desplazamientos de L_j, M_j (si L_j ∦ M_j);
- (T) cola: análogo a (H), con ν_T y q_T ∈ P_2.

Escribiendo w_j = N_j/Δ_j, con Δ_1 = ν_H, Δ_{j+1} = D_jΔ_j y N_{j+1} = Q_jN_j + (1 + x²)β_jΔ_j, la
condición final es E = ν_T·N_k − q_T·Δ_k = 0, con deg Δ_k = 2k − 1.

*Inducción:* {N_j} = P_{2j}. Es cierto para j = 1. Si lo es para j, entonces
{N_{j+1}} = Q_j·P_{2j} + (1 + x²)Δ_j·P_1. Si gcd(Q_j, (1 + x²)Δ_j) = 1, la suma es directa (Q_j | B con
deg B ≤ 1 obliga a B = 0) y tiene dimensión 2j + 3 = dim P_{2j+2}. Al final,
ν_T·P_{2k} + Δ_k·P_2 = P_{2k+1} si ν_T ∤ Δ_k: ν_T·P_{2k} son los múltiplos de ν_T y Δ_k no se anula en
su raíz.

*Coprimalidad:* se cumple para direcciones genéricas. Res(Q_j, 1 + x²) = 4|n_L|²|n_M|² ≠ 0;
Res(Q_j, D_j) ≠ 0 si L_j ∦ M_j; y Res(Q_j, ν) es una forma cuadrática no nula en la dirección ν.

*Conclusión:* como E es lineal en los desplazamientos de los datos, el mapa datos → coeficientes de E
es lineal y **sobreyectivo**. Para cada f existen datos racionales con E = f, que se obtienen
resolviendo un sistema lineal. Se eligen direcciones racionales que eviten el conjunto finito de
valores malos, incluido que una raíz de f anule ν_H o algún D_i. Para cada raíz real x_0, los
w_j = N_j(x_0)/Δ_j(x_0) son reales y únicos, y dan pliegues reales que cumplen todas las alineaciones.
Recíprocamente, toda solución con pliegues reales finitos tiene direcciones alternas con un x común y
cumple E(x) = 0. Las soluciones son finitas, porque E = f ≠ 0 (más quizá x = ∞ si deg f < 2k + 1). ∎
Los pasos de álgebra lineal están comprobados simbólicamente; el texto de la demostración está
pendiente de una revisión cuidadosa.

**Verificación.**
- Dominancia: el rango del mapa lineal datos → coeficientes es 2k + 2, es decir, el mapa es
  sobreyectivo, para k = 1..6, con tres variantes de orientación de AL10. El eliminante tiene grado
  exactamente 2k + 1 y no tiene factores espurios. **Exacto.**
- Extremo a extremo con datos racionales (`al10_verify.py`), para (k, grado) = (2, 5), (3, 7), (3, 6)
  y (4, 9) con raíces racionales: se cumple E = f; todas las alineaciones son exactas en cada raíz,
  según una implementación geométrica independiente (`lill.py`); y el jacobiano del sistema completo
  (3k coordenadas de recta) tiene rango completo. **Exacto.**
- Sistema completo con HomotopyContinuation (carta a₁u + a₂v = 1): el número de caminos es igual al
  grado (5 y 7) y los extremos son las raíces conocidas, sin soluciones finitas espurias; en ambos
  casos se perdió el camino de x = 1. **Numérico:** los números de condición son ~10²⁷ por la escala
  de los coeficientes, y HC etiqueta los extremos como "singulares" aunque el jacobiano exacto es
  regular.
  - Si se admite la recta del infinito como pliegue, aparece una componente espuria de dimensión
    positiva: un pliegue igual a la recta del infinito anula AL1, AL10 y AL6. No es un pliegue, y la
    Def. 13 de Alperin–Lang ("finite region of the plane") la excluye.
- **Prioridad** (búsqueda dirigida 2026-11-29; `PRIORIDAD_raw.md` y `LITERATURA.md`):
  - No se encontró ningún precedente para k general. Alperin–Lang definen AL10 con L_1, L_2
    generales y listan AL16ab10a, pero no dan su grado y sólo lo usan con L_1 = L_2.
  - Formulación honesta: **primera mejora de n − 2 válida para todo n**. No es la mejor cota en todos
    los n:
    - n = 5 ya se conocía con 2 pliegues (Nishimura; Lucero). Lo nuestro es otra prueba, con otro axioma.
    - Para n = 6 y 7, König–Nedrenco resuelven la séptica genérica con 2 pliegues, mientras R4 da 3
      pliegues para toda séptica.
  - Sin verificar: la lista de citas de Alperin–Lang (Semantic Scholar limitó las peticiones), un
    PDF de RIMS Kôkyûroku que no se pudo extraer y una quíntica de 4 pliegues atribuida a Ghourabi
    et al., vista sólo de segunda mano.

### R4 en Lean 4 / Mathlib — formalizado, 2026-12-09

Proyecto `lean/` (toolchain v4.37.0-rc1; Mathlib copiado localmente del proyecto hermano, sin
descargas). `lake build` sin errores ni `sorry`. `#print axioms` de los teoremas principales sólo
muestra `propext`, `Classical.choice` y `Quot.sound`.

- `SpanInduction.lean`: el núcleo algebraico.
  - `step_surj`: Q de grado 2 coprimo con R da Q·P_{m+1} + R·P_2 = P_{m+3}.
  - `chain_surj`: los N_j recorren P_{2j+2}.
  - `tail_surj`: en la cola basta una constante.
  - `eliminant_surj`: el eliminante recorre P_{2k+3} (k pasos, k + 1 pliegues).
- `AlignmentFormulas.lean`: Lemas 5 y 6 de la nota (`al6_iff`, `al10_iff`), como identidades sobre
  cualquier cuerpo con las fórmulas explícitas de reflexión e intersección.
- `Construction.lean`: la construcción concreta sobre ℝ[X].
  - `head_span` y `step_span`: los datos recorren P_2 y P_1.
  - `R4_surj`: forma polinómica, con las hipótesis genéricas explícitas.
  - `R4_solution`: forma geométrica. En cada raíz real con denominadores no nulos, los pliegues
    F_j : n_j(x₀)·X + N_j(x₀)/Δ_j(x₀) = 0 cumplen AL6 en la cabeza, AL1 + AL10 en cada paso y AL6
    en la cola.
- `Instance.lean`: **sin hipótesis.** Con las direcciones hd = (1, −2), L = (−1, 2), M = (2, 1) y
  τ = (1, 1), todas las hipótesis se verifican para todo k, con certificados de Bézout enteros
  (`scripts/lean_certificates.py`).
  - **`R4_explicit`**: para todo k, todo f ∈ ℝ[X] de grado ≤ 2k + 3 es el eliminante del (k + 1)-fold.
  - **`R4_explicit_roots`**: además, en toda raíz real x₀ ∉ {2, −1/2} de f, los pliegues cumplen
    todas las alineaciones. Los dos valores excluidos se evitan trasladando f.
- No formalizado:
  - el lema de coprimalidad genérica (Lema 7(c)), innecesario gracias a `Instance.lean`;
  - la cota inferior (R2'), que requiere el Bézout refinado y la irreducibilidad de Hilbert, ausentes
    en Mathlib en esta forma;
  - la caracterización de que *toda* solución real proviene de una raíz.

### R4 — correcciones tras la revisión del profesor (2026-12-11)

Fuente: `Downloads/feedback_ricardo.txt`, §1. Todo está aplicado en `paper/r4_note.tex`.

- **1.1 (hueco):** la suma directa Q_j·P_{2j} + νΔ_j·P_1 necesita deg Q_j = 2 exactamente; el
  coeficiente de x² es ∓(l₁m₂ + l₂m₁). Se añade a la elección genérica (deg Q_j = deg D_j = 2) como
  Lema 7(c). El 7(d) admite z = ∞. En Lean ya era una hipótesis (`hQ`), verificada en `Instance.lean`.
- **1.2 (hueco):** recíproco sin divisiones (Lema 8): en cualquier solución, N_j(x) = Δ_j(x)·w_j y
  E(x) = Δ_k(x)·(t·w_k − q_T) = 0. Se adopta la convención de que el punto virtual F_j ∩ L_j debe
  existir. **Formalizado:** `R4_converse` y `R4_explicit_converse` (sólo axiomas estándar).
- **1.3:** pliegue vertical, tratado con la pendiente homogénea (x : y). Sólo hay solución vertical si
  deg f < 2k + 1, y es única si Δ_k(∞) ≠ 0. No formalizado.
- **1.4:** Proposición 9: 𝒜_k es un axioma de k pliegues. Es finito; es minimal, porque es regular en
  raíces simples (sistema triangular); y es no separable (recuento ≤ 2|S| − 1).
- **1.5:** en el borrador de Alperin–Lang no hay una tabla de los 489 axiomas. Sólo dan complejidades
  de AL3ab*, AL3a6b* y AL6ab*. AL16ab10a aparece sólo para la cuártica, con L₁ = L₂ y sin grado. La
  nota reconoce que k = 2 puede estar implícito en su enumeración; la aportación es la cadena para
  todo k. **Cerrado (2026-12-12) con la versión publicada** (*Origami⁴*, pp. 382–387): la lista de
  489 axiomas sólo da nombres y no hay grado para AL16ab10a. La nota cita las páginas exactas. De
  paso se corrigió la frase "They conjectured this to be optimal": la conjetura sólo está en el
  preprint antiguo de langorigami.com; la versión publicada plantea una pregunta (p. 391).
- **1.6:** el modelo de la cota inferior usa soluciones "aisladas" en vez de "regulares", con la
  salvedad explícita sobre las soluciones aisladas en ℝ pero no en ℂ. Se dice que se permiten torres y
  se añade el Apéndice A con la derivación a mano de los grados. La cita de Serre se reformula: Thm.
  4.4.1 y las estimaciones de conteo de §3.4.
- **1.7:** la optimalidad lineal queda marcada como "observación computacional" y el híbrido de grado
  13 como "numérico".
- **1.8:** el resumen y la introducción precisan el alcance de Lean (direcciones fijas, ambos
  sentidos, sin el caso vertical).
- **Nuevo ejemplo k = 3** (`scripts/r4_example_septic.py`): f = x⁷ − x − 1 (grupo S₇) con 3 pliegues y
  datos enteros. E = 540000·f exactamente; residuos < 2·10⁻¹³ en la raíz real. Comparación con
  König–Nedrenco: ellos usan 2 pliegues, sólo para la séptica genérica y con una ecuación auxiliar
  cuártica; aquí son 3 pliegues, para toda séptica y con datos racionales.

## R5. ¿Ritmo mayor que 2 por pliegue? — 2026-11-29

**Dos nociones de "resolver".** (i) *Inversión lineal*: E es lineal en los datos, así que para cada f
los datos salen racionales (R4). (ii) *Dominancia*: el mapa datos → coeficientes de E tiene jacobiano
de rango completo, así que se resuelven las ecuaciones **genéricas** de grado N, siempre que se pueda
**invertir**, es decir, encontrar datos reales construibles con 1 pliegue sobre ℚ(f). Así es como
funciona König–Nedrenco, que tiene una ecuación auxiliar de grado 8 par. La dominancia es necesaria,
no suficiente.

**R5a. En el marco lineal el ritmo 2 es óptimo (exacto, salvo ±1).** Scripts: `rows_enum.py`,
`rows_degree_bound.py`, `search_linear.py`, `search_nonlinear_dirs.py`.
- Filas de acoplamiento con pliegues perpendiculares o paralelos (AL5, AL7, AL8, AL10, ambas
  orientaciones): ritmo min(grado que sube, parámetros) ≤ 2, y sólo AL10 general alcanza 2. AL7 se
  reduce a una única combinación de los datos (con F ⊥ G, ρ_Fρ_G es la simetría central en F ∩ G).
- Grado de fila ≤ 2 para direcciones de clase A/B, para direcciones constantes (AL2) y para filas de un
  solo pliegue (AL3, AL6). Como E es un determinante (k + 1) × (k + 1), **deg E ≤ 2k + 2**: en este marco
  k pliegues no pasan de grado 2k + 2, y R4 alcanza 2k + 1.
- Las filas sólo llegan a grado 3 cuando hay direcciones giradas un ángulo fijo, que es lo que da
  AL9; pero AL9 consume las dos condiciones del pliegue.
- Búsqueda exhaustiva con k = 2 (direcciones por AL1 o AL9, todas las filas, cualquier par): el grado
  máximo con inversión lineal es **5**, y sólo lo alcanza la configuración de R4. Dejando también libres
  las direcciones de los datos (parámetros no lineales), ninguna configuración perpendicular pasa de
  grado genuino 5.
- k = 3 (muestra aleatoria de 3000 de 72 792 configuraciones; `data/search_linear_k3.txt`): el grado
  máximo con inversión lineal es **7 = 2k + 1**, y una sola configuración lo alcanza (AL6 + AL10 general
  + AL6, en estrella F_0–F_1, F_0–F_2: equivale a la cadena de R4). Ninguna llega a 8.

**R5b. Cadenas no lineales con AL8, que generalizan König–Nedrenco** (`al8_chain.py`,
`hybrid_chain.py`). F_1 cumple AL6; en cada paso F_{j+1} es la mediatriz de S_j y ρ_{F_j}(Q_j) (AL8);
F_k cumple AL6.
- k = 2: grado 7, dominante (rango 8/8): reproduce a König–Nedrenco.
- k = 3 (AL8, AL8): grado 15 irreducible, rango 15/16. **No es dominante: falta un parámetro.**
  El grado se duplica en cada paso, pero cada paso sólo aporta 4 parámetros.
- **Híbrido k = 3 (AL8 y luego AL1 + AL10): factor genuino de grado 13** (más el factor isótropo
  |n_{F_1}|²), con rango tangente 14/14: **dominante sobre las ecuaciones genéricas de grado 13**.
  R4 da grado 7 con 3 pliegues. **Inversión no estudiada:** los datos de la cabeza y de AL8 entran de
  forma no lineal. Si se pudiera invertir con construcciones de 1 pliegue (al estilo de
  König–Nedrenco), daría k ≤ 3 para el grado 13 genérico. NUMÉRICO/EXACTO en un punto; no es un
  teorema.
- **Inversión del híbrido de grado 13** (`hybrid13_structure.py`, `hybrid13_slices.py`,
  `hc/hybrid13_fibre.jl`):
  - Con la cabeza normalizada (foco (0, 0), tangente en el vértice y = 1), E = (t² + 1)·g(t) con
    g irreducible de grado 13.
  - E es **lineal en L, lineal en M** (coordenadas homogéneas), afín en los datos de la cola (T, w_D) y
    lineal en la dirección de la directriz; pero tiene **grado 5 en Q y en S** (los datos de AL8). La
    estructura es multilineal, no lineal conjunta, así que no hay inversión racional como en R4.
  - Recuento exacto: 14 datos (el desplazamiento vertical de la cabeza es una simetría) frente a 13
    condiciones proyectivas, así que la fibra sobre un f genérico es una **curva**.
  - **La tangente de la fibra sólo mueve L, M y la recta de la cola** (núcleo exacto en un punto
    racional). Los datos del "núcleo" κ = (O₁, a, Q, S, T) quedan determinados, salvo un número finito
    de opciones, y (L, M, D) recorren una curva.
    - Fijar una coordenada de L, de M o de la recta de la cola conserva la dominancia (rango 14).
    - Fijar cualquier dato del núcleo la pierde (rango 13). En particular, d₁ = constante (dirección de
      la directriz) **no** es un corte transversal: eso explica el fallo de la primera monodromía.
  - Estructura: E = Σ L_i M_j D_k C_ijk(t; κ) es **trilineal** en (L, M, D) (homogéneas). Fijada una
    coordenada de L, D se elimina linealmente, y queda f ∈ span{g_1, g_2, g_3}(κ, L, M): 11 condiciones
    para 11 incógnitas (8 del núcleo, 1 de L y 2 de M), con grado 5 en Q y S.
  - Cortes especiales: Q = foco de la cabeza hace colapsar g a grado 5; S = foco pierde la dominancia
    (rango 12/14).
  - Grado de la fibra en el corte l₁ = constante: **no obtenido**
    (`data/hybrid13_fibre_l1slice.txt`).
    - El jacobiano numérico de HC en el punto de partida tiene dos valores singulares de 10⁻⁹ y 10⁻¹³
      (frente a ~50), aunque el rango exacto en Python (`hybrid_chain.py`, mismo modelo y mismo corte)
      es completo. HC no acepta el punto de partida y la monodromía no arranca.
    - Discrepancia sin resolver: mal condicionamiento extremo, o una diferencia sutil entre el modelo
      de Julia y el de Python. Hay que cotejarlos evaluando ambos en el mismo punto racional antes de
      volver a intentarlo.
  - **Cotejo resuelto** (`hybrid13_exact.py`, puerto exacto del `elim` de Julia): con l₁ fijo el
    rango exacto es 14/14 (corte transversal). Con d₁ fijo es 13/14, porque el núcleo de la fibra mueve
    (l₁, l₂, m₁, m₂, w_D) y no d₁. Tras equilibrar, el jacobiano exacto tiene número de condición
    ~10⁶. El fallo de HC venía de la escala y del punto de partida complejo, no del modelo.
  - **Núcleo fijo, exacto:** fijado el núcleo verdadero y l₁, la base de Gröbner en
    (l₂, m₁, m₂, w_D, λ) da λ raíz de (λ − 1)·(cúbica irreducible) y el resto racional en λ. Hay
    **4 soluciones por núcleo, construibles con 1 pliegue** (la cúbica se resuelve con Beloch). E es
    divisible por s para todo (L, M, w_D). Todo depende, pues, del **número N_núcleo de núcleos κ por
    cada f y de su grupo de Galois**: si contiene primos > 3, el híbrido no se puede invertir con 1
    pliegue (por ninguna elección de corte), y si no, sí.
  - **Monodromía equilibrada** (`hybrid13_export_start.py`, `hc/hybrid13_mono.jl`,
    `data/hybrid13_mono_seed1.txt`), partiendo del punto racional exacto, número de condición 3·10⁶:
    - Tras 45 min, **24 439 soluciones distintas** en el corte l₁ = 7/10, todas en una sola órbita de
      monodromía (se parte de una sola solución). **Sin saturar** (seguía creciendo) y con 44 % de
      caminos fallidos. 83 soluciones reales.
    - A 4 soluciones por núcleo, eso supone **N_núcleo ≳ 6 100** núcleos distintos por f. El recuento
      directo con redondeo a 6 cifras da 21 566, inflado por ruido numérico.
    - NUMÉRICO, no certificado; cota inferior.
  - **Consecuencia (no demostrada):** los datos del núcleo son una función algebraica de f de grado
    ≥ ~6 000, transitiva. Para invertir con 1 pliegue, su grupo de Galois tendría que ser un
    {2,3}-grupo. El tamaño no lo excluye (podría ser 2^a·3^b), pero con grupo simétrico, lo esperable
    para una fibra genérica, queda excluido. Ver el grupo con certificados de Dedekind es inviable con
    N ≳ 6 000 por métodos exactos.
  - **Estado: inversión NO conseguida, y muy improbable por esta vía.** El híbrido de 3 pliegues sólo
    demuestra dominancia sobre el grado 13. Lo siguiente es reducir el sistema exactamente (eliminar D
    por linealidad y M por la bilinealidad restante) y calcular el grado de la fibra con resultantes
    módulo p, como en el proyecto hermano, en vez de con monodromía.
- k = 4 (AL8, AL10, AL10): grado genuino 19, rango ≤ 17. No es dominante: tras un paso AL8, cada paso
  AL10 sube el grado en 6 pero sólo aporta 4 parámetros.

**Conclusión.** Con inversión lineal (la que da teoremas para todo f), el ritmo 2 es el máximo de
este marco. Los pasos no lineales aportan grado deprisa, pero sólo unos 4 parámetros por pliegue (2
desplazamientos y 2 direcciones por alineación), así que con estos tipos de paso no se puede superar
un ritmo de 4 ni siquiera en el sentido de la dominancia, y los híbridos sólo ganan una constante.
Para un ritmo asintótico mayor que 2 haría falta (a) una familia con inversión controlada y más de 2
parámetros útiles por pliegue, o (b) salir del modelo "un único k-fold con E = f" (pasos iterados, D2).

## R2'' — Cota inferior: demostración completa del paso de torres y caso elemental (2026-12-24)

- **Exacto (en papel).** Lema de torres: si [K_i : K_{i−1}] ≤ N en una torre K_0 ⊆ … ⊆ K_m, todo factor
  de composición del grupo de Galois de la clausura normal es una sección de S_N (serie normal por
  clausuras normales; cada escalón se mete en un producto de subgrupos de S_N; herencia de factores
  de composición por cocientes, series normales y subgrupos de productos). Escrito en
  `paper/r4_note.tex` (Lemas 14–16) y en la versión 9OSME.
- **Exacto (observación).** Para un único k-pliegue con datos racionales la cota n ≤ 16^k sale sólo de
  la ley de las torres (ejemplo irreducible con n raíces reales: ∏(x − 4i) − 2, Eisenstein en 2). Con
  pasos previos de un pliegue basta lo mismo si n ≥ 5 es primo. Los grupos hacen falta para n
  compuesto o para torres de pasos multipliegue. Observación 17 de la nota.
