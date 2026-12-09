# Citas verificadas para la cota inferior (R2)

Fecha: 2026-12-09. Marcadores: **[V]** verificado en la fuente; **[V-sec]** verificado en fuente
secundaria que lo cita; **[U]** no verificado. Los enunciados se dan en paráfrasis fiel (fórmulas
exactas), no como cita literal extensa.

## 1. Bézout refinado (número de puntos aislados ≤ ∏ d_i)

### 1a. Fulton, *Intersection Theory*, 2.ª ed., Springer (Ergebnisse 3. Folge, Bd. 2), 1998 — [V]

Verificado en el PDF de la 2.ª ed. (copia en samy-mkhinini.github.io/files/Intersection theory, Fulton.pdf,
texto extraído con pdftotext).

- **Example 8.4.6** (p. 148). Sean V_1, …, V_r subvariedades de P^n y Z_1, …, Z_t las componentes
  irreducibles de V_1 ∩ … ∩ V_r. Entonces
  Σ_{i=1}^t deg(Z_i) ≤ Π_{j=1}^r deg(V_j).
  En particular, el número de componentes irreducibles de la intersección es a lo sumo el producto de
  los grados. (Las notas del cap. 8 atribuyen el resultado a Fulton–MacPherson–Lazarsfeld, respondiendo
  a Kleiman, y dicen que los métodos de Vogel también lo dan.) Aquí "subvariedad" = subesquema
  cerrado íntegro (irreducible y reducido).
- **Example 8.4.7** (p. 148). X proyectivo, V_1..V_r subvariedades de grados d_i: si V_1 ∩ … ∩ V_r es
  finito, card(V_1 ∩ … ∩ V_r) ≤ d_1 ⋯ d_r.
- **Theorem 12.3 / Example 12.3.1** (§12.3 "Refined Bezout Theorem", pp. 223–224). Para
  V_1..V_r **subesquemas de dimensión pura** de P^n y W_1..W_s las componentes irreducibles de
  ∩V_j: Π deg(V_j) ≥ Σ m_i deg(W_i) ≥ Σ deg(W_i) (con m_i ≥ 1 multiplicidades); el caso de
  dimensión esperada negativa se reduce embebiendo en un P^N mayor y tomando conos.

**Forma proyectiva.** Ambos enunciados son en P^n. Para hipersuperficies H_i = V(f_i^h) (subesquemas de
dimensión pura n − 1, grado d_i) el Example 12.3.1 se aplica directamente; con el Example 8.4.6 basta
descomponer cada H_i en componentes reducidas W_{i,k} con Σ_k deg W_{i,k} ≤ d_i: toda componente de
∩H_i es componente de alguna ∩_i W_{i,k_i}, y sumando sobre las elecciones se obtiene ≤ Π d_i.

**Paso afín (argumento estándar, no está escrito así en Fulton).** Sea f_i ∈ K[x_1..x_N] de grado d_i
y f_i^h su homogeneización (mismo grado d_i). Entonces V(f_1^h, …, f_m^h) ∩ A^N = V(f_1, …, f_m).
Las componentes irreducibles de un abierto U de un espacio noetheriano son exactamente las
intersecciones no vacías Z ∩ U de las componentes Z que cortan U. Un punto aislado p de V_aff es una
componente de dimensión 0 de V_aff, luego {p} es una componente de V_proj. Por tanto
#{puntos aislados de V(f_1..f_m) ⊂ C^N} ≤ Σ deg(componentes de V_proj) ≤ Π d_i,
válido aunque V tenga componentes de dimensión positiva (incluidas las del infinito). Para K un cuerpo
de números se trabaja con las f_i vistas en C[x].

### 1b. Heintz 1983 — [V-sec] (número de teorema [U])

J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
Theoret. Comput. Sci. 24 (1983), 239–277; Corrigendum, TCS 39 (1985), 343.
Desigualdad de Bézout **afín**: con deg V := suma de los grados de las componentes (equidimensionales,
o equivalentemente irreducibles) de V ⊂ A^n, se tiene deg(V ∩ W) ≤ deg V · deg W **sin ninguna
hipótesis sobre el tipo de intersección**; el grado de una hipersuperficie es el grado de su
generador. Iterando: Σ_{Z comp. de V(f_1..f_m)} deg Z ≤ Π d_i, y en particular #puntos aislados ≤ Π d_i.
Fuentes secundarias consultadas: Krick–Pardo–Sombra, *Sharp estimates for the arithmetic
Nullstellensatz*, Duke Math. J. 109 (2001), arXiv math/9911094, §1.2.1 (enunciado y cita [20] = Heintz);
Pardo–Sebastián, arXiv 2012.15296, §2 (Heintz, Fulton y Vogel lo obtuvieron independientemente; el
corrigendum 1985 restringe a localmente cerrados, lo cual no afecta a cerrados de Zariski).
Recuerdo (no verificado) que en Heintz es "Theorem 1" (Bézout inequality) — **[U]**.

### 1c. Vogel — [U]
W. Vogel, *Results on Bézout's Theorem*, Tata Inst. Lectures on Math. 74, Springer, 1984. Citado por
Fulton (notas al cap. 8) como fuente alternativa del Example 8.4.6; no comprobado el número exacto.

**Cita recomendada:** Fulton, Example 8.4.6 (o 12.3.1) + el paso afín de arriba; o Heintz 1983
(desigualdad afín directa), citando KPS 2001 §1.2.1 como formulación moderna.

## 2. Polinomio mónico de grado n en Q[x], n raíces reales distintas, Gal = S_n

No se encontró en Serre un enunciado literal "totalmente real con grupo S_n"; se deduce en pocas líneas
de resultados explícitos de J.-P. Serre, *Topics in Galois Theory*, 2.ª ed., Research Notes in Math. 1,
A K Peters, 2008 — **[V]** (PDF en indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf):

- **Theorem 4.4.1 (Hilbert)** (§4.4): si f ∈ Q[X] mónico de grado n es una función de Morse (ceros de
  f′ simples y valores críticos distintos dos a dos), el cuerpo de descomposición de f(X) − T sobre Q(T)
  es regular con grupo S_n.
- **Proposition 3.3.5** (§3.3): para f ∈ K(V)[X] irreducible con grupo G existe un conjunto delgado
  A ⊂ V(K) tal que para t ∉ A la especialización f_t es irreducible con grupo G.
- **Proposition 3.4.3** (§3.4): si A ⊂ P^1(Q) es delgado y E_S = {±p_1^{m_1}⋯p_k^{m_k}}, entonces
  A ∩ (α + E_S) es finito salvo para un número finito de α.
- (También útiles: Theorem 3.4.1, Hilbert: A^n, P^n tienen la propiedad de Hilbert sobre cuerpos de
  números; Theorem 3.5.3 y Cor. 3.5.4: un conjunto delgado no es denso en Π_{v∈S} V(K_v) para cierto S
  finito **disjunto de un S_0 dado** — ojo: no da directamente densidad en la topología real.)

**Deducción.** Tomar f ∈ Q[X] mónico de Morse con n − 1 puntos críticos reales cuyos valores alternan
y tal que f − t tiene n raíces reales simples para t en un intervalo abierto I (p. ej. f = T_n + εX,
T_n Chebyshev mónico normalizado, ε ∈ Q pequeño genérico; t ∈ I ⊂ (−c, c)). Por 4.4.1 y 3.3.5 (V = A^1,
G = S_n) existe A ⊂ Q delgado tal que f − t tiene grupo S_n para t ∈ Q \ A. Por 3.4.3 con S = {2}, para
casi todo α ∈ I ∩ Q sólo finitos α + 2^{−m} están en A; para m grande α + 2^{−m} ∈ I \ A. Así
f(X) − t es mónico en Q[X], con n raíces reales distintas y grupo S_n. (Estado: argumento propio a partir
de enunciados [V]; la elección concreta de f es estándar pero no está tomada de la fuente.)

**Fuente que lo hace explícitamente — [V-sec]:** E. Hallouin, E. Riboulet-Deyris, *Computation of some
moduli spaces of covers and explicit S_n and A_n regular Q(T)-extensions with totally real fibers*,
arXiv math/0202125 (2002) (resumen verificado; usan exactamente "un intervalo no es delgado"; la
referencia de revista —creo Pacific J. Math. 211 (2003)— y el número de proposición quedan **[U]**).
(El truco clásico "primo p con exactamente dos raíces no reales" no sirve aquí: queremos todas reales.)
