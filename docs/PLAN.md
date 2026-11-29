# Plan de trabajo — OP 4.2

Estado al 2026-11-29: hecho (a) (R1), la cota inferior en papel (R2), el lema de la espiral (R3) y
**R4: k_n ≤ ⌊n/2⌋** (AL1 + AL10 con L_1 ≠ L_2). La escala de k_n queda entre log₁₆ n y n/2.

## Siguiente (tras R4)

1. **Redactar R4** como nota o artículo (LaTeX) y hacer una búsqueda bibliográfica dirigida para
   confirmar que es nuevo.
2. **[Hecho en parte, R5]** En el marco lineal el ritmo 2 es óptimo. Lo que queda abierto: **invertir el
   híbrido de 3 pliegues que es dominante sobre el grado 13** (AL6, AL8, AL1 + AL10, AL6), buscando
   estructura triangular y una ecuación auxiliar de grado bajo, al estilo de König–Nedrenco.
   **¿Ritmo mayor que 2 por pliegue?** (texto original) En el marco lineal (direcciones fijadas por x, condiciones
   lineales en los desplazamientos), el ritmo es min(grado que sube por pliegue, parámetros por
   pliegue). Hay que buscar condiciones con 3 parámetros y grado 3. Candidatos:
   - alineaciones entre pliegues no consecutivos (F_j y F_{j+2} son paralelos);
   - AL9, que rota la dirección un ángulo fijo y aporta 2 desplazamientos en una sola ecuación;
   - pliegues de dirección fija (AL2).

   Método: barrido sistemático con `al10_chain.py` generalizado.
3. **Híbridos no lineales:** cabezas o colas de tipo König–Nedrenco (AL6ab8, grado 7 con 2 pliegues)
   unidas a la cadena lineal. Si una cola de 2 pliegues aportara 6 grados, se ganaría una constante
   sobre ⌊n/2⌋.
4. **Cota inferior:** ¿hay un argumento de recuento de parámetros para un único k-fold (D1) que dé una
   cota lineal en n? La dimensión esencial ed_p no se aplica directamente, porque el paso de k
   pliegues tiene grado divisible por p.

Las líneas A y B de abajo son el plan original (anterior a R4).

## Cómo leer el problema

- La pregunta literal (∃ n: k_n < n − 2) ya está resuelta: n = 5 (Nishimura) y la séptica genérica
  (König–Nedrenco). Objetivo real: **una cota para todo n**, k_n ≤ n − 2 − c(n) con c(n) → ∞, y fijar la
  **escala** de k_n entre log₁₆ n (R2) y n − 2.
- Hay que fijar la definición: (D1) un único k-fold axiom; (D2) pasos iterados de ≤ k pliegues (Lucero).
  R2 vale para ambas. Para cotas superiores, D2 es más natural y permite irracionalidades auxiliares.

## Línea A — cota superior

**A1. Mejora "barata" para todo n por empalme (prioridad alta).** En la cadena de Alperin–Lang, cada
extremo cuesta 1 pliegue con AL6 y resuelve 1 giro "gratis" (tangencia a la parábola). La séptica de
König–Nedrenco resuelve 6 giros con 2 pliegues. Pregunta concreta: ¿se puede sustituir un extremo de
la cadena de Lill por un bloque de 2 pliegues de tipo AL6ab8 (u otro 2FA de grado alto), conectado al
resto por AL1 + AL10? Si un bloque de 2 pliegues "absorbe" s giros con s > 2, entonces
k_n ≤ n − 2 − (s − 2) por extremo. Para estudiarlo:
  1. Formular algebraicamente "la cola de grado m": un pliegue F que entra en la cadena determina por
     Horner una ecuación de grado m en el parámetro de F; ¿qué 2FA producen, como condición sobre una
     recta móvil, una ecuación de grado ≥ 5 dominante en sus coeficientes?
  2. Contar parámetros: con la cadena, cada pliegue intermedio aporta exactamente un coeficiente nuevo
     (paso de Horner). Un bloque de 2 pliegues con datos libres aporta como mucho tantos parámetros
     como datos libres tenga su configuración. Hay que hacer el recuento de dominancia (rango del
     jacobiano, como en el proyecto hermano).
  3. Experimento: en n = 6, 7, 8, buscar sistemas mixtos "2FA + cadena" con menos de n − 2 pliegues y
     comprobar la dominancia del mapa pliegues → coeficientes (rango exacto) y el grado de la fibra.

**A2. Alineaciones que saltan giros (R3).** En un tramo de ceros la bala es una espiral de razón x. Si
se encuentra una alineación de 1 o 2 pliegues que imponga F_{j+2} = h_{A,−x²}(F_j) sin construir F_{j+1}
(por ejemplo, con reflexiones compuestas o con el cuadrado de una razón ya presente), un polinomio de
la forma xⁿ + (pocos términos) se resolvería con menos pliegues. Combinado con Tschirnhaus (A3), esto
daría c(n) ≈ número de coeficientes anulables.
  - Cálculo: para xⁿ + a x + b (tortuga 1, 0, …, 0, a, b), escribir el sistema con pliegues sólo en los
    extremos del tramo y buscar en el catálogo AL1–AL10 (incluidas composiciones) relaciones que fuercen
    la razón correcta.

**A3. Tschirnhaus + irracionalidades auxiliares.** Con 1 pliegue se tienen √ y ∛ (Alperin 2000), y por
tanto Bring–Jerrard anula c_1, c_2, c_3 (tras la traslación). Recursivamente, con pasos de 2 pliegues
(quínticas y sépticas) como irracionalidades auxiliares se anulan más términos (Hamilton–Sylvester;
Heberle–Sutherland: obliteración). Esto sólo ahorra pliegues si A1 o A2 convierten "pocos coeficientes"
en "pocos pliegues": el esquema de Lill cuenta segmentos, no parámetros. Precaución: las
transformaciones pueden exigir raíces complejas, y Lill necesita coeficientes reales. Habrá que buscar
transformaciones reales o un Lill complejo.
  - Cálculo: tabla, para n ≤ 30, del número de términos anulables con auxiliares de grado ≤ 4 (1 pliegue)
    y de grado ≤ 7 (2 pliegues, D2), siguiendo el algoritmo de obliteración.

**A4. Escala heurística.** Un k-fold de pliegues encadenados con alineaciones no lineales podría hacer
crecer el grado de forma multiplicativa (cerca de la cota log n), pero el recuento de parámetros
(n coeficientes frente a ~2k grados de libertad más los datos) puede obligar a k lineal en n con
datos fijos. Hay que precisar qué parámetros cuentan: los datos son libres y se construyen a partir de
los coeficientes con 1 pliegue. Pregunta clave: ¿existe una familia de N-fold axioms con N_k ≥ n y
dominante sobre los polinomios de grado n con k = o(n)?

## Línea B — cota inferior

**B1.** Calcular δ (grado máximo de las ecuaciones de AL1–AL10 en coordenadas de recta), o mejor una
cota multihomogénea, para afinar k_n ≥ log n / (2 log δ). Comprobar contra los grados de AL
(≤ 15 para AL6ab*, cota computacional 21).

**B2.** Cita precisa de la existencia de polinomios totalmente reales sobre ℚ con grupo Sₙ.

**B3.** Formalizar R2 en Lean (variante de `prime_le_of_inTower` con factores de composición) —
**proponerlo antes**: requiere crear un proyecto Mathlib (descarga de varios GB) o reutilizar el del
proyecto hermano con permiso.

## Próximos cálculos (en orden)

1. A1.3 para n = 6: sistemas "AL6ab8 + 1 pliegue de cadena" frente a 4 pliegues de AL; rango y grado de
   la fibra (Python exacto, HC para recuentos).
2. B1: δ de AL1–AL10 (SymPy, rápido).
3. A2 con xⁿ + a x + b para n = 5, 6.
4. A3: tabla de obliteración real.
