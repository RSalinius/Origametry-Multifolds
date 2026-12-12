# Informe bibliográfico — OP 4.2 (multipliegue)

Búsqueda en arXiv y web, 2026-11-29 (subagente; anexo completo con marcas de verificación en
`LITERATURA_raw.md`). **[V]** = página o texto comprobado; **[V-sec]** = sólo por citas; **[U]** = sin verificar.

## Conclusión

1. **Nadie ha mejorado n − 2 para n general ni publicado una cota inferior para k_n.** No se encontró
   ningún trabajo que ataque el OP 4.2 directamente.
2. La pregunta literal "¿k_n < n − 2?" ya tiene respuesta afirmativa para **n = 5** (k_5 = 2) y, para
   polinomios **genéricos**, para **n = 7** (2 pliegues en vez de 5); de ahí también n = 6
   (multiplicar por un factor lineal racional), con la misma salvedad de genericidad. Alperin–Lang
   conjeturaron que n − 2 era óptimo, pero sólo en un preprint antiguo (langorigami.com,
   o4_multifold_axioms.pdf, p. 22). La versión publicada (*Origami⁴*, p. 391) sustituye esa frase por
   "it would be interesting to know if equations of degree n that can be solved by radicals can be
   solved in general using less than n − 2 folds… true for n = 4 and unknown for n = 5". La conjetura
   del preprint es falsa para n = 5.
3. Ningún trabajo relaciona el origami con el grado resolvente o con transformaciones de Tschirnhaus;
   Nishimura y König–Nedrenco sólo normalizan el polinomio (traslación, escala) antes de ajustarlo.

## Fuentes principales

- **Alperin & Lang**, "One-, Two-, and Multi-Fold Origami Axioms", *Origami⁴*, A K Peters 2009,
  pp. 371–393 [V; copia local `Lean Origami/docs/A-LangMultiFolds.pdf`, que es un borrador con
  notas internas]. AL1–AL10, 489 axiomas de 2 pliegues (203 sin AL10). §8.1: quíntica con 3 pliegues;
  §8.2 Def. 13 (N-fold axiom) y Teorema 1 (= Hull Thm 4.6). Al final: "would be interesting to know if
  equations of degree n that can be solved by radicals can be solved in general using less than n − 2
  folds". **Errata del borrador** (comprobada con nuestra reconstrucción): en §8.1 las dos condiciones
  AL10 están intercambiadas; debe ser F_a ∩ F_c ∈ BC y F_b ∩ F_c ∈ CD.
- **Hull**, *Origametry*, CUP 2020, §4.4 (Thm 4.6, demostración vía camino-bala) y §4.6 (OP 4.1, 4.2)
  [V, copia local].
- **Nishimura**, "Solving quintic equations by two-fold origami", *Forum Math.* 27 (2015) 1379–1387
  [V-sec; DOI U]. Toda quíntica con un axioma AL4a6ab.
- **Lucero**, arXiv:1801.07460, *Int. J. Geom.* 7 (2018) [V]: quíntica general por 2 pliegues con
  fórmulas explícitas.
- **König & Nedrenco**, "Septic equations are solvable by 2-fold origami", arXiv:1504.07090 [V; revista
  2016 U; copia local `SepticsOrigami.pdf`]. AL6ab8; Thm 4: séptica **genérica**; toda extensión
  resoluble de tipo {2,3,5,7} sobre ℚ es 2-fold construible. (El proyecto hermano reprodujo la
  construcción: coeficientes afines en los parámetros, ecuación auxiliar de grado 8 par.)
- **Lucero**, "Division of an angle into equal parts and construction of regular polygons by multi-fold
  origami", arXiv:1902.01649, *Forum Geom.* 19 (2019) 45–52 [V]. Define "n-fold origami" como las
  operaciones de k ≤ n pliegues **iteradas** (torres). Thm 1: grado m ≤ n + 2 con n pliegues
  (= Alperin–Lang). Consecuencias: m-sección de ángulos si el mayor primo de m es ≤ n + 2; m-gono si el
  mayor primo de φ(m) es ≤ n + 2. Observa que la condición es sólo suficiente. Sin cotas inferiores.
- **Chow & Fan**, "The power of multifolds: Folding the algebraic closure of the rational numbers",
  arXiv:0808.1517 [V]. Multipliegues de **1 parámetro** (grados de libertad, no número de pliegues)
  construyen todo número algebraico, con un aparato tipo Horner; el número de pliegues crece con el
  grado. Otra medida de complejidad: no afecta a k_n.
- Menores: Lee–Kang 2025 (survey), Hull 2011 (Beloch–Lill), Alperin 2000 (jerarquía de cuerpos),
  Ghourabi–Kasem–Kaliszyk 2013, Niijima 2023, Boulay et al. arXiv:2609.14912 (Lean, 1 pliegue).

## Prioridad de R4 (k_n ≤ ⌊n/2⌋) — búsqueda dirigida, 2026-11-29

Detalle en `PRIORIDAD_raw.md`.
- **Fuentes revisadas:** Alperin–Lang; König–Nedrenco (Forum Geom. 16 (2016) 193–205, venue ya
  verificado); Lucero 2018 y 2019; Chow–Fan; Lee–Kang 2025 (sólo el resumen); la tesis de Nedrenco
  (Würzburg 2022, sólo 1 pliegue); citas de König–Nedrenco (Lucero 2019, Nedrenco 2018, Friedman
  2018); y arXiv 2020–2026 (multifold / two-fold / Lill).
- **Resultado:** nadie usa AL10 con dos rectas distintas ni da una construcción en la que un pliegue
  absorba dos giros de Lill. **R4 parece nuevo para k general.**
- No es nuevo para k = 2 (Nishimura) ni es la mejor cota para n = 6 y 7 (König–Nedrenco, genérico).
- Sin verificar: los "cited by" de Alperin–Lang y un PDF japonés de RIMS.

## Versión publicada de Alperin–Lang (revisada 2026-12-12)

*Origami⁴* (R. J. Lang, ed., A K Peters 2009), capítulo en pp. 371–393. Hay copia local en
`docs/Lang R.J.-Origami 4.pdf`, excluida de git por ser una obra con copyright.
- **Lista de los 489 axiomas** (pp. 382–383): sólo nombres, sin grados.
- **Complejidades** (pp. 385–386): sólo para AL3ab*, AL3a6b* y AL6ab*.
- **AL16ab10a** aparece sólo en p. 387, para la cuártica (L₁ = L₂ = BC), sin grado.
- **Errata de §8.1** (p. 390): las dos condiciones AL10 siguen intercambiadas, igual que en el
  borrador.
- **Sin conjetura de optimalidad:** ver el punto 2 de la conclusión.

## Revisada sin utilidad directa

- **O'Rourke**, *The Mathematics of Origami*, Cambridge University Press 2026, DOI
  10.1017/9781009687362 (copia local `Lean Origami/docs/The Mathematics of Origami.pdf`, revisada el
  2026-12-08).
  - Trata plegado de sellos y mapas, vértices planos (Maekawa, Kawasaki), NP-dureza y
    Turing-completitud del plegado plano, origami rígido, diseño (círculos y ríos), Fold & 1-Cut,
    pliegues curvos, autoplegado y ORIGAMIZER.
  - **No trata construcciones geométricas**: no aparecen los axiomas de Huzita, Beloch, Lill,
    multipliegues ni ecuaciones.
  - Sus problemas abiertos (2.1, 2.2, 4.1, 7.1, 8.1) son de plegado plano o curvo. No aporta nada al
    OP 4.2.

## Grado resolvente (lado algebraico, sin origami)

Wolfson, arXiv:2001.06515; Farb–Wolfson, arXiv:1803.04063; Sutherland, arXiv:2107.08139;
Heberle–Sutherland, arXiv:2110.08670 (*NYJM* 29, 2023); Heberle, arXiv:2112.08586 (RD(21) ≤ 15). Todos [V]
salvo revistas. Relevancia: Tschirnhaus reduce **parámetros**, no el **grado**; para origami importa el
grado de los pasos (ver cota inferior en `RESULTADOS.md`), así que el grado resolvente sólo ayudará si
un k-fold resuelve familias de grado n con pocos parámetros.

## Preguntas abiertas señaladas en la literatura

¿Toda séptica (no sólo la genérica) es 2-fold resoluble? ¿Qué subgrupos de S₇ se realizan
(König–Nedrenco)? ¿Número exacto de axiomas de 2 pliegues (203 / 489 / "209 o más")? ¿Hasta qué grado
llega el 2-fold? (= OP 4.1, proyecto hermano).
