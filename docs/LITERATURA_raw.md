# Literature survey (raw): Hull's Open Problem 4.2, "is k_n < n − 2?"

Compiled 2026-11-29 from web/arXiv searches. Status markers:
- **[V]** means I fetched the abstract page or full text and checked it.
- **[V-sec]** means confirmed only through secondary citations, not the primary page.
- **[U]** means unverified.

---

## 0. Bottom line

1. **No paper attacks OP 4.2 directly or improves the n − 2 bound for general n.** I found no work that states a general bound k_n ≤ f(n) with f(n) < n − 2 for all large n. I also found no non-trivial lower bound on k_n.
2. **The bound is beaten for specific degrees, for "generic" polynomials:**
   - n = 5: one 2-fold axiom (AL4a6ab) solves every quintic. The (n−2) bound needs 3. Sources: Nishimura 2015, then Lucero 2018.
   - n = 7: a *generic* septic is solvable by 2-fold origami (axiom AL6ab8), where the (n−2) bound needs 5. Every solvable {2,3,5,7}-extension of Q is also 2-fold constructible (König–Nedrenco 2015/16).
   - So the Alperin–Lang conjecture is false at n = 5 (and generically at n = 7). They had conjectured that n − 2 is the minimum for a general degree-n polynomial. As a result, k_5 = 2 < 3, which already answers the literal question "is k_n < n−2?" for n = 5. Hull's book (2020) still lists the general question as open.
   - **Caveat on "generic".** König–Nedrenco prove the septic result for a Zariski-generic septic. Lucero (2019) restates it as "arbitrary septic equations", which overstates what was proved. Check the paper (local copy SepticsOrigami.pdf, Thm 4 and §5) before relying on "every septic".
3. **No paper links origami to resolvent degree or Tschirnhaus transformations.** Both König–Nedrenco and Nishimura do normalize the polynomial first (remove the next-to-top term, i.e. a depressed form) before matching it to the axiom's parametrized family.

---

## 1. Alperin & Lang 2009 (Theorem 4.6 in Hull)

**[V]** R. C. Alperin, R. J. Lang, "One-, Two-, and Multi-Fold Origami Axioms", in *Origami^4: Proc. 4th Int. Meeting of Origami Science, Mathematics, and Education* (R. J. Lang, ed.), A K Peters, 2009, pp. 371–393. DOI 10.1201/b10653-37 (page range and DOI confirmed only through secondary listings).
- Preprint PDF: https://langorigami.com/wp-content/uploads/2015/09/o4_multifold_axioms.pdf
- Mirrors: Leiden (websites.math.leidenuniv.nl/edixhoven/...), GaTech (antonleykin.math.gatech.edu/...).
- Older citations give "2006", the preprint/talk date. **The langorigami PDF is a draft.** It still contains an internal note from Lang to Alperin questioning the AL6ab9 quartic example. The published version may differ.

### Content (from the text extracted from the langorigami PDF)
- **One-fold.** Alignments are point–point, line–line and point–line incidence (Defs 5–7). There are 5 one-fold alignments, A1–A5. A1 and A2 give 2 equations each; A3–A5 give 1 each. Enumerating pairs proves that the 7 Huzita–Justin axioms are complete.
- **Two-fold.** There are **10 distinct non-separable two-fold alignments, AL1–AL10** (Fig. 4). Notation: F_{L}(X) is the reflection of X across fold line L; Fa and Fb are the two fold lines; "≅" means aligned.
  - AL1: F_{Fa}(L_{Fb}) ≅ L_{Fb}. Fb is mapped to itself by Fa, so the folds are perpendicular.
  - AL2: F_{Fa}(L) ≅ L. Fa is perpendicular to a given line L.
  - AL3: L_{Fa} ≅ P. Fa passes through a given point P.
  - AL4: F_{Fa}(L) ≅ L_{Fb}. Fa reflects a given line onto Fb.
  - AL5: F_{Fa}(P) ≅ L_{Fb}. Fa reflects a given point onto Fb.
  - AL6: F_{Fa}(P) ≅ L. Fa reflects a point onto a given line (the Beloch/parabola-tangent condition).
  - AL7: F_{Fa}(P) ≅ F_{Fb}(L). The image of P under Fa lies on the image of L under Fb.
  - AL8: F_{Fa}(P1) ≅ F_{Fb}(P2). The images of two points coincide.
  - AL9: F_{Fa}(L1) ≅ F_{Fb}(L2). The images of two lines coincide.
  - AL10: F_{Fb}(P_{Fa,L1}) ≅ L2, where P_{Fa,L1} = Fa ∩ L1 is a "virtual point". If L1 = L2, this forces the intersection point of the two fold lines to lie on L1.
  - AL1, AL8 and AL9 are symmetric in (Fa, Fb). AL2–AL7 and AL10 come in a and b versions. That gives **17 alignment types** (10 + 7).
  - **Discrepancy:** the introduction says "a unique set of 15 alignments" and "over 200" axioms. The body says 17 types, counted as 17·17·18·18 = 93,636 raw combinations.
  - Enumeration result: **489 distinct non-separable two-fold axioms with AL10, 203 without it.** Hull's and Lucero's "209 or more" presumably counts these differently.
  - Naming convention: e.g. AL6ab8 = AL6a + AL6b + AL8.
  - Degrees ("complexity") of the 2-fold axioms: at most 18 in their table. The AL6ab family is the highest.
- **Quartic.** Solved by a 2-fold, but note the RJL draft note that the claimed AL6ab9 is really AL1/AL6ab/AL10.
- **Quintic by a 3-fold (§8).** Lill path OA, AB, BC, CD, DE, ET.
  - Fa: fold O onto L1 (AL6a). L1 is parallel to AB through the reflection of O in AB.
  - Fb: fold T onto L2 (AL6b), constructed the same way at the DE end.
  - Fc: perpendicular to Fa (AL1) with Fa∩Fc on CD (AL10), and perpendicular to Fb (AL1) with Fb∩Fc on BC (AL10).
  - Lines OX and WT plus segments of the three folds form the Lill path. In the draft, the lines named for the two AL10 conditions look swapped relative to geometric order. Check this against the published text.
- **Definition 13 (N-fold axiom).** A minimal set of alignments between points, lines and their folded images that defines a finite number of sets of N fold lines on a finite region of the plane.
- **Theorem 1 (= Hull Thm 4.6), verbatim in substance:** "Every polynomial equation of degree n with real solutions can be solved by n − 2 simultaneous folds."
  - Argument: the Lill solution path has n segments and n − 1 turns. Use **AL6** for the first and last segments. Use n − 2 folds for the intermediate segments, with **AL1** (right-angle turn between consecutive folds) and **AL10** (the turn lies on the prescribed side line of the Lill diagram) at each of the n − 3 intermediate turns.
  - Equation count: 2·(n−3) + 2 = 2(n−2), matching the 2(n−2) degrees of freedom of n − 2 lines.
- **Conjecture (explicit in the text):** "this upper bound on the required number of simultaneous folds is the minimum number required for a general polynomial of degree n." The quintic and septic results above refute it.

---

## 2. Work after 2009 that bears on OP 4.2

### 2.1 Nishimura 2015: quintic by one 2-fold axiom [V-sec]
Y. Nishimura, "Solving quintic equations by two-fold origami", *Forum Mathematicum* 27 (2015), no. 3, 1379–1387. Cited this way by Lucero (arXiv:1801.07460) and as "ahead of print" by König–Nedrenco. **I did not fetch the De Gruyter page; DOI (10.1515/forum-2012-0123?) is [U].**
- Shows that every quintic can be solved by a single 2-fold axiom, **AL4a6ab** in Alperin–Lang notation.
- Geometry of the axiom: Fa and Fb are folds of points onto lines (tangents to parabolas), and Fa maps a given line onto Fb.
- Works with the depressed quintic.
- So k_5 ≤ 2 < 3 = n − 2.
- Related: Nishimura, "A geometric construction of the quintic root of two by two-fold origami", *Science of Origami* (Japanese, 2014) [V-sec, details U].

### 2.2 König & Nedrenco 2015/16: generic septic by 2-fold [V]
J. König, D. Nedrenco, "Septic equations are solvable by 2-fold origami", arXiv:1504.07090 [math.AG], 27 Apr 2015. arXiv lists no journal reference. Later papers cite it as "2016". **The venue (often said to be Forum Geometricorum 16 (2016)) is [U]**: I could not confirm it.
- Filters the Alperin–Lang list for axioms whose fold-line slope satisfies an irreducible degree-7 polynomial: AL3a5b6b7a, AL3a5b6b7b, AL3a5b7ab, AL6ab8. They choose **AL6ab8**: fold P onto m and R onto n so that the images of Q under Fa and of S under Fb coincide.
- The image of Q under tangents to a parabola traces a circular nodal "origami cubic".
- **Thm 4:** a generic equation of degree 7 can be solved by 2-fold origami. They normalize the coefficient of W^1 to 0 by substitution and an affine change, then match the 6 remaining coefficients.
- Also shows **every solvable {2,3,5,7}-extension of Q is 2-fold constructible**, including septisection and seventh roots.
- Gives explicit crease patterns for Galois groups A7 and PSL3(F2).
- Open questions they raise: which subgroups of S7 are realizable by 2-fold axioms, and is every septic 2-fold solvable?
- Implication: generically k_7 ≤ 2, versus 5 from Theorem 4.6.
- Related: Nedrenco's Würzburg dissertation (2016, URN urn:nbn:de:bvb:20-opus-133647) [U for title/content]. Also Nedrenco, BzMU 2017 (didactics) [U].

### 2.3 J. C. Lucero
- **[V]** "Geometric solution of a quintic equation by two-fold origami", arXiv:1801.07460, *International Journal of Geometry* 7 (2018) 61–68.
  - Gives a complete explicit two-fold construction (AL4a6ab-type) for an arbitrary quintic.
  - Removes Nishimura's restrictions: no initial reduction to depressed form, and no requirement that line n avoid the origin.
  - Gives full formulas for the points and lines from the coefficients.
- **[V]** "Construction of a regular hendecagon by two-fold origami", arXiv:1807.09557, *Crux Mathematicorum* 44 (2018) 207–213. The 11-gon is the smallest polygon that single folds cannot construct; one 2-fold operation suffices.
- **[V]** "Division of an angle into equal parts and construction of regular polygons by multi-fold origami", arXiv:1902.01649, *Forum Geometricorum* 19 (2019) 45–52.
  - **Theorem 1** (his version of Alperin–Lang): real roots of a degree-m polynomial with n-fold-constructible coefficients are n-fold constructible if m ≤ n + 2.
  - Theorem 3: an angle can be m-sected by n-fold origami if the largest prime factor of m is ≤ n + 2.
  - Regular m-gon: constructible if the largest prime factor of φ(m) is ≤ n + 2.
  - Lemma 5: tower with steps of degree in {2,…,n+2} gives n-fold constructibility.
  - **He explicitly remarks** that Theorem 1 is only a sufficient condition, because degrees 5 and 7 are 2-fold solvable (Nishimura; König–Nedrenco). He says "arbitrary septic", which overstates "generic".
  - Defines n-fold origami as all k-fold operations with k ≤ n.
  - Notes the number of 2-fold elementary operations is "209 or more (exact number not determined)".
  - Proves no lower bounds.
- **[V]** "On the elementary single-fold operations of origami: reflections and incidence constraints on the plane", arXiv:1610.09923. It is the source of his list of 8 single-fold operations (journal ref Forum Geom. 17 (2017) is [U]).

### 2.4 Chow & Fan 2008 [V, full text read]
T. Y. Chow, C. K. Fan, "The power of multifolds: Folding the algebraic closure of the rational numbers", arXiv:0808.1517 (11 Aug 2008), 9 pp.
- Presented at 4OSME (2006).
- Published in *Origami^4* (A K Peters 2009) [V-sec, page numbers U].
- Defines an **n-parameter multifold**: a sequence of folds depending continuously on n real parameters, "rolled" until an alignment condition is met.
- **Theorem:** the real and imaginary parts of every algebraic number can be constructed with **one-parameter multifolds**.
- Construction: a Horner-scheme apparatus (d ↦ xd + a) whose output strips are separated by p(x). The alignment is p(x) = 0.
- No Lill's method. The number of simultaneous creases grows with deg p (the construction is described as impossible for a human to fold).
- **Relevance to OP 4.2:** "parameters" here are degrees of freedom, not crease count. It shows that one *degree of freedom* is enough in principle if arbitrarily many dependent creases are allowed. That is a different complexity measure from Alperin–Lang's simultaneous-fold count.

### 2.5 Other items found (minor or no bearing on the bound)
- **[V]** C. Lee, S.-Y. Kang, "Geometric constructions via origami: from classical methods to multiple fold techniques", *Communications of KRIMS* 1(2) (2025) 119–134, DOI 10.23390/ckrims.2025.1.2.119.
  - Survey. Restates that (n−2)-fold origami gives real roots of degree n via Lill.
  - Claims a "LMCR" two-fold method for quadratic equations with complex coefficients. That claim is as summarized by the fetch tool; the content is [U].
  - No improvement of n−2.
- **[V]** T. C. Hull, "Solving cubics with creases: the work of Beloch and Lill", *Amer. Math. Monthly* 118(4) (2011) 307–315. Beloch's fold plus Lill's method for cubics.
- **[V]** T. C. Hull, *Origametry: Mathematical Methods in Paper Folding*, Cambridge Univ. Press, 2020. Ch. 4 covers multifolds and states OP 4.2. I could not access the text online; the user has it locally.
- **[V]** R. C. Alperin, "A mathematical theory of origami constructions and numbers", *New York J. Math.* 6 (2000) 119–133 (arXiv:math/9912039). Hierarchy of fields; single-fold origami numbers = the smallest subfield of C closed under √, ∛ and conjugation, i.e. {2,3}-towers.
- [V-sec] R. C. Alperin, "Trisections and totally real origami", *Amer. Math. Monthly* 112(3) (2005) 200–211.
- [V-sec] R. J. Lang, "Angle Quintisection" (web, 2004, langorigami.com/?p=394). This is the original 2-fold quintisection.
- [V-sec] R. J. Lang, "Origami and Geometric Constructions" (web notes, 1996–2003/2010).
- **[V]** F. Ghourabi, A. Kasem, C. Kaliszyk, "Algebraic analysis of Huzita's origami operations and their extensions", ADG 2012 (LNCS 7993, 2013). Single-fold operations and extensions; nothing on multifold bounds.
- Ghourabi–Takahashi (AISC 2018) and Ida et al. (Eos system) treat only single folds. Ghourabi–Takahashi count 0–3 fold lines for O6 configurations.
- **[V]** M. Niijima, "On Beloch's curve that appears when solving real cubic with origami", arXiv:2312.10780 (2023). Single-fold only.
- **[V]** Boulay, Chai, Chang, Moulin, "A Lean Paper About Paper: A Formal Framework for Origami", arXiv:2609.14912 (Sep 2026). Lean 4/Mathlib formalization of Huzita operations, trisection and Cardano. The abstract mentions no multifold or Lill. Possibly relevant to the user's Lean work.
- W. Lang, arXiv:1409.4799 (2014). Single-fold notes only.
- Bertschinger–Slote–Spencer–Vinitsky, "The Mathematics of Origami" (undergraduate survey, n.d.). Repeats n folds ⇒ degree n+2.
- Two 2026 arXiv preprints with "origami vs S20 / Origametry and heptagon graphs" in the title (2607.19995, 2608.13592) concern unit-distance graph coordinate fields. They are not about multifold bounds and I did not vet them.

---

## 3. Resolvent degree and Tschirnhaus (algebraic side)

None of these mention origami. I found no paper linking the two.
- **[V]** J. Wolfson, "Tschirnhaus transformations after Hilbert", arXiv:2001.06515 (2020, rev. 2021).
  - Turns Hilbert's degree-9 sketch (27 lines on a cubic surface; RD(9) ≤ 4) into a general method.
  - Gives best-to-date upper bounds on RD(n) for all n, improving Hamilton, Sylvester, Segre and Brauer.
  - Published in *L'Enseignement Math.* 66 (2020) [U].
- **[V]** B. Farb, J. Wolfson, "Resolvent degree, Hilbert's 13th Problem and geometry", arXiv:1803.04063 (2018, rev. 2020). Develops RD as an invariant of finite groups and of enumerative problems (*Enseign. Math.* 65 (2019) [U]).
- **[V]** A. J. Sutherland, "Upper bounds on resolvent degree and its growth rate", arXiv:2107.08139 (2021). Improved thresholds for RD(n) upper bounds; fixes gaps in Wiman (1927) and Chebotarev (1954). Journal [U].
- **[V]** C. Heberle, A. J. Sutherland, "Upper bounds on resolvent degree via Sylvester's obliteration algorithm", arXiv:2110.08670; *New York J. Math.* 29 (2023) 107–146. Algebro-geometric version of Sylvester's algorithm; improved RD(n) bounds.
- Also: Heberle, "Removal of 5 terms from a degree 21 polynomial", arXiv:2112.08586 (RD(21) ≤ 15) [V-sec].
- Classical background: Bring (1786) and Jerrard reduce x^5+px+q via Tschirnhaus with quadratic and cubic auxiliary equations. Hamilton and Sylvester give the "obliteration" bounds on how many terms can be removed.

---

## 4. My own remarks for the project (not from the literature; to be checked)

1. **Tschirnhaus reduction as a "free" pre-processing step.** Single-fold origami realizes all {2,3}-towers in C (Alperin 2000). So any Tschirnhaus transformation whose auxiliary equations have degree ≤ 4 is available at no multifold cost. This is how Nishimura and König–Nedrenco normalize their polynomials. Two obstructions:
   - **Lill's method needs real coefficients.** Bring–Jerrard-type reductions can force complex auxiliary roots, which give complex coefficients.
   - **The Lill fold count depends on the number of path segments (= degree), not on the number of free parameters.** Removing coefficients only creates zero-length segments, i.e. collinear turns. Using this to save folds would need a new fold scheme. This also explains why the quintic and septic improvements come from special 2-fold axioms (high-degree algebraic curves: origami cubics, AL6ab families of degree up to 18), not from Lill paths.
2. **Lower bound (sketch, unverified in print).**
   - A single k-fold axiom produces fold-line coordinates that are roots of a system of 2k polynomial equations of bounded degree. By Bézout, each step is a field extension of degree ≤ D(k), with D(k) ≤ C^k for some constant C.
   - A root of a generic degree-n polynomial (Galois group S_n) built through a tower of such steps needs A_n to occur as a composition factor of a section of some S_{d}, d ≤ D(k). That forces D(k) ≥ n, using the standard fact that a permutation group of degree < n has no A_n section for n ≥ 5. Please check this fact.
   - Result: k_n ≥ log_C(n)/const. So k_n → ∞, but the bound is only logarithmic.
   - Upper side: 2-fold axioms reach degree 7 generically, and AL6ab-type systems reach degree up to 18 by Alperin–Lang's complexity table. The true growth of k_n could therefore be far below n − 2. This is consistent with the n = 5 and n = 7 data.
3. **Open sub-questions surfaced by the literature:**
   - Is every sextic, octic, … up to degree 18 solvable by 2-fold origami?
   - Which subgroups of S7 are 2-fold realizable (König–Nedrenco)?
   - What is the exact number of 2-fold axioms (Lucero: "209 or more"; Alperin–Lang: 203 or 489)?
