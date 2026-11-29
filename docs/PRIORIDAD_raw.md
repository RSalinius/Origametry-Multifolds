# Priority search for R4 (k folds solve degree <= 2k+1), raw report

Date: 2026-11-29. Each item below was checked by fetching its arXiv, publisher or API page. Where the PDF text was extracted with pdftotext, this is stated.

## Items

1. **Alperin, R. C. and Lang, R. J.**, "One-, two-, and multi-fold origami axioms", in *Origami 4* (A K Peters, 2009; the 4OSME meeting was in 2006), pp. 371-393. Preprint: https://langorigami.com/wp-content/uploads/2015/09/o4_multifold_axioms.pdf (text extracted).
   - AL10 is defined with general lines L1 and L2. The paper says that L1 = L2 "forces the intersection of the two fold lines ... to lie on the given line".
   - AL16ab10a appears in their list of 489 two-fold axioms. They mention it once, for the quartic construction, as equivalent to the construction they give. In that use L1 = L2 = BC. They give no degree for AL16ab10a.
   - Their Theorem 1 (n-2 folds) uses AL1 and AL10 only to put the Lill turns on given lines. They conjecture that n-2 is minimal.
   - **Anticipates R4: no.** They never use distinct lines, and they never let one fold handle two Lill turns.

2. **Nishimura, Y.**, "Solving quintic equations by two-fold origami", *Forum Math.* 27 (2015) 1379-1387. Uses AL4a6ab.
   - Verified only through the citations in items 3 and 5. I did not open the paper itself.
   - **Anticipates R4 for k = 2 (the quintic) only**, by a different axiom. It has nothing for general k.

3. **König, J. and Nedrenco, D.**, "Septic equations are solvable by 2-fold origami", *Forum Geom.* 16 (2016) 193-205. arXiv:1504.07090, https://arxiv.org/abs/1504.07090 (text extracted).
   - Theorem 4: a generic septic can be solved with the single 2-fold axiom AL6ab8.
   - Theorem 6: any angle can be divided into 7 equal parts with 2 folds.
   - It has no statement for general k.
   - **Anticipates R4 for k = 2, and goes further: degree 7 instead of 5.** It also beats R4 at k = 3, where R4 gives degree 7 but König–Nedrenco reach degree 7 with only 2 folds (for generic polynomials). So R4's bound k_n <= floor(n/2) is not the best known for n = 6 or 7.

4. **Lucero, J. C.**, "Geometric solution of a quintic equation by two-fold origami", *Int. J. Geom.* 7 (2018) 61-68. arXiv:1801.07460 (text extracted).
   - Gives an explicit construction with AL4a6ab for k = 2.
   - **Anticipates R4: partially (k = 2 only).**

5. **Lucero, J. C.**, "Division of an angle into equal parts and construction of regular polygons by multi-fold origami", *Forum Geom.* 19 (2019) 45-52. arXiv:1902.01649, https://ar5iv.labs.arxiv.org/html/1902.01649
   - For general n it uses only the bound m <= n+2. It remarks that this bound is merely sufficient.
   - **Anticipates R4: no.** It is the latest general-n statement found, and it is still the Alperin–Lang bound.

6. **Chow, T. Y. and Fan, C. K.**, "The power of multifolds", 4OSME, arXiv:0808.1517.
   - About one-parameter multifolds giving the algebraic closure of Q. It does not relate fold count to degree.
   - **Anticipates R4: no.**

7. **Lee, C. H. and Kang, S.-Y.**, *Communications of KRIMS* 1(2) (2025) 119-134, doi:10.23390/ckrims.2025.1.2.119. Checked from the abstract only.
   - Restates the (n-2)-fold result.
   - **Anticipates R4: no.**

8. **Hull, T. C.**, *Origametry* (Cambridge University Press, 2020), Chapter 4.
   - Only the chapter summary is open access. I could not see the wording of Open Problem 4.2 (unverified).

9. **Other searches with nothing relevant:**
   - Nedrenco's thesis (Würzburg 2022, *Axiomatisieren lernen mit Papierfalten*), which covers 1-fold origami.
   - Lucero's arXiv author page: no origami papers after 2019.
   - Semantic Scholar citations of arXiv:1504.07090: only Lucero 2019, Nedrenco 2018 and Friedman 2018.
   - arXiv API searches for origami with multifold / two-fold / Lill, covering 2020-2026.
   - Japanese sources: a Tsukuba thesis mentions a four-fold quintic by Ghourabi et al. (unverified). I could not read a RIMS Kôkyûroku PDF (Japanese font error).
   - Semantic Scholar "cited by" for Alperin–Lang itself could not be checked (HTTP 429 rate limit).

## Verdict

- **General k:** I found no prior statement of "k folds solve degree 2k+1", no one-fold-per-two-Lill-turns construction, and no use of AL10 with L1 ≠ L2. The general-k result appears new.
- **k = 2 is not new:** quintics were already done by Nishimura 2015 and Lucero 2018, and generic septics by König–Nedrenco 2016.
- **Possible overclaim:** R4 as a bound is weaker than known results for n = 6 and 7. Any claim that floor(n/2) is the best known bound for every n would be wrong. The paper should cite König–Nedrenco and state the bound as "general n, best known for large n" (check whether the K–N approach extends).
