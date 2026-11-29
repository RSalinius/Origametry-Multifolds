# Origami multipliegue — Open Problem 4.2 de *Origametry*

Investigación sobre la pregunta de T. Hull (*Origametry*, §4.6, OP 4.2): ¿se resuelve toda ecuación
de grado n con raíces reales con k_n < n − 2 pliegues simultáneos? La cota n − 2 es de
Alperin–Lang (2009), vía el método de Lill.

- `AGENTS.md` — el problema, notación AL1–AL10, estado del arte y reglas de trabajo.
- `docs/LITERATURA.md` — informe bibliográfico (anexo sin depurar: `docs/LITERATURA_raw.md`).
- `docs/RESULTADOS.md` — registro de resultados (exacto / numérico / conjetura).
- `docs/PLAN.md` — líneas de ataque y próximos cálculos.
- `scripts/` — Python (SymPy) y Julia (HomotopyContinuation.jl).

Reproducir la verificación de la construcción de Alperin–Lang:

```powershell
cd scripts; python lill.py; python al_multifold.py
```
