# Sharp uniform eighth-power coordinate bound through ten million

For each $a\in\{1,2,5\}$ and each $0\le n\le 10{,}000{,}000$, Lean proves
$$60n=60(ax^8+y^2)+11z^4+w^2$$
with nonnegative integer coordinates and $x\le2$.

The certificate checks the candidate quotient pairs in small blocks. Each checked bit has an integral quotient of the required form. The verifier shifts the combined bitset by squares and by the three allowed eighth-power terms. The kernel checks that the resulting bitset covers the requested interval, and the soundness theorem supplies the witnesses.

The bound is sharp for each coefficient. The proofs in the sibling directory verify that $x\le1$ is impossible at $(a,n)=(1,716),(2,926),(5,1722)$ and give witnesses with $x=2$. The unrestricted coverage and the bounded-coordinate claim beyond this interval remain open.

With the admitted Lean 4.35.0 and Mathlib revision on `LEAN_PATH`, compile `SixtyFiniteVerifier.lean`, the three numbered files, and `SixtyFiniteCoverage.lean` with `lean -t 0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. Replay with `leanchecker SixtyFiniteCoverage`. The number of quotient pairs makes sequential compilation preferable.

Run `python3 generate.py 10000000 output` to reproduce the numbered files.
