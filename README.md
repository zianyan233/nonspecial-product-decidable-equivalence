# A non-special product rule with decidable equivalence

**Answer to the first non-special-product question in Clemente, LICS 2026,
§6:** take the term $P(x,\dot x,y,\dot y)=\dot x\star\dot x$.
The resulting product multiplies at the empty word and squares its left
coefficient at all other words.

* **Non-special:** the rule fails the commutativity identity.
* **Strict expressiveness:** all rational series are included. One variable
  with output 2 and transition $x\star x$ for every letter recognises
  $w\mapsto 2^{2^{|w|}}$, which is not rational.
* **Decidability:** check the empty coefficient; compile the nonempty
  coefficients to polynomial dynamics from singleton-letter seeds. Exact
  Gröbner-basis closure decides the remaining equalities. An independent
  proof also reduces to Hadamard automata.

See the exact source in [TARGET.md](TARGET.md), the [proof PDF](paper/main.pdf),
[LaTeX source](paper/main.tex), and [independent audit](REVIEW.md). This is a
local research result, not peer review, author confirmation, or a priority
claim. It does not address the adjacent undecidability question.

## Reproduce

**Python** (from the root, using a virtual environment as appropriate):

    python3 -m pip install -r verification/requirements.txt
    python3 verification/verify.py

The script contains the exact equivalence algorithm and tests it against
a separate literal derivative interpreter. See [verify.log](verification/verify.log).

**Lean 4.36.0 + pinned Mathlib** (from the root):

    ./lean/build.sh

The wrapper takes the required shared build lock and logs the build and
axiom audit to [build.log](lean/build.log). [Lane19.lean](lean/Lane19.lean)
proves the coefficient semantics, noncommutativity, the two-pass
evaluation bridge, the equivalence certificate criterion, and proper
containment of rational series. Lean proves the finite ideal certificate
criterion; Python implements effective search. The disjoint union of two
input machines and the bridge to the source's P-finiteness definition
are explained in the proof.

**Paper:** Run Tectonic on paper/main.tex, or run pdflatex twice in paper/.
