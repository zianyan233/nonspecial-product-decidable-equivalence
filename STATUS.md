STATUS: SOLVED

**Selected question:** Lorenzo Clemente, *Commutative Algebras of Series*,
LICS 2026, §6, p. 29:20, first non-special-product challenge.
[Published source](https://doi.org/10.4230/LIPIcs.LICS.2026.29) ·
[Exact target and open-status audit](TARGET.md).

**Answer:** Use the legal rule $P=\dot x\star\dot x$.
The product uses ordinary multiplication at the empty word and squares
the left coefficient at every nonempty word. It fails commutativity.
The resulting finite-series class strictly contains the rational series on
every nonempty finite alphabet, witnessed by $2^{2^{|w|}}$. Equivalence of
finite-variable automata is decidable by a terminating polynomial-ideal
algorithm over the rationals. The adjacent undecidability challenge is not
part of this result.

**Completed gates (2026-12-15 UTC):**
- No prior answer or collision found in the checked public sources, supplied
  122-entry inventory, or visible sprint targets. This cannot certify
  unindexed work or dates after the audit.
- Complete [proof](paper/main.pdf) and [source](paper/main.tex); all three
  PDF pages rendered and inspected.
- Independent [referee audit](REVIEW.md): pass, no unresolved proof gap.
- [Exact Python replay](verification/verify.log): passed, including a
  coefficient-by-coefficient comparison on 127 binary words, singleton
  seed boundary tests, and a pair first distinguished at length nine.
- [Locked Lean build and axiom audit](lean/build.log): exit 0; 0 errors,
  0 sorry; all 12 audited theorems depend only on propext, Classical.choice,
  and Quot.sound. The log retains nonfatal import-style warnings.
  Lean verifies the mathematical certificate criterion, not SymPy's
  Gröbner implementation.

Package remains local. No push, remote repository creation, or email.
