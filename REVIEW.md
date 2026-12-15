# Independent adversarial referee audit

**Verdict: PASS — no unresolved mathematical gap in the selected answer.**
A separate referee, given the proposed construction and citation but not
the main conversation or the package, checked the version of record and
audited the proof. This is an independent AI proof audit, not journal peer
review, author endorsement, or a claim of priority.

| Failure mode tested | Referee finding |
|---|---|
| Is the rule legal if it ignores three arguments? | Yes. §4(A) permits any term over the four formal variables; not all have to occur. |
| Is the rule non-special? | Yes. Definition 17's commutativity equation would identify the distinct squares of the two derivative variables. Inputs 1 and 0 separate them. |
| Does the formula satisfy the exact semantics? | Yes. At the empty word use scalar multiplication. After consuming one letter the rule applies the product to two copies of the same derivative, giving the square by induction. |
| Does the witness separate the classes, not just presentations? | Yes. Linear automata embed. The witness grows doubly exponentially along powers of any letter, contradicting the exponential bound for finite rational matrix representations. |
| Can the empty branch be silently dropped? | No; the proof does not drop it. The referee's trap: a singleton transition u ⋆ v with outputs 2 and 3 has coefficient 6, not 4. Separate singleton seeds and the empty coefficient check are both required. |
| Do substitutions work for noncommuting input letters? | Yes. Start with the rightmost-letter seed and prepend letters. Only polynomial coefficients commute. |
| Does the ideal algorithm terminate and decide all words? | Yes. Pullbacks are ring endomorphisms. All generator images are tested, and the ideal chain stabilizes by Noetherianity. Evaluation of a stabilized basis suffices because evaluation is a ring homomorphism. |
| Is the scope faithful? | Yes. Finite-variable automata over the rationals; strictness on nonempty alphabets, equivalence also on the empty alphabet. The adjacent undecidability question is not claimed. |

## Independent cross-check

Writing ⊙ for the Hadamard product and e for the empty-word indicator,
f ⋆ g = f ⊙ f + f(ε)(g(ε) − f(ε))e. One fresh state for e (output 1,
zero transitions) gives an effective translation to Hadamard automata and
a second proof of decidability. Conversely h ⋆ h = h ⊙ h, and polarization
recovers the Hadamard product. The two finite-series classes coincide; the
target asks for strictness over rational series, not Hadamard-finite series.

## Evidence boundaries

The referee read the [published article](https://doi.org/10.4230/LIPIcs.LICS.2026.29)
and checked its grammar, semantics, specialness criterion, and §6 scope.
Searches found the original challenge and the older [polynomial automata
result](https://doi.org/10.1109/LICS.2017.8005101), not a prior answer to
this exact challenge. That is not a guarantee of novelty. The mathematical
audit is separate from the executable replay and Lean axiom checks.
