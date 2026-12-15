# Reproduction and scope

The [preprint](paper/main.pdf) proves strict containment of rational series and decidable equivalence in the non-special rule. Lean checks the product semantics, certificate equivalence and strict containment in twelve declarations; its [axiom audit](lean/axioms.log) is included. The terminating Gröbner-basis procedure itself is proved in the paper and independently replayed in Python, not extracted from Lean.

From the repository root:

`python3 -m pip install -r verification/requirements.txt` (use a virtual environment)

`python3 -I -B verification/verify.py`

`(cd lean && lake exe cache get)`

`bash lean/verify.sh`

`(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)`

The manuscript is not externally peer reviewed.
