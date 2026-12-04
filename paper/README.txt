Archive, Lean sources and finite-machine supplement:
https://doi.org/10.5281/zenodo.24254845

To produce main.pdf, run pdflatex main.tex three times from the arXiv
source root containing main.tex, references.tex, sections/ and figures/.
Appendix H gives the entry points for
reconstructing the circuits, rate windows, encoders, decoders and exact
fidelity queries. The tested engine was MiKTeX-pdfTeX 4.23 (MiKTeX 25.12).

The construction algorithms are finite prescriptions in the paper.
Besides the two Lean developments, which check the results listed in
Appendix J, the archive contains the finite-machine supplement of the
ring construction in supplement/: the listings of the two classical
lanes on rings, the written proofs of their implementation lemmas and
Node.js programs. supplement/README.txt says how to run them.
