# The deadline of (I1) at the storage and line geometries, and the native alphabet of (I5)

[N] is version 7.0.0 of the noise-diagram preprint (doi:10.5281/zenodo.24775399). [S] is the storage paper (version 3.2.0) and [L] the line-computation paper (version 1.2.0). R1 is used by both; R2 only by [S], at \(w_c=10^{10}\).

## 1. The clock at a passing width

Take
\[
q=w^2,\ A=w^3,\ B=128q,\ v=w^4,\ d_g=4w+8,\ M=128d_g,\ P_0=2^w,\ P=5P_0,\ H_0=2q+2,\ d_0=(2A+4)H_0 ,
\]
\(G=\lfloor7P/(5v)\rfloor\), \(J_0=\lfloor3^w/q\rfloor\) and \(C=64P_0+w^{64}\). The period is
\[
 T=d_0\,(3vG+qJ_0+4Pq+3C+2P+8w^6+10).
\]
For \(w\ge10^{10}\) one has \(3^w\le T\) and \(T+2<2^{2w}\). Indeed the Main count outside stage zero is at most \(22qP_0\), \(3^w-q<qJ_0\le3^w\), \((3/2)^w>125q\) and \((4/3)^w>4d_0\). These comparisons and \(3w^{64}+8w^6+10<P_0\) hold at \(w=10^{10}\) and persist to every larger \(w\) by consecutive ratios, because the polynomial factors have degree at most 64 and \((1+1/w)^{64}<4/3\). The protected-test, seed, guard, transport and count inequalities of [N] Appendix A.1 are evaluated by `../machines/check-geometry.mjs` (`../results/geometry-r1.log`, `geometry-r2.log`) and are imposed at each compiler's passing width. The low-bit change of R1 changes neither the reservation nor the structural clock ([../v7/COSTS.md](../v7/COSTS.md)).

**Storage, R1.** Choose \(w_q\ge10^{10}\) passing the indexed generator, tape, slot, port, serialization and timetable inequalities of [S] Sections 13 and 15, and \(\ell_{R,0}=\max(8192,2w_q+8)\).

**Line computation, R1.** Use the compiler enumeration of [L] and its larger catalogue (Sections 5–7 there), with \(w\ge10^{10}\) imposed in the search and \(\ell_0\ge\max(8192,2w+8)\). Concretely the search includes \(2C_{v,c}(1+w)^{32}+2a_{\rm in}(1+w)+4\le w^{35}\), space at most \(P\), and full quantum time at most \(\lfloor3^w/w^2\rfloor\le T\). The catalogue, tile and literal constants are fixed before the search. The main time terms are fixed multiples of \((1+w)(P+1)\) and \(w^{35}\), eventually below the available exponential time, so the search terminates. The private quantum timetable runs alongside the native one.

In both papers the base width \(\ell_0\ge\max(8192,2w+8)\) accommodates the literal \(U(1)\). At any passing width \(P<T\) and \(4T<P^2\), so the least \(d\ge4\) with \(4PT\le P^{d-2}\) is 5; for the selector the least exponent \(R\) with \(P^R\ge T\) is 2 (`../results/selector.log`). These are proofs at the selected geometries, valid even though the complete physical circuit has more gates than can be enumerated.

## 2. The deadline

Write \(R\) for the number of rows and \(B_q=\lceil R/64\rceil\): \(R=44{,}253\) and \(B_q=692\) for R1, \(R=44{,}390\) and \(B_q=694\) for R2. There are 645 registers. Each quoted block has 64 rows of 128 bits and fits at \(h\ge8192\). The executing head stays in a compact interval whose diameter plus one is at most \(J+645+B_q+3\), including its last quotation move. The condensation of the non-travel control graph is acyclic, and each of its 260 cyclic components has exactly one back edge (`../results/geometry-r1.log`, opening line): 78 scalar-read loops, 152 division loops, 26 scalar-write loops, three quote-row shifts and one quote copy. The two division loops of each instance traverse at most the clock bit length plus a final test; the bit loops consume their declared field lengths; a row shift takes at most \(128\cdot63=8064\) shifts; the quote copy traverses \(B_q\) blocks ([../v7/proofs/LOOP-BOUNDS.md](../v7/proofs/LOOP-BOUNDS.md)). Removing each component's back edge leaves forward progress, so no row is charged more often than the largest visit bound, and
\[
 E_{\rm active}\le R\,\max(2w+9,\ 8065,\ B_q+1)\,(J+645+B_q+3).
\]
The physical seek cost includes its final arrival. Since \(t\le2w\), \(a\le w\) and \(J\le5w+143\), the last factor is at most \(6w\) and the maximum at most \(3w\) at these widths, so
\[
 E_{\rm active}\le18Rw^2<w^3<2^w .
\]
Twice the compact extent fits inside \(P_0\). At \(w=10^{10}\) the two bounds are
\[
 E_{\rm active}(\mathrm{R1})\le26{,}551{,}801{,}400{,}607{,}450{,}624{,}896{,}613,\qquad
 E_{\rm active}(\mathrm{R2})\le26{,}634{,}001{,}406{,}719{,}100{,}627{,}630{,}210
\]
(`../results/geometry-r1.log` and `geometry-r2.log`, last line). The clean work and its movement do not depend on the growing represented word width. The outer schedule uses \(36P_0+37\) Main cycles outside EVAL and reserves \(w^{64}\) for EVAL, within \(C=64P_0+w^{64}\); after the head stops it idles through the rest of the EVAL reservation. For R1 at a passing \(w_q\) this is the statement used in [S] Section 13: the initialized evaluator stops within \(18(44253)w_q^2\) Main cycles, and one scheduled repetition occupies \(37+36P_{0,q}+w_q^{64}\) Main cycles, within \(64P_{0,q}+w_q^{64}\).

The bound concerns one initialized executing head. The arbitrary heads quantified in (I1) are represented data.

## 3. The native data alphabet (I5)

For \(W=2^{\ell_0}\) the physical native data alphabet, including Dead, has
\[
 N_d=1+T\,(16P_0)\,(5W)\,(1+5W)^{11}\,2^8\,Q\,F\,(M+1)^2\,W^{20}
\]
symbols, with \(F=10368\). The factors are: clock and address; one required letter; eleven optional letters; eight independent Boolean scalars; head and flags; two bounded counters; and twenty arbitrary words, namely eight tape words, three external latches and nine parameter latches. Read-only truth belongs to the addressed rule, and every mutable latch value remains legal data. R1 has \(Q=44{,}255\); R2 has \(Q=44{,}392\). Effective integer tuples give mixed-radix encoders and their inverses. In particular \(N_d\ge T+1\) and \(N_d\ge2^{w+4}\). A native R1 update reads only a radius-one triple. The physical alphabet of R2, with its receiver and replicas, is in [SELECTOR.md](SELECTOR.md), Section 4.
