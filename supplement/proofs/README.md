# Proofs for the listings R1 and R2

This directory sits in the supplement root, next to `machines/`, `v7/` and `results/`. It proves the implementation lemmas (I1)–(I5) of Section 6.7 of [N] for the two machines that the ring construction of the storage paper [S] and the line-computation paper [L] use in place of the completion listed in [N]:

* **R1**, the low-bit structural evaluator of 44,253 rows with the hardwired literal \(U(1)\): (I1)–(I3) and the native part of (I5), at every passing compiler width \(w\ge10^{10}\) with base word width \(\ell_0\ge\max(8192,2w+8)\). [S] uses it at its structural width \(w_q\) (Theorem D and Corollary 1.1); [L] uses it at the width selected by its own compiler (Theorems A–D and the fixed-channel corollary).
* **R2**, the 44,390-row evaluator of [N] with the 1,618-state table \(V\), \(w_c=10^{10}\), \(n_{\rm bin}=10^6\), the degree-5 helper tuple and the 573-state receiver: (I1)–(I5). Only [S] uses it, for the rate selection of Theorem D.

[N] is Douglas and Mghirbi, *Undecidability of symmetry breaking at low positive temperatures in one classical finite-range lattice model: temperature is the only input*, version 7.0.0, doi:10.5281/zenodo.24775399; these files cite it in the numbering of that version. [S] is *Undecidable quantum storage: no algorithm can tell from the noise rate whether a fixed circuit remembers*, version 3.2.0, and [L] is *Fault-tolerant quantum computation on a line from one fixed translation-invariant rule*, version 1.2.0, both by the same authors.

| File | Content |
|---|---|
| [R1-LOW-BIT.md](R1-LOW-BIT.md) | (I1)–(I3) and native (I5) for R1: binding to the bytes, identification with the v7 evaluator outside five local constructs, the low-bit packet grammar, promotion and the nonhalting literal \(U(1)\), rank lift |
| [SELECTOR.md](SELECTOR.md) | (I1)–(I5) for R2: identity of its bytes with v7's, the table \(V\) and the valuation program, lock and least halt, the receiver with \(n_{\rm bin}=10^6\), the physical product and stride, late bins |
| [DEADLINE-AND-ALPHABET.md](DEADLINE-AND-ALPHABET.md) | the deadline of (I1) at the storage and line geometries; the native data alphabet |
| [TESTING.md](TESTING.md) | what each program computes, the scope of the executable tests, scenario and mutation results, the host packet readers |
| [LOW-BIT-GENERATOR.diff](LOW-BIT-GENERATOR.diff), [SELECTOR-GENERATOR.diff](SELECTOR-GENERATOR.diff) | the complete differences between the v7 generator and reader and those of R1 and R2 |
| [rom-alignment.py](rom-alignment.py) | the alignment of the R1 listing with the v7 listing (Python 3, standard library) |

PCs are head codes, starting at 2.

## What is proved by written argument

The universal statements, for every legal input and every admissible width and rank, rest on the written arguments in this directory and on the written proofs of the version 7.0.0 supplement in `../v7/proofs/`, which are copied byte for byte. The reduction to the v7 proofs is by identification: the R2 bytes are the v7 bytes, and the R1 bytes differ from them only in five local constructs (scalar-bit read, live-discriminant test, scalar-bit write, serializer start, represented validation of scalar and pad letters), which are proved here. The identification itself is computed (`../instances.mjs`, `../audit.mjs`, `rom-alignment.py`).

* (I1): [R1-LOW-BIT.md](R1-LOW-BIT.md) Section 1 and [SELECTOR.md](SELECTOR.md) Section 1, with [EVALUATOR-PROOF.md](../v7/proofs/EVALUATOR-PROOF.md), [LOOP-BOUNDS.md](../v7/proofs/LOOP-BOUNDS.md) and [GEOMETRY-LITERALS.md](../v7/proofs/GEOMETRY-LITERALS.md); the deadline in [DEADLINE-AND-ALPHABET.md](DEADLINE-AND-ALPHABET.md).
* (I2): [R1-LOW-BIT.md](R1-LOW-BIT.md) Section 2 for the low-bit layout; for R2 the v7 proof.
* (I3): [R1-LOW-BIT.md](R1-LOW-BIT.md) Section 3 (with the register invariant of [U.md](../v7/LISTINGS/U.md)) and [SELECTOR.md](SELECTOR.md) Section 2.
* (I4): [SELECTOR.md](SELECTOR.md) Section 3, with [RECEIVER-AND-LAYOUT.md](../v7/proofs/RECEIVER-AND-LAYOUT.md).
* (I5): [DEADLINE-AND-ALPHABET.md](DEADLINE-AND-ALPHABET.md) Section 3 and [SELECTOR.md](SELECTOR.md) Section 4.

What the programs compute, and the limits of the executable tests, are in [TESTING.md](TESTING.md). In short: outside the structural kernel the tests bind rows to their meaning syntactically, by comparison with a second description, and test meaning on 101 scenarios that execute 24,520 of the 44,253 R1 rows; the universal claims rest on the written proofs.

## How the papers use these lemmas

* **[S], R1.** Copy complete letters at the prescribed homologous offsets. The scalar low bit and the low bit of a retained word seen by the private compiler are the physical low bits of [R1-LOW-BIT.md](R1-LOW-BIT.md) Section 2. Use [N] Lemma 6.1 on fully occupied aligned rows with ordinary unhalted child rules and true operands. [N] Definitions 9.2–9.3, Proposition 9.4 and Lemmas 9.19 and 9.25 give protected service and the two-period comparison on its full buffered domain, with six served positive inputs of one tribe and two prescribed positive central successors; the interval ends before \(2T\). Endpoint padding gives the terminating boundary recursion, including floor division at negative coordinates. Corollary 1.1 of [S] disables the selector and the terminal conditional erase on the same timetable; its proof needs no cap, helper marginal or receiver.
* **[S], R2.** The uniform lock gives the true comparison on protected SEARCH corridors; the initialized negative-time proof uses the stationary helper. Keep the complete centred tests at every queried grid, site, residue and read lane. With the all-start cut at \(K_{\rm halt}\) ([SELECTOR.md](SELECTOR.md) Section 2), these are the interfaces of the ring proof in its storage and forgetting branches. Theorem D uses only sufficiently late bins of the fixed tuple ([SELECTOR.md](SELECTOR.md) Section 5).
* **[L], R1.** The same low-bit rule with \(U(1)\) is used throughout. Theorem A needs its initialized basis-product preparation and classical readout; Theorem B adds noiseless quantum endpoints and an arbitrary reference; Theorem C changes the elementary keys to whole-site replacements, paying the site and layer stencil overlap; Theorem D uses the same deterministic dependency support with that paper's fault-path and dense-witness estimates; the fixed-channel corollary uses the periodic circuit with its extra banks and ideal shift under its stated assumptions. None of these changes the stored structural program or needs a selector. The classical inputs are [N] Sections 6.1–6.5, 8.1, 9 and 10.4 with the hypotheses above.
