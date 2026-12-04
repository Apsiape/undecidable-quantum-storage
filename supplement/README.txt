The finite-machine supplement
to "Undecidable quantum storage: no algorithm can tell from the noise rate whether a fixed
circuit remembers", version 3.2.0
Seth Douglas and Nidhal Mghirbi
Archive (paper, Lean sources and supplement, all versions): https://doi.org/10.5281/zenodo.24254845

The same supplement accompanies "Fault-tolerant quantum computation on a line from one fixed
translation-invariant rule", version 1.2.0 (https://doi.org/10.5281/zenodo.24357734).
This paper uses R1 (Theorem D and Corollary 1.1) and R2 (Theorem D).

WHAT THIS IS

The constructions on rings of the two papers run the one-dimensional construction of
[N] = Douglas and Mghirbi, "Undecidability of symmetry breaking at low positive temperatures
in one classical finite-range lattice model: temperature is the only input", version 7.0.0,
https://doi.org/10.5281/zenodo.24775399, with machines of their own. [N] Section 6.7 states
five implementation lemmas (I1)-(I5) about finite machines specified by description; the
supplement of [N] lists one completion and proves them for it. This supplement lists the two
machines that the papers use and proves the lemmas for them:

  R1  the low-bit structural evaluator, 44,253 rows of 16 octets, with the hardwired literal
      U(1) (the universal machine U of [N] on the unary input 1): (I1)-(I3) and the native
      part of (I5), at every passing compiler width w >= 10^10 with base word width
      l_0 >= max(8192, 2w+8). Its packet layout carries each scalar bit b as the letter
      (2, b), so a LOAD reads the parent bit as the low bit of a word.
  R2  the 44,390-row evaluator of [N], byte for byte, with the 1,618-state table V in place
      of U, clock width w_c = 10^10, bin offset n_bin = 10^6, the degree-5 helper tuple and
      the 573-state receiver: (I1)-(I5). V(0) loops; for m > 0, V(m) computes nu_2(m) and
      then runs U(nu_2(m)).

What is established:

  Listed. Both programs, their quotations, the packet layouts, the tables of U and V and the
  receiver table, in machines/LISTINGS/ and machines/selector/LISTINGS/. The programs in
  machines/ regenerate them byte for byte.

  Proved by written argument. (I1)-(I3) and native (I5) for R1, and (I1)-(I5) for R2, in
  proofs/. The proofs reduce to the written proofs of the version 7.0.0 supplement, copied in
  v7/proofs/, by identification: R2 is the v7 program, and R1 differs from it only in five
  local constructs (the scalar-bit read, the live-discriminant test, the scalar-bit write,
  the serializer start and the represented validation of scalar and pad letters), which are
  proved in proofs/R1-LOW-BIT.md.

  Computed. The identities used by the identification, the decoding of every row, the
  comparison of every row outside the structural kernel with an instruction-level
  description, a semantic comparison of the kernel with the guarded commands of [N] on
  sampled cases, the geometry literals, the control graph and loop structure, the exact
  constants of the selector tuple, executions of U, V and the receiver, whole-evaluator
  scenarios against the direct native rule, and mutation campaigns.

  Scope of the tests. Outside the structural kernel the executable tests bind rows to their
  meaning syntactically, by comparison with a second description, and test meaning on 101
  scenarios that execute 24,520 of the 44,253 R1 rows; the universal claims rest on the
  written proofs (proofs/TESTING.md). The nonhalting of U(1) is proved in writing from the
  register invariant of U; its direct execution in machines/test-u1.mjs is a finite
  corroboration.

  Not covered. The probability and organization estimates of [N], and the quantum, compiler
  and probability arguments of the papers. Theorem D of the storage paper uses only
  sufficiently late selector bins of its fixed tuple; numerical admission of every early bin
  is not claimed.

HOW TO RUN

Node.js 24, no packages. From any directory, one of

  powershell -ExecutionPolicy Bypass -File run-checks.ps1      (Windows PowerShell 5.1 or 7)
  sh run-checks.sh                                             (POSIX shell, sha256sum)

Both regenerate the listings and stop unless every regenerated file is byte-identical to the
shipped one, then run every test, one Node.js process at a time with a 1,536 MiB heap. Each
step writes results/<step>.log; the mutation campaigns also write results/*.tsv. The whole
run takes roughly a quarter of an hour on a desktop computer, most of it in the four mutation
campaigns; -SkipMutations (PowerShell) or --skip-mutations (sh) omits them. The ROM alignment
of proofs/R1-LOW-BIT.md is a separate Python 3 program (standard library only):

  python proofs/rom-alignment.py > results/rom-alignment.log

results/ holds the outputs of a complete run. Any single step can be run alone, for example
"node --max-old-space-size=1536 audit.mjs r1" or "node machines/test-u1.mjs".

FILES

README.txt                    this file
SHA256SUMS                    SHA-256 of every other file of the supplement; verify with
                              "sha256sum -c SHA256SUMS" from this directory
run-checks.ps1, run-checks.sh the runner, in two forms
proofs/                       the written proofs (proofs/README.md says what each proves)
results/                      outputs of a complete run

machines/LISTINGS/            R1: compact-evaluator.json (44,253 rows), compact-quote.hex
                              (708,048 octets, 692 blocks), serializer.json (the low-bit
                              layout); and the tables shared with [N]: U.json, control.json,
                              verifier.json, repetition.json, typed-tape.json, receiver.json
machines/selector/LISTINGS/   R2: compact-evaluator.json (44,390 rows), compact-quote.hex
                              (710,240 octets, 694 blocks), serializer.json, V.json (1,618
                              states), receiver.rows.json (573 rows at w = 10^10, n_bin = 10^6)

machines/compact-evaluator.mjs            generator of R1 and its tape machine
machines/selector/compact-evaluator.mjs   generator of R2
machines/universal-machine.mjs            generator of U.json; bit-plane form of U
machines/selector/v-machine.mjs           generator of V.json
machines/receiver-machine.mjs             compiler of the receiver table
machines/packet-machine.mjs,
machines/selector/packet-machine.mjs      host packet codecs of R1 and R2 (repaired readers,
                                          proofs/TESTING.md)
machines/typed-tape.mjs, represented-tape.mjs, structural-tape.mjs, native-machine.mjs,
repetition-machine.mjs, evaluator-primitives.mjs, physical-rule.mjs, receiver-replicas.mjs,
receiver-step-observed.mjs, structural-instance.mjs, selector/instance.mjs
                              the tape machine, the native rule, the repetition, the
                              promotion primitives, the physical layout and the instances
machines/check-geometry.mjs, check-selector.mjs, test-*.mjs, selector/test-evaluator.mjs
                              tests (proofs/TESTING.md)
instances.mjs, audit.mjs, geometry-local.mjs, kernel-local.mjs, commands.mjs, whole.mjs,
observe.mjs, macro-probe.mjs, mutations.mjs, table-mutations.mjs, receiver-step-spec.mjs,
codec-boundary.mjs            identities, instruction-level descriptions and row comparison,
                              literal formulas, kernel semantics, the guarded rule for the
                              scenarios, the scenario harness, mutation campaigns, host
                              reader test

v7/                           files of the version 7.0.0 supplement of [N], byte for byte:
                              its listings, programs, TUPLE.md, COSTS.md,
                              CONSTANTS-LEDGER.md and the written proofs in v7/proofs/. They
                              are the comparison objects of the identification and the
                              proofs it uses. v7/packet-machine.mjs is the released reader,
                              which has the sparse-array defect of proofs/TESTING.md.

NUMBERING

proofs/ cites [N] in the numbering of version 7.0.0, and the two papers in versions 3.2.0 and
1.2.0. Comments in the programs and the "source" fields of the listings cite [N] in the
earlier numbering that the version 7.0.0 supplement also uses there, which version 7.0.0
changed as follows, the numbering inside each section being unchanged: Section 1 is now
Sections 1, 2 and 4; Section 3 is Section 6 (3.1-3.7 are 6.1-6.7, Lemma 3.1 is Lemma 6.1);
Section 4 is Section 8 (4.1-4.4 are 8.1-8.4); Section 5 is Section 9 (Proposition 5.4 is
Proposition 9.4, Lemma 5.k is Lemma 9.k); Section 6 is Section 10 (Lemmas 6.1-6.6 are
10.1-10.6); Appendices A-C are unchanged. [N] writes the clock period as Gamma; the
programs, listings and logs write it T.

LICENSE

The programs are available under the MIT License or the Apache License 2.0, at your option;
the text of this supplement is licensed under CC BY 4.0.
