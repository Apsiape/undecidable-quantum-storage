# Proofs for the v7 finite machines

Place this directory immediately under the archived supplement, alongside `LISTINGS/`. It proves the five implementation statements (I1)–(I5) of Section 6.7 of the paper for the listed completion.

Scope. The written arguments prove a deterministic refinement: on initialized runs the listed machines implement their descriptions, for every legal input. The programs here compute finite facts about the listings that the arguments use: the correspondence of the listed bytes with the instruction-level descriptions, the kernel operations and their definite assignment, the division pairs, the geometry literals and their binding, the literal values at the tuple, and the lowering counts of the receiver. The numerical admission of the tuple rests on the explicit prefactors of CONSTANTS-LEDGER.md and on the completeness of the stencil inventory of Appendix B of the paper. The probability estimates of Sections 8–10 and 12 of the paper are hypotheses of their own, proved there and not here.

The private program of the stored-sign rule and the three private claims (I6)–(I8) are documented separately in [README-PRIVATE.md](README-PRIVATE.md): [PRIVATE-PROGRAM.md](PRIVATE-PROGRAM.md), [HALTING.md](HALTING.md) and the directory `private-program/`.

| File | Content |
|---|---|
| [EVALUATOR-PROOF.md](EVALUATOR-PROOF.md) | (I1)–(I3): the binding of the proof to the bytes, the promotion and packet grammar, the structural kernel region by region, the regions outside the kernel with a per-operation table of the transaction region, the represented opcodes, the rank lift, the deadline |
| [GEOMETRY-LITERALS.md](GEOMETRY-LITERALS.md) | the 42 geometry literals: value at the tuple, formula, place in the paper, rows that read it, and the sentence of the proof that needs it |
| [LOOP-BOUNDS.md](LOOP-BOUNDS.md) | the 23 dividend/divisor pairs of the 76 divisions with the guard that bounds each, and the other loops |
| [RECEIVER-AND-LAYOUT.md](RECEIVER-AND-LAYOUT.md) | (I4) and (I5) |
| [native-rule.mjs](native-rule.mjs) | the rule as numbered guarded commands: G1–G12 (structural kernel), G13–G17 (composition), S1–S7 (packet grammar), Q1–Q3 (promotion), R0–R16 and E1–E4 (elementary repetition steps and the EVAL step) |
| [audit.mjs](audit.mjs) | computes the facts listed below; it uses [kernel-check.mjs](kernel-check.mjs), [geometry-literals.mjs](geometry-literals.mjs), [bundle.mjs](bundle.mjs) and the two reference sources under [reference/](reference/) |
| [kernel-listing.mjs](kernel-listing.mjs) | extracts the 475 PC-labelled kernel operations from the output of `audit.mjs --core` into `results/kernel-listing.txt` |
| [tuple-literals.mjs](tuple-literals.mjs) | the exact values of the literals at \(w=10^{10}\) (`results/tuple-literals.txt`) |
| [receiver-check.mjs](receiver-check.mjs) | with [receiver-lowering.mjs](receiver-lowering.mjs): the lowering of the receiver source into its 573-state table and the expanded-site count of every source line, compared with the count table of RECEIVER-AND-LAYOUT.md |
| [tee.mjs](tee.mjs), [run-proofs.ps1](run-proofs.ps1) | run the programs and keep their outputs under `results/` |

PCs are head codes, starting at 2. Receiver source line numbers count instruction arrays, starting at 1.

## What is proved by written argument

The universal statements, for every legal input and every admissible width and rank, rest on these written arguments, to the standard of the rest of the paper.

* **(I1)** EVALUATOR-PROOF.md. The structural kernel (rows 3–3330) by a case proof along every path of its 475 operations against G1–G12. The regions outside the kernel against S, Q, R: preamble and promotion (Q1–Q3), parsers (S3), result selection (G15, G16), the transaction region case by case (R0–R16: a per-operation table and the 53 cases with their rows), the EVAL step (E1–E4 and the opcode table), births and ballots (G16 with S4, S6), serializer and dead stop (S2, S7). The geometry literals by GEOMETRY-LITERALS.md: each value is a formula of the paper, and item 3 there proves that every read returns it (the path analysis of audit.mjs plus the loop invariant of the quote copy). The rank lift by induction on elementary steps and on rank with \(h\mapsto2h\). The deadline from LOOP-BOUNDS.md and the clock estimate.
* **(I2)** EVALUATOR-PROOF.md, "Promotion and packet grammar", with S1–S7.
* **(I3)** EVALUATOR-PROOF.md, the promotion block 3503–3819, with Q1–Q3.
* **(I4)** RECEIVER-AND-LAYOUT.md: the invariants of the 110-line source, the per-loop count and the publication deadline. The stripe output is segment-local. At \(x\) use the last endpoint at or to the left of \(x\), at distance at most \(R_n\), whose complete pattern lies in the open segment. Write zero if none exists. Otherwise write the parity of the integer part of \((x-o)/P^n\), \(o\) that endpoint. This equals the full-row answer when \([x-R_n-k_n,x]\) lies in the open segment.
* **(I5)** RECEIVER-AND-LAYOUT.md: finite products, the role layout and \(r_0=2D_{\rm lane}-1\).

## What audit.mjs computes

`audit.mjs` computes, by complete enumeration or static analysis:

* the bytes: all 44,390 rows decoded and equal to the JSON listing; all 44,390 fetch coordinates and field masks; equality with the generator's output and the two SHA-256 values of the listing (`--unpinned` omits these last);
* the descriptions: every row outside 3–3330 is the macro expansion of the instruction-level description in `audit.mjs`, including operands, both continuations and no outside entry into a block; the three 4,897-row intent regions are equal under renaming; the program partition;
* the kernel: its reduction to 475 operations, a forward graph, definite assignment at every join, and the 76 division schemas with their operand pairs equal to the table in LOOP-BOUNDS.md;
* the transaction plan: the 53 case lengths sum to \(37+36P_0+E\), and the route constants match `repetition.json`;
* **the geometry literals:** the 42 values the generator emits, and the table the tape machine returns for GEOMETRY rows, equal the formulas of GEOMETRY-LITERALS.md at one small clock and at the paper-form clocks \(w=128,1000,2000\), and the structural subset at six more clocks;
* **the binding of the geometry registers, over every path of the executing program:** an abstract interpretation of the head's offset from \(u\) over the control-flow graph (44,369 reachable rows) shows that the only rows that can write a geometry register are the 42 GEOMETRY rows of the preamble, register \(i\) receiving literal \(i\); that the one stationary-track writer at an unknown offset is the quote copy's QUOTE row 3829, whose twelve rows and only entries are fixed; and that every one of the 380 reads of a geometry register, and the three stationary reads at unknown offsets, follow the preamble loads on every path (GEOMETRY-LITERALS.md, item 3, with the three-line loop invariant that puts the quote copy at quoteBase \(+i\ge u+645\));
* the receiver: the 65,700 local delivery cases, the counts and the layout constants.

The binding analysis models the word-tape semantics of Section 6.3 for the one initialized head (a static seek ends on its target, a dynamic seek anywhere, every other row moves by its move field).

## Number range of the reference codec

The reference packet codec and verifier keep directional counts as BigInt on materializable inputs. At \(w=10^{10}\), \(M=128(4w+8)=5{,}120{,}000{,}001{,}024\).

## How to run

PowerShell and Node 24. From the supplement root, one Node process at a time:

```powershell
./proofs/run-proofs.ps1 -Supplement .
```

It writes the output of `audit.mjs --core` to `results/certificate.txt`, extracts `results/kernel-listing.txt` from it, and writes `results/tuple-literals.txt` and `results/receiver-lowering.txt`, through `tee.mjs`. The effective codec and evaluator reference are the two files under [reference](reference/); the loader overlays them at their ordinary supplement URLs. The ROM is unchanged.
