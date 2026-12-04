# What the programs compute, and what they do not

The universal statements of this supplement, for every legal input and every admissible width and rank, rest on the written arguments of [R1-LOW-BIT.md](R1-LOW-BIT.md), [SELECTOR.md](SELECTOR.md) and [DEADLINE-AND-ALPHABET.md](DEADLINE-AND-ALPHABET.md), together with the written proofs of the version 7.0.0 supplement in `../v7/proofs/`. The programs compute finite facts that those arguments use, and they test consequences of the arguments on finite samples. This file says which is which.

## Scope of the executable tests

* **Bytes and identities (complete).** Decoding of every row, the SHA-256 of the decoded octets, byte-identical regeneration of every listing, the identity of the R2 bytes with the v7 bytes, the identity of R1's kernel rows 3–3330 with v7's up to the exit relocation, the construction of \(V\) from \(U\)'s templates, every transition triple of \(U\) and \(V\) through the immutable lookup, and the alignment of R1 with the v7 listing are computed over the whole listings.
* **Kernel (semantic, sampled).** `../audit.mjs` reduces the structural kernel to 475 operations and `../kernel-local.mjs` interprets them against the guarded commands G1–G12 of [../v7/proofs/native-rule.mjs](../v7/proofs/native-rule.mjs) on 59,616 cases at word width 32, 59,400 at width 128 and 42,840 at width 8192 per evaluator, and on a small exhaustive grid of 12,192 ages × 32 addresses × 3 roles (1,170,432 cases) with the other fields fixed functions of the grid coordinates. These runs sample paths through the kernel; they do not enumerate all syntactic paths or all legal triples.
* **Outside the kernel (syntactic binding, sampled meaning).** Outside the structural kernel the executable tests bind rows to their meaning syntactically, by comparison with a second, instruction-level description in `../audit.mjs`, and test meaning on 101 initialized scenarios that execute 24,520 of the 44,253 R1 rows (24,680 of the 44,390 R2 rows). The universal claims rest on the written proofs. The second description was written together with the generator, so their agreement shows faithful transcription, not meaning: a row changed coherently together with its description outside the kernel can pass every semantic layer, and only the written proof excludes it. The tests are therefore not a full semantic certificate.
* **Nonhalting of \(U(1)\).** Proved in writing from the register invariant of [U.md](../v7/LISTINGS/U.md) ([R1-LOW-BIT.md](R1-LOW-BIT.md), Section 3); `../machines/test-u1.mjs` corroborates it through 1,200 instruction boundaries and is not a proof.

## The programs

Run them with `../run-checks.ps1` or `../run-checks.sh` (see `../README.txt`); each writes `../results/<name>.log`.

| Step | Program | What it computes |
|---|---|---|
| generate-U, generate-R1, generate-V, generate-R2, generate-receiver | `machines/universal-machine.mjs`, `machines/compact-evaluator.mjs`, `machines/selector/v-machine.mjs`, `machines/selector/compact-evaluator.mjs`, `machines/receiver-machine.mjs` | Regenerate `U.json`, the R1 listing and quotation, `V.json`, the R2 listing and quotation, and the receiver rows at \(w_c=10^{10}\), \(n_{\rm bin}=10^6\); the runner requires every regenerated file to be byte-identical to the shipped one |
| instances | `instances.mjs` | \(U\), the receiver source and rows, the R2 listing, the native tables, the field list and eight shared program sources equal the v7 ones; R1 rows 3–3330 equal v7's up to the exit relocation; \(V\) is \(U\) with the valuation prefix built from \(U\)'s templates; 7,545 \(U\) and 8,090 \(V\) triples through the immutable lookup; the R1 literal words of \(U(1)\) |
| geometry-r1, geometry-r2 | `machines/check-geometry.mjs` [`--selector`] | The 260 cyclic components and their back edges; the inequalities of [N] Appendix A.1 at \(w=10^{10}\); the evaluator, packet and alphabet sizes; the EVAL bound |
| selector | `machines/check-selector.mjs` | The R2 tuple, margins, stride, radius and \(S_{\rm work}\) in exact integers; an illustrative padding bound |
| valuation | `machines/test-valuation.mjs` | \(V(0)\) loops in place; \(V(m)\) enters `loop` in the state of \(U(\nu_2(m))\) for \(1\le m\le128\) and agrees for 256 steps; 16,180 bit-plane promotions of \(V\)'s rows |
| u1 | `machines/test-u1.mjs` | \(U\) on input 1 through 1,200 instruction boundaries (19,286,423 transitions): \(N=1\), \(X=i\), other registers 0, no HALT |
| physical | `machines/test-physical.mjs` | Offsets and fields of the physical product on small instances, shifted proposals, radius |
| receiver | `machines/test-receiver.mjs` | The compiled receiver rows against the trial table; bin decision, stripe parity and range on full head runs; launch literal and cadence; walls, CLEAN, RUN and display (1,740 assertions) |
| low-bit | `machines/test-low-bit.mjs` | The R1 host codec at two word widths: scalar reads, biased address, inner tags, low half, endpoints, neutral canonicality, a counter of \(2^{53}+1\) |
| whole-repetition-r1, whole-repetition-r2 | `machines/test-compact-evaluator.mjs`, `machines/selector/test-evaluator.mjs` | The initialized evaluator against the direct native rule (R1: 128 triples in 95 named cases; R2: 121 triples in 88 named cases), and one complete toy repetition, live and dead, through all five output fifths |
| literal-loads | `machines/test-instances.mjs` | Physical addressed LOAD in both base instances, including the selector displays; the 16 basis words of the two-tick shuttle |
| codec-boundary | `codec-boundary.mjs` | The host readers on sparse arrays (below) |
| audit-r1, audit-r2 | `audit.mjs r1`, `audit.mjs r2` | Decoding and SHA-256; every row outside the kernel against the instruction-level description; the 76 divisions and their operand pairs; the 4,897-row represented-head images; the program partition; the kernel reduction and its semantic comparison; the geometry-register binding over every path; the 42 literals at four clocks and the 474 formula comparisons; the receiver delivery cases |
| mutations-r1, mutations-r2, mutations-family; table-mutations | `mutations.mjs`, `table-mutations.mjs` | The mutation campaigns below; `results/*.tsv` lists every mutant |
| (separate) | `proofs/rom-alignment.py` (Python 3) | The alignment of R1 with the v7 listing ([R1-LOW-BIT.md](R1-LOW-BIT.md), Section 1) |

The `family` lane runs the same campaign on the released v7 evaluator with its hardwired tag layout, as a comparison; the Rice family of [N] Theorem C is proved in the version 7.0.0 supplement itself.

## Scenario and mutation results

The initialized-evaluator harness compares the published serialized answer with the direct represented step: it reconstructs the INIT tracks and the addressed LOAD inputs, charges the traversed distance on each contracted seek, executes the primitive word operations and reads the actual immutable lookups. A mutant is re-quoted, and the direct step receives the same mutated ROM and block, so a forged instruction that reads a changed quotation sees the change on both sides. A run that exhausts the harness's own instruction budget is inconclusive; a byte mismatch, a checksum difference or a hit on the mutated PC earns no kill. Seeded mutants use Xorshift32 with seed `0x51a7c0de`, reset per evaluator; a partial shuffle selects 2,048 distinct PC rows per run and replaces one field by a different legal value. This samples the row domain with one alteration per selected row; it is not uniform over all field and value pairs.

| Machine | Scenarios / distinct executed PCs | Seeded | Local contract | Published result | Either | Undetected | Hand faults detected |
|---|---:|---:|---:|---:|---:|---:|---:|
| R1, low-bit layout, \(U\) | 101 / 24,520 | 2,048 | 1,373 | 526 | 1,502 | 546 | 20 of 20 |
| R2, tag layout, \(V\) | 101 / 24,680 | 2,048 | 1,359 | 524 | 1,491 | 557 | 26 of 27 |
| v7 evaluator, hardwired family, \(U\) | 107 / 24,680 | 2,048 | 1,359 | 523 | 1,490 | 558 | 21 of 21 |

The undetected seeded edits are unclassified and stay in the denominators. The one undetected hand fault, at R2 PC 3562, changes OR to XOR in the extending SEARCH branch. On a true SEARCH mask \(\mu=2^k-1\) (masks start at 0 and the extension of \(2^k-1\) is \(2^{k+1}-1\)), \((\mu+1)\bmod2^h\) is a single previously unset bit or zero, so OR and XOR agree on these operands, including the carry-out case, and the high carry is computed separately. The mutant agrees with R2 on every reachable true operand of that branch; this is not a claim that the two immutable tables are identical under a forged read.

| Table and sampling domain | Seed | Sample | Local next-step differences | Further observation | Undetected locally |
|---|---|---:|---:|---|---:|
| \(U\), state/letter/column positions out of 22,635 | `0xa31b92ef` | 2,048 | 2,044 | 262 distinguished on a clean unary execution prefix | 4 |
| \(V\), positions out of 24,270 | `0xa31b92ef` | 2,048 | 2,045 | 212 distinguished on a clean unary execution prefix | 3 |
| receiver, row/field/value triples from 1,854 field positions | `0x9a65b872` | 2,048 | 1,662 | 7 of 7 planted functional changes detected | 386 |

All four \(U\) and three \(V\) local survivors are at HALT; the scalar step returns without consulting a row after halt, so they are invisible to that stepping interface, although the immutable lookup still holds those columns. The 386 receiver survivors are unclassified. Altogether there are 12,288 seeded mutant applications in six campaigns and 75 hand-planted applications across the three evaluators and the receiver; 74 of the latter changed the observed output.

## The host packet readers

The packet readers `../machines/packet-machine.mjs` (R1) and `../machines/selector/packet-machine.mjs` (R2) validate every letter with an explicit loop. An earlier form of these readers, and the reader `../v7/packet-machine.mjs` of the version 7.0.0 supplement, validate with `Array.prototype.every`, which skips the vacant indices of a sparse JavaScript array. With \(P_0=512\), \(T=1234\), \(M=16\), \(h=8\), \(K=9\), \(F=10368\) and the lane's own \(Q\), take the live default tuple: deleting element 0 (endpoint padding) leaves an array of length 512 that the earlier form parses as the original live tuple, and deleting position 1 of the packed body makes `unpackBody` throw a `TypeError`. In the v7 reader a neutral packet with a hole in its body also parses as canonical neutral. A dense array with an explicit `null` is rejected by every form. The repair replaces the two `every` calls by

```js
function allValid(letters, first) {
  for (let i = 0; i < letters.length; i++) {
    if (!valid(first + bi(i), letters[i])) return false;
  }
  return true;
}
```

which sees a missing letter as `undefined`, which `valid` rejects; the length tests are unchanged. `../codec-boundary.mjs` tests that the shipped readers reject both sparse inputs and keep the dense live, neutral and explicit-null answers, and reproduces the earlier behaviour from the shipped source. The native rule has one physical symbol per site and propagates a bad local letter, so the defect concerns the host reader only and has no bearing on (I2). The host readers return scalar counters as JavaScript numbers below \(2^{53}\) and as BigInt above (`../results/audit-r1.log`, the \(2^{53}+1\) witness); this is a host representation and not part of the proofs.

## Not covered

The probability and organization estimates of [N] Sections 8–10, the quantum, compiler and probability arguments of the two papers, and v7's own written proofs, which are used as released.
