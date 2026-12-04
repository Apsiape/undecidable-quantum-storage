# Loop trips on an initialized executing tape

Let `w >= 10^10`, `P0 = 2^w`, `P = 5 P0`, `H0 = 2q+2`, `d0 = (2A+4)H0`, `M = 128d`. All divisions are Euclidean. In the table, `n` is the unsigned dividend and `b` the positive divisor at the first row of the body. The certificate compares the two slot names and multiplicities below with the operands recovered at **all 76 sites**. The final column is an argument about reaching definitions, including earlier guards. It is used for every word width.

| Dividend slot | Divisor slot | Sites | Range of n | Value or bound on b, and reason the operands have these bounds |
|---|---|---:|---|---|
| `left.tau` | `geometry.H0` | 1 | 0 ≤ n < T | b=H0. Live left bid passed clock parsing. |
| `left.tau` | `geometry.d0` | 1 | 0 ≤ n < T | b=d0. Same old left clock on its elementary tick. |
| `decode.mainRemainder` | `geometry.H0` | 3 | 0 ≤ n < d0 | b=H0. Remainder of the immediately preceding old-clock division by d0 in each of the three decoders. |
| `decode.mainCycle` | `geometry.growStride` | 3 | 0 ≤ n < s0/d0 | b=3v. Main and Grow guards. n is floor(tau/d0) and s0 is a multiple of d0. |
| `right.tau` | `geometry.H0` | 1 | 0 ≤ n < T | b=H0. Live right bid passed parsing. |
| `right.tau` | `geometry.d0` | 1 | 0 ≤ n < T | b=d0. Same live donor, elementary tick. |
| `residues.number` | `geometry.P` | 4 | 0 ≤ n < 16P0+P | b=P. Three bank address codes are below 16P0 or zero after failure. The fourth is the accepted birth code. Each adds the literal (-bias mod P) in [0,P). |
| `center.tau` | `geometry.H0` | 1 | 0 ≤ n < T | b=H0. Incumbent branch requires live center. |
| `center.tau` | `geometry.d0` | 1 | 0 ≤ n < T | b=d0. Same old clock, elementary tick. |
| `geometry.s0` | `geometry.d0` | 1 | 0 < n = s0 < T | b=d0. The complete Grow stretch has 3vG Main cycles, followed by further stretches. |
| `decode.other` | `geometry.q` | 1 | 0 ≤ n < (sc-s0)/d0 | b=q. On the post-Grow, pre-computation branch the preceding subtraction forms floor(tau/d0) − s0/d0. Both endpoints are cycle boundaries. |
| `verifier.delta` | `literal.epoch` | 1 | 0 ≤ n < T−verifyStart | b=M+1. Both early verifier exits have been bypassed, so tau>verifyStart before subtracting verifyStart and one. |
| `compact.pose.0.address` | `compact.geometry.P0` | 1 | 0 ≤ n < P | b=P0. Left is live with bias ≤ z < bias+P before subtracting bias. |
| `compact.pose.1.address` | `compact.geometry.P0` | 1 | 0 ≤ n < P | b=P0. Same two-sided test on center. |
| `compact.pose.2.address` | `compact.geometry.P0` | 1 | 0 ≤ n < P | b=P0. Same two-sided test on right. |
| `dispatch.decode.pc` | `dispatch.decode.blockRows` | 3 | 0 ≤ n ≤ 44389 | b=64 from quotation setup. Parsed PC < 44392, eligible middle-fifth head, PC 0 and 1 already handled. Subtract two. |
| `compact.tuple.0.tape.flags.value` | `dispatch.decode.pieces` | 8 | 0 ≤ n < 10368 | b in {1,6,36,216,1296,2592,5184}. Parsed left flags. Seven TAG arms set the selected place value. TAG_OUT sets 216 after validating the replacement tag. |
| `dispatch.decode.tiny` | `dispatch.decode.pieces` | 24 | 0 ≤ n ≤ floor(10367/b₁) | b in {2,6}. In each head image n is the preceding flag quotient by the positive place value b₁ above. The later TAG_OUT signed difference is formed after this division. |
| `compact.tuple.1.tape.flags.value` | `dispatch.decode.pieces` | 8 | 0 ≤ n < 10368 | Same seven TAG place values or 216, with center flags. |
| `compact.tuple.2.tape.flags.value` | `dispatch.decode.pieces` | 8 | 0 ≤ n < 10368 | Same seven TAG place values or 216, with right flags. |
| `compact.tuple.1.tape.flags.value` | `compact.repetition.cap` | 1 | 0 ≤ n < 10368 | b=216 set in FORM on the accepted middle-fifth body branch. |
| `compact.repetition.temporary` | `compact.literal.six` | 1 | 0 ≤ n ≤ 47 | b=6. FORM just computed floor(flags/216). |
| `compact.packet.abs` | `compact.geometry.P0` | 1 | 0 ≤ n < P | b=P0. Birth selected. The immediately preceding division by P produced this Euclidean remainder. |

The clock estimate in the evaluator proof gives `T+2 < 2^(2w)`. The non-clock bounds above also fit below that number. In particular `21P0 < 2^(2w)`, `3v<T`, and `M+1=128(4w+8)+1 < 2^(2w)`. The largest intermediate trial remainder is at most `2b−1`. It fits in the lower word of at least `2w+8` bits. Leading-mask growth stops at the leading binary place and never doubles that final place.

For a positive n of bit length k, the leading loop tests its mask k times and doubles k−1 times. The digit loop consumes k bits, then makes its final zero-mask test. For n=0 the leading test succeeds immediately and one zero digit is scanned. Each loop therefore visits one row at most 2w+1 times. Each parse/write loop consumes its declared bit width (clock ≤2w, address w+4, counters bitlength(M), flags 14, PC 16, letter 3 or Boolean 1) and performs a final test. Each row shift discards at most 128·63=8064 bits. Quotation copy has 694 blocks and a final test. The finite non-travel control graph has 152 division components, 78 parse-bit components, 26 write-bit components, three row-shift components and one copy component. Its condensation is acyclic. Each component has a single backward edge. A path cannot return to a component after leaving it. Multiplying the resulting maximum row-visit count by the one-seek travel allowance in the evaluator proof bounds the complete run.
