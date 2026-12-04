# Receiver correctness and physical fields

**Theorem.** In a correctly cleared segment of \(L\) open sites between stable walls, with the left wall switched to uninterrupted RUN and the stipulated static reference, the shipped receiver accepts exactly the specified bin, stores its index, and publishes at every site the stripe bit given by the nearest endpoint, at or to the left within \(R\), whose complete pattern (a one followed by \(k\) zeros) is inside the open segment, and zero if there is none. Wherever the required left lookup window of \(R+k+1\) sites is contained in the segment, this agrees with the full-row stripe formula of the paper (Section 8.3); in particular at every observation farther than \(R+k+2\) from the walls. The clean job, including launch and publication, fits the stated \(2^{15}L^2(b_L+1)^2\) rounds, where \(b_L=\operatorname{bitlength}(L)\). On a passing segment at the stated tuple it fits before \(S/2\). The role embedding implements the stated logical projections with the stated alphabet.

## From the local rule to a single head

The receiver compiler at \(w=10^{10},n_0=10^6\) produces the supplied 573-state table, with the same state ordering used for ordinals. In a segment cleared by CLEAN every work cell, including its delayed mode and arm, is blank. On RUN the first open cell takes the old left wall's mode, arms on the rising delayed-mode edge, and launches one head on the subsequent update. Further RUN refreshes preserve a true delayed bit. Interior RUN propagates from the old left wave at speed one. The head advances by at most one cell in two updates, so a newly reached cell already has RUN work when the head needs to execute there. Stable walls bound the scan. There is exactly one active head until it stops. A newly formed wall or a CLEAN outside these hypotheses has its own specified reset.

For an active head step the source updates its digit/marker/display locally. A stationary successor stays at the source. A moving successor is delivered from that old source to just one neighbor. Only the source-side end in the direction of movement can suppress that movement. Rightward scans (left shifts, comparisons, cursor searches, literal launch and constants) consult the right end for a right move. Leftward scans (home and right shifts) consult the left end for a left move. The other operations stay. Therefore the receiving site can determine the lateral request using its own wall bit, even though it lacks the source's far neighbor. On a slow phase the head stays, flips to active, and makes no data change. This proves the two-round cadence and the correspondence with sequential transitions. On arbitrary multiple requests the local rule counts candidates including a launch, accepts the unique one, and clears the head for a conflict.

`audit.mjs` compares `proposeReceiver` at the source and both destination sites with the single-head specification written out in `audit.mjs`, for every row, all four end configurations, and the relevant local digit or cursor choices: 65,700 active-step cases. The two sides of this delivery comparison read the same instruction row; correctness of its arithmetic, schedule and published answer uses the separate argument below. For a sweep it enumerates the read digit pair, for compare its tested digits, and for literal/reference the three-way or binary input. Frame preservation follows by inspecting the named single-field patches and the old-work spread in `receiver-machine.mjs`. Stable-wall induction and cadence extend the finite projection computation to an entire clean run.

## Counter and cursor invariants

A numerical track with digits \(d_i\) stores \(\sum_{i=0}^{L-1}d_i16^i\), with site zero next to the left wall. A command begins at the left end unless it is an internal cursor continuation. The generated home row moves left until that end. The table implements the following commands.

| Command family | Invariant and consequence |
|---|---|
| Clear, copy, inc, dec, add, left shift | After the first \(i\) digits the low \(i\) output digits are final. The carry is the quotient of the local digit sum by 16, or a borrow for decrement. Starting carry is one for inc/dec, zero otherwise. The last nonzero carry/borrow aborts. |
| Right shift | Seek right, scan back. The digit is \(\lfloor d_i/2\rfloor+8c\), with next carry \(d_i\bmod2\). Starting carry is zero. |
| Compare, odd, flip | Low-to-high compare keeps the sign of the most significant unequal digit seen. The immediate 8 in the magnitude test applies only at the low digit. Higher digits compare with zero. Odd reads low parity. Flip toggles the parity track's low bit. |
| Constant and its zero tail | Write the low-to-high hexadecimal digits, then zero all remaining cells, returning home. If a needed higher digit would be lost, take the listed overflow edge. |
| Cursor | A mark at the left end establishes one cursor. Read/publish scans from home to it and returns. NEXT removes it and marks its successor, or removes it and takes the end branch at the last site. A blank ending the literal also removes its cursor. Subsequent phases can therefore reuse the track. |
| Multiply, bit length | In shift-add multiplication, \(\mathrm{product}+\mathrm{mulA}\cdot\mathrm{mulB}\) equals the input product at the loop head. If the halved multiplier is zero the extra doubling is skipped. The source operands have been copied before the product is cleared. In bit length the number of right shifts until zero is exactly the number of binary digits, allowing zero to have length zero. |

The launch rows emit the big-endian binary digits of \(n_0\) in order. They need \(\ell+1\) sites for \(\ell\) digits, including the final right move. Return reaches site zero. Insufficient space terminates the launch. At the flagship \(\ell=20\). Scanning the advancing count cursor increments \(L\) exactly once per site. The two multiplies compute \(L^2,L^3\), and the decrement after bit length computes \(b=\lfloor\log_2 L^3\rfloor\). A zero \(b\) rejects. The `smax_loop` divides \(b\) by eight while the quotient step is possible, counting \(s_{\max}=\lfloor\log_8 b\rfloor\). Reading the literal uses \(s\gets 2s+\mathrm{bit}\), requires leading one and checks \(s\le s_{\max}\) after each digit.

At candidate entry \(s=n_0+n\), \(A_n=8^s\), and \(n\) starts at zero. The cap \(s\le s_{\max}\) is exactly \(2^{A_n}\le L^3\). The stored upper test is \(\operatorname{bitlength}(L-1)\le2A_n\), equivalent to \(L\le 2^{2A_n}\). Failure of the upper test increments \(s,n\), multiplies \(A_n\) by eight, and repeats after the cap check. Thus accept exactly when \(A_n/3\le\log_2L\le2A_n\). The bins are disjoint because the next lower endpoint is \(8A_n/3>2A_n\). READY sets the boundary bit with the index already in track \(n\). An exhausted candidate search stops with blank publications.

The accepted machine computes \(k=\lfloor A_n/8\rfloor\), \(R=2^{\lfloor A_n/4\rfloor}\). The period loop multiplies by five and then doubles \(w\) times, for each of \(n\) factors. It represents \(P^n=(5\cdot 2^w)^n\) while at most \(L\), then caps at \(L+1\). The zero-exponent case gives one. If the width literal itself overflows, even one such factor would exceed \(L\), making the same cap correct. On a segment every distance used for stripe publication is less than \(L\).

Immediately after processing a reference site, `seen` with its zero count describes a most recent one still needing zeros to reach \(k\). A one resets the count. Exactly on the \(k\)-th consecutive zero after a one, reset seen and establish a fresh anchor, distance, remainder and parity zero. Extra zeros cannot create another endpoint without a new one. Before consuming each next reference, increase the distance of a remembered endpoint, forget it past \(R\), and otherwise increment the remainder, resetting and flipping parity when it reaches the period. A new endpoint overrides this update. Hence the memory is the nearest in-segment endpoint within radius \(R\) and its parity is \(\lfloor(x-o)/P^n\rfloor\bmod 2\). Each visited site gets that parity when anchored, zero otherwise. The last site's publication precedes STOP. At an observation farther than \(R+k+2\) from the walls this is exactly the unbounded-reference-window answer.

## From program lines to a clean-job deadline

Number the instruction arrays in `LISTINGS/receiver.json` from 1 to 110. A label adds a jump site. The compiler expands each multiply into 12 instructions and four label jumps, and each bit-length macro into seven instructions and two label jumps. A compiled primitive enters at the left end, except for identified internal moves to a cursor, the right end, or home. The following interpretation accounts for those moves. In a sweep the memory state is the incoming one-bit carry or borrow. Copy and clear have one memory state. A right shift starts by seeking the right end and scans left with the previous low bit as carry. Compare keeps the sign of the highest differing digit scanned, initially zero; its immediate operand, when present, occupies only the low digit. A home continuation consumes at most L transitions including its departure to the next instruction. A cursor NEXT has three continuations: mark the successor and return home, return home on exhaustion, or scan farther to locate the old mark. A constant has one forward chain and a forward zero tail, or the overflow exit. None of these command implementations nests two digit sweeps. Allow **K=4L+4 active transitions** per expanded source site, including dispatch, the outward travel, one return, and the extra mark or end decision. Jump, ready, mark, flip, stop and odd test also fit K. A shared home is charged to the command that reaches it. The lowering computation of [receiver-lowering.mjs](receiver-lowering.mjs), run by [receiver-check.mjs](receiver-check.mjs), first expands the two arithmetic macros, then reads each compiled command family, follows its home and cursor targets, and compares every carry and sign state, each immediate digit and each launch bit. It accounts for every actual state and recounts each source-line interval in the table from its expansions. This is the connection between the source-site count and the 573 finite states.

Write B=bitlength(L), b=floor(log₂(L³)), Smax=floor(log₈ b) on the branch b≥1, ell=bitlength(n₀), and a=Aₙ on acceptance. In the table, the third column bounds visits **per expanded site in that row**; multiplying by the second column and K bounds all transitions charged to that phase. The fourth column displays the resulting per-pass cost bound. Straight-line sections have one pass. Upper bounds include a final loop test if needed. An early reject truncates the indicated visits.

| Source lines and phase | Expanded sites | Passes or invocations per site | Active transitions per pass | Counter or cursor that pays for the passes |
|---|---:|---|---:|---|
| 1, count mark | 1 | 1 | K | Start at the first cell. |
| 2–3, count | 3 | L | 3K | NEXT advances a unique cursor, including exhaustion after the last increment. |
| 4, copy L | 2 | 1 | 2K | Enter from count exhaustion. |
| 5, first multiply | 16 | B+1 | 16K | Multiplier starts at L and loses one binary digit by halving on every nonzero pass. |
| 6, second multiply | 16 | B+1 | 16K | The new multiplier is again L, independently of the squared multiplicand. |
| 7, bit length of cube | 9 | 3B+1 | 9K | At most 3B nonzero right shifts, then the zero test. |
| 8–11, initialize logarithm | 4 | 1 | 4K | Reject b=0 before the base-eight logarithm. |
| 12–17, base-eight logarithm | 7 | Smax+1 | 7K | Each continuing pass replaces tmp by floor(tmp/8). Starting from b, the loop stops when tmp<8. |
| 18–19, literal entry | 4 | 1 | 4K | Mark left end and require a leading one. |
| 20–27, literal digits | 11 | ell+1 ≤ L+1 | 11K | One cursor advance per accepted prefix digit. Exceeding Smax exits immediately. After a successful launch ell≤L−1. |
| 28–29, candidate setup | 3 | 1 | 3K | Form L−1. |
| 30, bit length of L−1 | 9 | B+1 | 9K | Halving consumes at most B digits. |
| 31–33, exponent setup | 3 | 1 | 3K | Set exponent countdown to validated s=n₀. |
| 34–39, construct first exponent | 7 | n₀+1 ≤ Smax+1 | 7K | Three doublings and one decrement per unit of e; a final zero test. |
| 40–49, candidate search | 11 | Smax−n₀+1 | 11K | Visit s=n₀,…,Smax at most once. Check the next cap before increasing n or multiplying Aₙ by eight. |
| 50–58, accept and prepare radius | 10 | 1 | 10K | Store k and e by right shifts of a. |
| 59–62, radius | 5 | floor(a/4)+1 | 5K | Each pass doubles R and decrements e. Here a≤b≤3 log₂ L. |
| 63–64, period setup | 3 | 1 | 3K | Start period at one and remain at n. |
| 65–72, period factors | 9 | n+1 | 9K | Each completed outer pass decrements remain; an overflow or cap permanently exits both loops. |
| 73–77, period shifts, aggregated over all factors | 6 | B+n+1 | 6K | Each executed doubling increases a *single positive period* that survives the outer back edge. At most B doublings can execute before exceeding L, including the last overflowing cap comparison. Add at most n zero-shifts tests, one per completed factor, and one slack test. |
| 78–79, next factor | 3 | n | 3K | Only completed factors reach the decrement. |
| 80–82, cap and stripe mark | 5 | 1 | 5K | One cap exit at most, one stripe scan. |
| 83–108, publish scan | 34 | L | 34K | For a fixed cursor position the control graph is forward until NEXT. Each site issues one publication. |
| 109–110, terminate | 4 | 1 | 4K | At most one of the terminal arms executes. |

There are 185 expanded sites. Since B≤L, Smax≤L and n≤Smax, the largest entry in the visit column is at most 4(L+1); for example 3B+1≤4(L+1). The launch chain is outside that table. It performs at most ell outgoing writes and ell+1 return transitions if launch succeeds, and at most L transitions before an end abort. Two synchronous rounds per head transition, plus the launch/wave allowance, give

\[
  2·185·4(L+1)(4L+4)+4L+6
   \le 2·256·4(L+1)(4L+4)+4L+6
   < 2^{15} L^2(B+1)^2 .
\]

For the last inequality use L+1≤2L, 4L+6≤10L² and B+1≥2. The left bound is then at most 32778 L²; the right side is at least 131072 L². The front of uninterrupted RUN advances at one cell per round and precedes a head advancing at most once every two rounds.

On acceptance a≤3 log₂ L. Products during the two multiplications never exceed the final input product: product+mulA·mulB is invariant at the loop head and doubling is skipped after the multiplier reaches zero. Thus L³ bounds even the intermediate multiplicands on those paths. The growing literal before rejection is at most 2 Smax+1 after a previously accepted prefix. The other search registers are bounded by b, 2b or B. R≤L^(3/4), the pre-comparison shifted period is at most 2L, and the factor-five intermediate at most 5L. The distance check can form R+1 and the cap L+1. For the listed w, the width literal has 34 bits; at sufficient lengths all these numbers fit below 16^L. The occupied significant digits per track are O(log L). Movement to the last site on a scan is included even when the high digits are zero.

Put \(x=\log_2(1/p)\). On the paper's passing test \(L\le4p^{-3/2}\), \(L\ge2^{x/2-1}\), \(x\ge2^{100}\). Then \(b_L+1\le2x\), and the job bound is at most \(2^{21}x^2p^{-3}<p^{-4}/2\le S/2\). Indeed \(22+2\log_2x<x\) on this range. The lower bound on \(L\) accommodates the literal and the counter support. This is a timing statement under the segment and stable-reference hypotheses of the deterministic job. Their probability is a separate estimate.

## Finite alphabets and the physical projection

The mixed-radix work ordinal starts with \(0\) for no head, otherwise \(1+2i+s\) for state index \(i\) and cadence \(s\). Append the five bits, two ternaries and 26 radix-16 digits. Successive Euclidean remainders in reverse order uniquely recover all components, including arbitrary inactive work on a headless site. Thus
\[
 S_{\rm work}=(1+2\cdot573)\,2^5\,3^2\,16^{26}
 =6700010058831878201165039200817381376.
\]
The allowed tuple fields of I2 give, for \(W_0=2^{\ell_0}\),
\[
 N_{\rm data}=1+T(16P_0)(5W_0)(1+5W_0)^{11}2^8(44392)(10368)(M+1)^2W_0^{20}.
\]
The additive one is native Dead. The required letter is live, eleven are optional, and the 20 unrestricted words comprise eight tape slots, three external and nine parameter latches. The true parameter is part of the rule. Each data clock class contains live tuples, and \(N\ge T+1\) and \(N\ge2^{w+4}\) follow immediately by fixing other live fields and varying clock or address.

Let \(f=b_h+2+(2v_h-1)\), \(g=f+195s_h\), \(D=2+m_hg\). Channel \(i\) occupies \([1+ig,1+(i+1)g)\). Its reference group uses \(b_h+2\) probe offsets followed by \(2v_h-1\) replica offsets. Receiver \(j\) begins at \(1+ig+f+195j\); relative offsets 0–12 and 13–17 are wall and mode probes, 18–76 are wall replicas, 77–135 mode replicas, and 136–194 work replicas. The disjoint half-open intervals cover exactly offsets 1 through \(D-2\). Data use zero and \(D-1\) is spare. Quotient and remainder by \(g\), then by 195, are the inverse used by `assign`. This proves indexing for every channel and owner without enumerating their product.

For a write at physical position \(x\) to field \(a\) the reconstructed logical center is \(x-a\). An old neighbor's role \(b\) is at \(x-a+\delta D+b\), \(\delta=-1,0,1\). Stored reads select field \(b\) there, and probe reads select its raw bit. Thus \(|\delta D+b-a|\le2D-1\) for all field updates. The data projection reads the three old data fields at stride \(D\), and supplies the old per-channel strict majority of \(s_h\) displayed bits. Reference refresh tests its probes and otherwise retains the old plurality. For each private group, count equal old full ordinals, take the first occurring maximum-frequency value, execute one logical proposal and send that same value to each replica of its group. The insertion order used for plurality realizes the stated tie rule. Blank display exports zero and raw deterministically proposes zero. These are precisely the field projections in `physical-rule.mjs` and `receiver-replicas.mjs`. Within one logical lane different roles and different translated sites have disjoint primitive offsets. Different lanes need no independence for this count.

Consequently the declared physical alphabet and radius are
\[
 N=2N_{\rm data}\,2^{m_h(2v_h-1)+118m_hs_h}S_{\rm work}^{59m_hs_h},
 \quad D=1002373339998272611998,\quad r_0=2D-1=2004746679996545223995 .
\]
The factor two is the common raw field of a symbol. Probe and spare offsets contribute no further stored fields. The formulas are an effective finite presentation, by mixed-radix enumeration and finite arithmetic on each projection. The radius is the declared sufficient radius. At these sizes a literal JavaScript array expansion of the physical alphabet is unnecessary.

