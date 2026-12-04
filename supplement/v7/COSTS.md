# Machine costs

This count is for [LISTINGS/compact-evaluator.json](LISTINGS/compact-evaluator.json) and its byte-for-byte quotation [LISTINGS/compact-quote.hex](LISTINGS/compact-quote.hex). The native radius-one head interpreter is [typed-tape.mjs](typed-tape.mjs). The structural, repetition and verifier schedules consume old ages. The program [check-tuple.mjs](check-tuple.mjs) computes the finite graph and evaluates the Appendix A.1 arithmetic in integers.

## Program, quotation and tape motion

There are \(R=44{,}390\) native program rows, with 16 octets per row and 710,240 octets in \(p_{\rm prog}\). Head code 0 is headless, code 1 is inert reject, and the rows have codes 2 through 44,391. Octet field boundaries and operand ranges are in [LISTINGS/typed-tape.json](LISTINGS/typed-tape.json). The listing's two branch continuations are in the same head domain. Eight tape words comprise three input halves, the result half, the moving words \(a,b,r\), and a stationary work word. The auxiliary scalar is \(0\) through \(10{,}367\). The three external and nine parameter latches are separate from these eight words.

A halting promoted literal exits before input decoding. Otherwise the preamble reconstructs \(L_Q=\lceil R/64\rceil=694\) successive quotation blocks, with the earliest octet in the low eight bits and zeros after the last octet. Each full block has 8,192 bits. The copy visits one cell per block and clears the quote cell's auxiliary flags. The anchor is \(u=\lfloor P/2\rfloor\). The 645 virtual registers use the dedicated work track at \(u\) through \(u+644\). They may share physical sites with the input fields. The quote begins at
\[
u+\max\{645,\lceil J/2\rceil+1\},
\]
beyond both the registers and the entire packet body. The post-copy comparison of the loop counter with \(L_Q\) takes place one cell past the last block. Let
\[
D(w)=J+645+L_Q+2 .
\]
At most \(D(w)+1\) consecutive tape cells cover all possible visits of the initialized evaluator, including malformed packets, the two operand transfers, all three packet bodies at common positions, the result body, the virtual registers and the quote. Each SEEK or SEEK_WORD row in an initialized run takes at most \(D(w)+1\) Main cycles including head travel, then changes to its continuation. An ordinary row costs one Main cycle, including an optional unit move. The lower program's dynamic seeks target compact slots or quote blocks; a forged represented SEEK_WORD is evaluated on a tuple and never directs the lower head to its represented operand address. Barriers for arbitrary old physical heads are the two ends of the entire central fifth.

The graph with the travel self-edges suppressed has 260 cyclic components. check-tuple.mjs finds one back edge into a recognized loop for each component. An acyclic row or component is visited at most once on any path of the resulting condensation graph. There are 152 Euclidean-division components, 78 input scalar-read loops, 26 output scalar-write loops, three quotation-row shifts and one quotation copy. An input malformed tag, invalid flag, absent neighbor, read-only halt or rejected represented opcode only selects an earlier exit or another edge of this graph.

- For each Euclidean division, the two loops are the leading-mask construction and most-significant-digit-first quotient/remainder calculation. The dividend is an age below \(T\), a nonnegative clock difference or quotient at most \(T\), an address plus its residue bias below \(21P_0\), an ordinary address below \(P\), a tape mark below \(Q\), or a scalar flag below \(F\). Each divisor is positive and at most the corresponding geometry bound or a fixed literal. The number of executions of each loop test is at most \(2w+9\) for \(w\ge10^{10}\), including the exit test. Remainders and shifted residues fit with the eight spare bits in the word-width bound.
- Each scalar parse or write consumes the declared number of bits, with the same bound on iterations. Letter and word-half copies execute a fixed number of tagged reads or writes. The validity-bit transport, full pad validation and canonical result flag spread outside the head have their own Main-cycle charge.
- A quotation-row retrieval starts at block \(\lfloor(\mathrm{pc}-2)/64\rfloor\) and shifts past at most \(63\cdot128=8064\) bits before reading the fixed fields. The inner shift is a stationary lower-word operation; the bound of 8,065 row visits includes its exit. Quotation copying visits its loop at most \(L_Q+1\) times.
- There is no loop whose trip count is the width of a rank word, the value of an arbitrary old word, the length of a full fifth, or the running time of \(U\). Population count is one native word operation as in the paper. Quotation and \(U\)-row reads are fixed literal selection. The allowance counts native transitions, independent of the cost of simulating them on a host.

Consequently a bound for every path, with tape motion, is
\[
 E(w)=R\,\max(2w+9,8065,L_Q+1)\,[D(w)+1] .
\]
This deliberately charges all rows as if they executed as often as the most repeated row and each time traversed the entire compact interval. It includes promotion, reconstruction, parsing, instruction selection, old-site writes, all conflict branches and result serialization. At \(w=10^{10}\), use \(t=\mathrm{bitlength}(T-1)\le2w\). The resulting exact upper bounds are \(J\le30{,}000{,}000{,}229\), \(D(w)+1\le30{,}000{,}001{,}571\), and \(E(w)\le26{,}634{,}001{,}406{,}719{,}100{,}627{,}630{,}210\) Main cycles. Both \(E(w)\le w^{64}\) and \(E(w)<P_0\) pass, as do \(2D(w)<P_0\) and \(J+2\le P_0\). More generally \(J=O(w)\) and \(E=O(w^2)\) on the stated width range: \(a_M\le w\), \(J\le5w+143\), \(D(w)+1\le6w\), and the loop maximum is at most \(3w\). Thus \(E(w)\le w^3<P_0\) there. The \(w^3\) comparison follows because \(18R<w\) at the left endpoint and \(2^w/w^3\) is increasing for integer \(w\ge4\).

The private program of the stored-sign rule runs on a separate track in the same EVAL reservation. A clean execution takes at most 2(23169)(W+1)^2(J+L+1226) <= 66,714,913,840,219,431,739,942,895,821,238,288,658 EVAL ticks (126 bits) at W = 2^36, using J <= 3w+229; w^64 has 2,127 bits. See proofs/PRIVATE-PROGRAM.md, Section 3.

## Packet cardinality and outer schedule

Let \(a_Z=\mathrm{bitlength}(Z-1)\) for a scalar domain of size \(Z\), and put \(a_M=\mathrm{bitlength}(M)\) for the counter domain \(M+1\). The body length in child letters is exactly
\[
 J=t+w+95+a_Q+a_F+2a_M+2K,\qquad Q=44{,}392,\quad F=10{,}368,\quad K=9.
\]
The terms are one discriminant, twelve five-letter records, eight scalar bits outside the clock/address/head/flags/counters, \(w+4\) address bits, and two letters per each of twenty word fields. Position is \(\lfloor(P_0-J)/2\rfloor\). The neutral dead packet has a zero discriminant and all other scalar digits and word halves zero. The result for a dead tuple has every letter empty. These have the same parsed value. The actual full-fifth validation checks every pad and typed position concurrently before the compact parser. The compact parser also checks tag and zero-payload rules in the body, all scalar domains and canonical empty-letter payloads. Every legal mutable field is round-tripped, including work and operand words on headless cells.

| Item | Main cycles |
|---|---:|
| Reset the private output bank | \(1\) |
| Nine input sends | \(26P_0+17\) |
| Vote, validate and spread | \(P_0+1\) |
| Two gathered packet-and-invalid transfers | \(2P_0+4\) |
| INIT, LOAD and two unit transfers | \(4\) |
| Evaluator | reserve \(w^{64}\), use at most \(E(w)\) |
| Result flag and formation | \(P_0+1\) |
| Five output sends | \(6P_0+9\) |
| Total charged before final padding | \(36P_0+37+w^{64}\) |

This uses one injection and one overwrite for each nonzero displacement, one assignment for each zero displacement, and one head transition per occupied Main instruction within EVAL. The remaining full repetitions each have \(28P_0-37\) Main cycles of padding. There is no change to \(T\), shrink dates, service dates or verification plateaus. The verifier epoch is one injection and \(M\) shifts, with a reset and final ballot in their explicit slots. Both no-birth plateaus and the donor inequalities are in the exact check output.

## Uniform rank lift

Keep \(w\), the geometry, the packet schema, the tape head alphabet and \(p_{\rm prog}\) fixed across ranks. Double the word width from \(h\) to \(2h\). For \(h\ge\max(8192,2w+8)\), all local scalar/address/clock arithmetic and complete literal quote blocks fit in one lower word. The promoted words and all arbitrary mutable words use two lower halves. COPY and Boolean operations act on halves, ADD uses the low overflow comparison and adds the carry high, comparison compares high first, shifts use the seam, and POPCOUNT adds the two counts. For \(h\ge4\), \(2h<2^h\). Hence the same elementary native operations execute their represented word effect with a fixed count of lower word operations.

SET, FLAGS, TAG and the move tests work on bounded scalars. TAG_OUT rejects a nonzero high half or a low value above five. LATCH copies both halves of the stored mutable latch. Repetition LOAD instead loads the true promoted parameter or external word. GEOMETRY, QUOTE and U_TABLE refer to the same fixed data at both ranks. A high half on a ROM index makes it out of range and returns zero; a valid value fits entirely in the lower half. PUBLISH tests the OR of the two halves. SEEK_WORD treats a nonzero high half as larger than any ordinary address. The reconstructed row is read from the head's own private literal copy, using an old represented head code, and the simulated head issues only the single local instruction at that code. Stationary, from-left and from-right priorities then select an incoming head; its three moving words replace the incumbent's moving words after the incumbent's local writes. The direction and priority tests use both old addresses and ages. A rejected instruction is stationary code 1, whereas code 0 makes no claim. Lack of a receiver across a barrier or an incompatible link drops that request and preserves its ordinary source writes.

Represented INIT installs the same entry code and resets the same eight work-word tracks. When that represented head subsequently reaches the bootstrap rows, the higher rule reconstructs the same preamble and quotation by these same opcodes and literal reads. The construction therefore executes the same instruction set one rank up, with the same compact clock and space bounds. There is no call to a host native rule from the compact tape program.

## Reader and physical alphabet

The receiver listing is bound to a physical field layout. Its compiled table is LISTINGS/receiver.rows.json, which receiver-machine.mjs regenerates from LISTINGS/receiver.json; proofs/RECEIVER-AND-LAYOUT.md proves its correctness and job bound. The radix-16 machine has 26 digit tracks, two ternary tracks and five bits. At the chosen \(w,n_0\) it has 552 routine states and 21 launch and return states including cadence as a separate bit for a live head. This gives
\[
S_{\rm work}=16^{26}3^2 2^5(1+2\cdot573)
 =6700010058831878201165039200817381376 .
\]
This includes arbitrary legal headless work tracks. A clean launch has \(2\ell+1\) transitions for the \(\ell=\mathrm{bitlength}(n_0)=20\) bits, or 82 charged rounds plus at most three boundary rounds. It requires \(L\ge\ell+1\); accepted sufficiently large passing lengths satisfy that bound.

For an interior segment of length \(L\ge1\) put \(b_L=\mathrm{bitlength}(L)\). One expanded operation uses at most \(4L+4\) head transitions including seeking, scanning, returning and dispatch. There are at most \(128L+512(b_L+1)^2\) source operations. Count and scan use at most \(50L+4\); the two multiplication loops use at most \(40(b_L+1)\); binary lengths, literal cap and candidates use at most \(160(b_L+1)^2\); radii, runs and capped period setup use at most \(128(b_L+1)^2\). Products and length loops involve at most \(3b_L\) bits before cap, the bin loop has no more than \(b_L+1\) iterations, and computing the stripe period performs at most \(b_L\) successful doublings before its cap at \(L+1\). With the two-round cadence, launch and crossing this gives
\[
R_{\rm job}(L)\le 2^{15}L^2(b_L+1)^2.
\]
Numerical digit support is at most \(b_L+9\) cells at the chosen \(w\), from \(4b_L+34\) bits per track; publication and input can span the segment. On the paper's passing wall event \(L\le4p^{-3/2}\), \(b_L+1\le2x\) for \(x=\log_2(1/p)\ge2^{100}\). The time bound is at most \(2^{21}x^2p^{-3}<p^{-4}/2\le S/2\) since for \(2^a\le x<2^{a+1}\), \(22+2(a+1)<2^a\) for integer \(a\ge100\). For work space the passing lower length bound \(L\ge2^{x/2-1}\) has ample room for \(b_L+9\) numerical cells and \(\ell+1\) launch cells. The joint and forgetting budgets retain their previous proof hypotheses.

Put \(W_0=2^{\ell_0}\). The native product and physical product are exactly
\[
\begin{aligned}
N_{\rm data}&=1+T(16P_0)(5W_0)(1+5W_0)^{11}2^8
   (44392)(10368)(M+1)^2 W_0^{20},\\
N&=2N_{\rm data}\,2^{m_h(2v_h-1)+118m_hs_h}\,
       S_{\rm work}^{59m_hs_h}.
\end{aligned}
\]
There is one Dead symbol. The twelve letter fields are one live retained field and eleven possibly empty scratch letters. The last power of \(W_0\) counts the eight tape words, three external and nine parameter latches. The true read-only operands and literal program are fixed rule data and add no state factors. The physical factor of two is the raw bit, the power of two counts reference, wall and mode replicas, and the work factor counts the corresponding work replicas. Probe offsets read the common raw bit; they add no stored fields. The constrained count is exact for the chosen completion. See [TUPLE.md](TUPLE.md) for the numerical and symbolic choices.


## Scope of the path bound, and the loop counts

The bound E(w) is for an initialized run: one head, started by INIT. It holds for all inputs of such a run, including malformed packets, forged represented heads and every conflict branch, because those only select edges of the same control graph. It is not a statement about several physical heads on the executing tape after noise; that case belongs to the organization proof of the paper.

check-tuple.mjs computes the shape of the control graph (260 loops, each with one backward edge, none nested: 152 division loops for 76 divisions, 78 scalar-read loops, 26 scalar-write loops, 3 shifts of a quoted row, 1 copy of the quotation). The number of passes of each loop is bounded from the generator as follows (proofs/LOOP-BOUNDS.md gives the divisions pair by pair). In a division the leading-mask loop runs as many times as the dividend has bits and the digit loop once more. The 76 dividends are: an age, range-checked below T at parse, or a donor's age, likewise; a remainder below d_0; a Main-cycle index; the literal s_0; a difference that is nonnegative on its branch; a biased address, range-checked below 16 P_0, plus a shift below P; an ordinary address; a head mark minus 2, range-checked below Q and tested to be at least 2; flags, range-checked below F, and their quotients. A record whose parse fails has its clock and address set to zero before use. So every dividend is below 2^(2w), and each loop test runs at most 2w + 1 < 2w + 9 times. Scalar loops run their declared width, at most 2w. A row shift takes at most 63 * 128 steps, and the copy of the quotation 694. No loop is controlled by an unchecked packet value, a word width, or the running time of U.
