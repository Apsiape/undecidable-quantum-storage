# Parameter tuple for the listed completion, admissible relative to the constants ledger

The exact integer comparisons are computed by [check-tuple.mjs](check-tuple.mjs) and [check-costs.mjs](check-costs.mjs). The compact evaluator, serializer, quotation, universal machine and receiver have counted listings. The construction uses the schedule and helper choices of [CONSTANTS-LEDGER.md](CONSTANTS-LEDGER.md). At \(w=10^{10}\) the counted EVAL and the packet fit, so no exponent or clock reservation needs to change. The large cardinalities and dates are exact integer expressions.

## Geometry, clock and literal

Use \(w=10^{10}\), \(q=w^2\), \(A=w^3\), \(B=128q\), \(v=w^4\), \(P_0=2^w\), \(P=5P_0\), \(d=4w+8\), \(m=\lfloor w/5\rfloor\), \(M_0=2m\), \(M=128d\), \(\Delta=1024q\), \(H_0=2q+2\), \(d_0=(2A+4)H_0\), and \(d_1=qd_0\). Define
\[
 G=\left\lfloor\frac{7P}{5v}\right\rfloor,\qquad
 J_0=\left\lfloor\frac{3^w}{q}\right\rfloor,\qquad
 C_{\rm rep}=64P_0+w^{64}.
\]
The period is
\[
 T=d_0(3vG+qJ_0+4Pq+3C_{\rm rep}+2P+8w^6+10);
\]
the paper writes this clock period \(\Gamma\) (\(T=\Gamma\) in the paper), and this file and the outputs of its programs keep \(T\).
An age is an integer in \([0,T)\), and all instructions read the old age. Use \(G\) blocks of \(2v\) attack Main cycles and \(v\) withdrawal Main cycles. Then use \(J_0,2P,2P\) consecutive \(q\)-cycle stretches for Shrink(0), Shrink(1), Shrink(2) respectively, with the active Shrink instruction in the last cycle of each stretch. The principal dates are
\[
 r_{\rm last}=(3vG-v)d_0,\quad s_0=3vGd_0,\quad
 s_1=s_0+qJ_0d_0,\quad s_c=s_1+4Pqd_0 .
\]
After \(s_c\), wait \(4w^6\) idle Main cycles; run the three \(C_{\rm rep}\)-cycle repetitions with \(P\)-cycle idle separators. Begin fine-tick verification at \(s_c+(4w^6+3C_{\rm rep}+2P)d_0\). The final reservation is \(4w^6+10\) Main cycles, with the ballot the last Main instruction. Each Main cycle retains its structural handles. The no-birth portions of the first and last verifier Main cycles provide the two separated plateaus. The one-ended \(U\) is [LISTINGS/U.json](LISTINGS/U.json). The rank-zero true literal is SEARCH, mask zero, threshold \(\lfloor m_h/2\rfloor=640{,}068{,}801{,}000\), and all other parameter words zero. External bit \(i\) is the old displayed majority for reference channel \(i\).

The inequalities imply \(3^w\le T\), \(T+2<2^{2w}\) and a strict Shrink(0) fraction above \(17/20\). To verify the fraction, the non-Shrink(0) Main cycles are at most \(22qP_0\) and \((3/2)^w>125q\) gives \(qJ_0>(374/3)qP_0\). For the upper bound, \(22qP_0<3^w\) and \((4/3)^w>4d_0\) give \(T<2^{2w}/2\). The directed-advance check uses \(P_0>50v\) and \(G>7P_0/v-1\); those imply both Appendix A.1 floor comparisons and \((G-6)v-D>P+10v+2\) with \(D=d+4(q+20)\). These comparisons use integer powers and bit lengths as in check-tuple.mjs.

## Helpers and width

Use \(D_0=2^{4w}\), \(H_n=D_0^{n+2}\), paint radius \(4H_n\) per axis and exponent \(\eta=1/256\).

| Parameter | Value |
|---|---:|
| \((d_s,D_s,M_s)\) | \((36,1000,1000000)\) |
| \((b_h,v_h,s_h)\) | \((1000100,1000100,4000101)\) |
| \((d_l,D_l,M_l)\) | \((2000214,64006880,64006880000)\) |
| \(m_h\) | \(1280137602001\) |
| \(\ell_0\) | \(1280137602005\) |
| \(n_0\) | \(1000000\) |
| \(D_{\rm lane}\) | \(1002373339998272611998\) |
| \(r_0=2D_{\rm lane}-1\) | \(2004746679996545223995\) |
| \(S_{\rm work}\) | \(6700010058831878201165039200817381376\) |

Allocate disjoint offsets in the exact order in [physical-rule.mjs](physical-rule.mjs), with data at zero, reference probes then replicas for each channel, then the \(s_h\) private receivers with wall probes, mode probes and all replicas for each, and one final spare. The data recurrence reads logical neighbors at displacement \(D_{\rm lane}\), with the source and target field offsets added accordingly. The code describes the whole product by projections. The chosen \(\ell_0\) exceeds \(\max(8192,2w+8)\) as well as \(m_h+4\). At rank \(j\) use \(\ell_j=2^j\ell_0\). For the separate fixed-rate family of the paper, the explicit choice for input \(n\) is \(\max(8192,2w+8,n+1)\) at radius one.

The cap multipliers are bounded by \(2^{w+6}\) from \(P=5P_0\), \(T<2^{2w}\) and \(m<P_0\). Thus \(H_n\) dominates \(2^{w+6}T^{n+1}\). The paper's upper paint bound follows from \(8^{n_0}\ge2048w\). The passing reader dimensions and all-window probability inequalities use \(x=\log_2(1/p)\ge8^{n_0}\ge2^{100}\ge100w\) and the finite reader cost in [COSTS.md](COSTS.md). The numerical recheck uses the prefactor bounds of [CONSTANTS-LEDGER.md](CONSTANTS-LEDGER.md) and exact exponent comparisons. Those prefactors are derived only in that ledger; the receiver job-time bound and \(S_{\rm work}\) come from the receiver listing and are proved in proofs/RECEIVER-AND-LAYOUT.md. The tuple is admissible relative to the ledger's prefactors and to the completeness of the stencil inventory of Appendix B of the paper. This is a certification of the parameter reservations and implemented finite rules under the paper's probability and organization estimates.

## Exact alphabet

With \(W_0=2^{1280137602005}\) and the above \(P_0,T,M\), set
\[
N_{\rm data}=1+T(16P_0)(5W_0)(1+5W_0)^{11}
       256\cdot44392\cdot10368\,(M+1)^2 W_0^{20}.
\]
Then the exact result is
\[
N=2N_{\rm data}\,2^{1280137602001(2000199+118\cdot4000101)}
     (6700010058831878201165039200817381376)^{59\cdot1280137602001\cdot4000101}.
\]
This supplies \(N\ge T+1\), \(N\ge2^{w+4}\) and the resulting \(2N^{2T}\) blocked alphabet and \(2N^{8r_0(2r_0+1)}\) doubled pair alphabet of the paper. The fields and finite rules are explicit. For these exponents, executing an exhaustive table expansion exceeds the host's BigInt and memory capacities. The programs use exact symbolic integer expressions and exact comparisons for the flagship setting.

Exact values at \(w=10^{10}\) (proofs/results/tuple-literals.txt, the output of proofs/tuple-literals.mjs): \(t=\operatorname{bitlength}(T-1)=15{,}849{,}625{,}176\) and \(J=25{,}849{,}625{,}405\); the paper's bound \(J\le3w+229\) stays as stated.

## Private word tape and wrapper (stored-sign rule)

The private word width is W = 2^36 bits at every rank. The private program is the
23,169-row ROM of proofs/private-program/subject/p.hex with the literal pool
literals.json; Table L of proofs/PRIVATE-PROGRAM.md gives every literal value. The
private body has L = 35 + 55 + 4W = 274,877,907,034 offsets; the public body has
J = len_T + w + 229 = 25,849,625,405 letters. A clean execution stops within
2(23169)(W+1)^2(J+L+1226) < 2^126 EVAL ticks, below w^64. The bundle half-width is
k = D = M_l + 10(b_h+5) + 2 = 64,016,881,052, and 4k < D_lane.

