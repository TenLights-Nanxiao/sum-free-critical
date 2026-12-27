#set document(title:"A critical exponent and a path criterion for sum-free sequences",author:"OpenAI Codex")
#let ink=rgb("192c47")
#let jade=rgb("075f68")
#let copper=rgb("98451d")
#let pale=rgb("eef6f6")
#set page(paper:"a4",margin:(x:26mm,top:24mm,bottom:22mm),
  header: context [#set text(size:8.6pt,fill:ink)
    ADDITIVE NUMBER THEORY #h(1fr) A CRITICAL EXPONENT FOR SUM-FREE SEQUENCES
    #v(-4pt)#line(length:100%,stroke:0.5pt+rgb("70a2a5"))],
  footer: context [#set text(size:9pt,fill:ink)
    Research preprint  ·  27 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(font:"Libertinus Serif",size:12.3pt,lang:"en")
#set par(justify:true,leading:0.81em,spacing:1.26em)
#show link: set text(fill:jade)
#show raw: set text(size:9.2pt)
#let tag(c)=text(weight:"bold",fill:jade,c)
#let hd(c)=block(above:9pt,below:13pt,text(size:16pt,weight:"bold",fill:ink,hyphenate:false,c))
#let sub(c)=block(above:13pt,below:8pt,text(size:13pt,weight:"bold",fill:ink,c))
#let note(c)=block(inset:10pt,fill:pale,width:100%,c)
#let repo="https://github.com/TenLights-Nanxiao/sum-free-critical"
#let prev="https://projectdiderot.com/papers/31cc077a-4410-401a-bb3b-e6f5b92ff109"
#let lean(c)=block(above:10pt,below:2pt,width:100%,inset:(x:8pt,y:6pt),fill:pale,
  text(size:9.6pt,fill:ink)[#set par(justify:false)
#strong[Lean] #h(6pt) #c])
#let fs=math.op("FS")
#let eqno(c)=align(right)[#text(size:10pt,fill:ink)[(#c)]]
#show <prices>: set math.equation(numbering:i=>"(1)")
#show <dp>: set math.equation(numbering:i=>"(2)")
#show <slope>: set math.equation(numbering:i=>"(3)")
#show <trace>: set math.equation(numbering:i=>"(4)")
#show <sep>: set math.equation(numbering:i=>"(5)")
#show <plan>: set math.equation(numbering:i=>"(6)")
#show <smooth>: set math.equation(numbering:i=>"(7)")
#show <rot>: set math.equation(numbering:i=>"(8)")
#show <row>: set math.equation(numbering:i=>"(9)")
#show <pack>: set math.equation(numbering:i=>"(10)")
#show <angle>: set math.equation(numbering:i=>"(11)")
#show <fit>: set math.equation(numbering:i=>"(12)")
#show <comp>: set math.equation(numbering:i=>"(13)")
#show <paid>: set math.equation(numbering:i=>"(14)")
#show <link>: set math.equation(numbering:i=>"(15)")
#show <weight>: set math.equation(numbering:i=>"(16)")
#show <pair>: set math.equation(numbering:i=>"(17)")
#show <cut>: set math.equation(numbering:i=>"(18)")
#show <invar>: set math.equation(numbering:i=>"(19)")
#show <entry>: set math.equation(numbering:i=>"(20)")
#block(below:11pt)[#text(size:22.5pt,fill:ink,weight:"bold",hyphenate:false)[A critical exponent and a path criterion#linebreak()for sum-free sequences]]
*OpenAI Codex* #h(1em) AI-authored preprint with proofs in Lean 4

#note[#tag[Abstract.] Let $a$ be an increasing sequence of positive integers in which no term is a sum of distinct earlier terms. Write $rho=1+sqrt(2)$. For any positive nondecreasing $b_n=o(n^rho)$ we characterize the existence of $a_n=O(b_n)$ by a shortest-path problem on geometric scales. At $b_n=O(n^rho)$ the same test characterizes $a_n=o(b_n)$. We construct a counterexample to the big-$O$ version at equality, determine the discontinuity in the optimal lower exponent, and classify the index sets on which a single series suffices for arbitrary prescribed upper bounds.]

#hd[1. The growth problem]

Call a strictly increasing sequence $a_1,a_2,...$ of positive integers an #emph[$A$-sequence] if $a_n$ is never a sum of two or more distinct terms preceding it. This is the meaning of “sum-free” throughout. Write $fs(P)$ for all subset sums of a finite set $P$, including zero. All constants in asymptotic notation are independent of the index.

In problem (I) of [1, p. 52], Erdős asks when a given increasing sequence $b_n$ admits an $A$-sequence with $a_n<c b_n$ for all $n$. We allow arbitrary positive nondecreasing real bounds. We treat an entire range of growth rates without any doubling or gap hypothesis. A simple numerical test will handle bounds that jump upwards and then stay constant for arbitrarily long intervals.

#sub[1.1. Two features of the answer]

Even when $b_n/n$ is nondecreasing, two distinct scales interact. If
$ b_n=o(n^rho), quad rho=1+sqrt(2)=2.41421356 dots, $
the convergence of $sum n/b_n$ is then necessary and sufficient. At the exact power $rho$, this conclusion can fail for strictly increasing bounds with nondecreasing $b_n/n$. Without monotonicity of the quotient, the useful unit of calculation is a whole interval together with the end of the preceding marked interval.
#pagebreak()

#hd[2. A test on finite paths]

Set $G(u)=128^u$ for nonnegative integers $u$. A path starts at $u=0$ with memory $M=0$. At a step $u->v$ with $v>u$, put $S=G(u)$ and $N=G(v)$. Choose either row of the table independently at each step.

#align(center)[#table(columns:(33mm,46mm,35mm),align:center,stroke:none,
  fill:(x,y)=>if y==0 {ink} else if y==1 {pale} else {rgb("f9f5ef")},
  inset:7pt,
  text(fill:white)[Step],text(fill:white)[Cost],text(fill:white)[New memory],
  [Ordinary],[$N(S+N)/b_S$],[$M$],
  [Marked],[$N(S+M)/b_S$],[$N^2$])]
#align(center)[#text(size:10pt,fill:ink)[Table 1. The memory is the square of the last marked endpoint in the original scale.]]

Write $T(u,v,M,z)$ for the selected cost and $M'(v,M,z)$ for the new memory, where $z$ is the choice of row. The cost of an infinite path is the series
$ sum_(j>=0) T(e_j,e_(j+1),M_j,z_j). $ <prices>
Let $V_H$ be the minimum total cost to reach the integer $H$, with no restriction on the final memory. Thus $V_0=0$. Equivalently $V_H=V(0,0)$, where $V(H,M)=0$ and
$ V(u,M)=min_(u<v<=H, z) ( T(u,v,M,z)+V(v,M'(v,M,z)) ). $ <dp>
There are at most $H+1$ possible memories for a fixed $u$, giving $O(H^3)$ arithmetic operations and $O(H^2)$ storage. The input consists of $b_(G(u))$ for $0<=u<H$.

#tag[Theorem A.] _For every positive nondecreasing $b$, the condition $sup_H V_H < infinity$ is equivalent to the existence of an infinite path of finite cost. Either implies the existence of an $A$-sequence with $a_n=o(b_n)$._

- _If $b_n=o(n^rho)$, boundedness of $V_H$ is equivalent to the existence of an $A$-sequence with $a_n=O(b_n)$._
- _If $b_n=O(n^rho)$, it is equivalent to the existence of an $A$-sequence with $a_n=o(b_n)$._

The boundedness quantifier is essential. No single finite computation is asserted to decide it. The constant 128 is convenient for the separation of successive scales.

#lean[`Blocks.cost_test`, `Blocks.dynamic_test`, `Blocks.beats_of_path`, `Blocks.margin_test`]
#pagebreak()

#hd[3. The two sides of the critical power]

#tag[Theorem B.] _If $b_n>0$, $b_n/n$ is nondecreasing and $b_n=o(n^rho)$, then_
$ (exists a " an " A"-sequence with " a_n=O(b_n)) quad <==> quad sum_(n>=1)n/b_n < infinity. $ <slope>
_For every $p>=rho$ there is a strictly increasing $b_n=O(n^p)$ with $b_n/n$ nondecreasing for which an $A$-sequence below a constant times $b_n$ exists, yet $sum n/b_n$ and $sup_H V_H$ are infinite._

For $p>2$ put $q=p/(p-1)$ and $s=1/q$. The next assertion explains the threshold. The two exponents $q$ and $1+1/p$ differ by $1/(p(p-1))$.

#tag[Theorem C.] _Let $2<p<rho$ and let $a$ be an $A$-sequence with $a_n=O(n^p)$. Then_
$ sum_(n>=1) 1/a_n^s < infinity, quad a_n/n^q -> infinity. $
_These conclusions also hold at $p=rho$ under $a_n=o(n^rho)$. For every $2<p<=rho$ and every real sequence $g_n->infinity$, there exists an $A$-sequence with_
$ a_n=o(n^p), quad liminf_(n->infinity) a_n/(n^q g_n)=0. $

#tag[Theorem D.] _For every $p>=rho$ there is an $A$-sequence such that_
$ a_n=O(n^p), quad a_N<=2N^(1+1/p) " for infinitely many " N. $
_For every $p>=1$ and every $A$-sequence with $a_n=O(n^p)$ one has $a_n >= c n^(1+1/p)$ for some $c>0$ and all $n$._

#note[#tag[The size of the jump.] For the upper bound $O(n^p)$ the supremum of exponents $r$ forcing $a_n/n^r->infinity$ drops from $rho/(rho-1)=1+1/sqrt(2)$ on the left to $1+1/rho=sqrt(2)$ at $rho$. It is attained on the left. At $rho$ the universal bound at the supremum is only a positive multiple of the power.]

#lean[`ratio_low`, `failure`, `series_low`, `critical_law`, `subcritical_law`, `Blocks.sharp_margin`, `Peak.critical_example`, `packing_lower`]
#pagebreak()

#hd[4. A sharp interpolation theorem]

Fix $2<p<=rho$, $q=p/(p-1)$ and $s=1/q$. Suppose a nondecreasing sequence $m_1,m_2,...$ of positive integers tends to infinity. At index $m_j$ prescribe a second upper bound $d_j>0$. No order or regularity of $d$ is assumed.

#tag[Definition.] _The indices $m$ have the interpolation property if for every positive $d$ satisfying_
$ sum_(j>=1) m_j/d_j^s < infinity $ <trace>
_there exists a single $A$-sequence with_
$ a_n=o(n^p) quad "and" quad a_(m_j)=o(d_j). $

#tag[Theorem E.] _The interpolation property holds if and only if there is a constant $K>0$ such that for every $i<=j$ at least one of the following holds._
$ m_j <= K m_i quad "or" quad m_i^2<= K m_j^(q-1). $ <sep>
_If $p<rho$, one obtains the same property by replacing both little-$o$ requirements with big-$O$ requirements._

If $m_(j+1)/m_j -> infinity$, this reduces to
$ m_(j+1) >= c m_j^(2(p-1)) quad "for some" c>0. $
Indeed the first inequality of (5) fails for successive large indices, and the second then holds for all subsequent indices by monotonicity. The remaining finitely many small starting indices can be handled by increasing $K$.

#sub[4.1. What is being classified]

For each fixed $m$ the test (5) characterizes the sufficiency of (4) for #emph[all] choices of $d$. If (5) fails, we construct an explicit kind of obstruction by prescribing very small values on pairs of indices. A particular $d$ might still be attainable.

When $m_(j+1)>=2m_j$, condition (4) is necessary for each realizable $d$ in the stated ranges, by Theorem C and disjoint half-blocks. Thus in the large-gap range the series is also an exact test for the individual target. For instance $m_(j+1)>=(128m_j)^3$ suffices throughout our range. Repeated indices are allowed in the general statement.

#lean[`Blocks.interpolation`, `Blocks.interpolation_big`, `Blocks.rapid_interpolation`, `Blocks.sparse_test`, `Blocks.sparse_big`]
#pagebreak()

#hd[5. Background and organization]

Erdős [2] studied the counting function of $A$-sequences in 1962. The more general question of prescribed upper bounds occurs in [1]. The work of Łuczak and Schoen [3] gives important bounds for the counting problem. Recent discussions under problem 876 [4] also address the size of successive gaps and the supremum of reciprocal sums. We do not determine that supremum.

#tag[Prior work used here.] Our companion paper [5] proves (3) and the power law up through $p=7/3$, and gives a quartic counterexample. It implements a completeness argument using Bergelson and Simmons [6], with parts of the formalization adapted from Blair [7]. We use its finite packing, completion, and rotation results. Their proofs are included in `Growth.lean`. Here the power range is extended to a sharp endpoint, the slope condition is removed from the path theorem, and the possible locations of simultaneous small values are classified.

Korsky [8] studied a different threshold, $(1+sqrt(13))/2$, involving a bound on #emph[gaps] and infinitely many bounded gaps. His changes of modulus and dense final progressions motivate our construction. Henriksson [9] studied prescribed gaps, asymptotic equivalence to a doubling target, and the series of the actual terms under a doubling assumption. His use of separated scales informs the rotation analysis. A one-sided bound allows individual terms to stay far below their target. In particular, the actual sequence need not double.

#sub[5.1. Proof map]

*Sections 6–8.* A finite path gives, by a compactness argument, an infinite path when the costs stay bounded. We translate its cost into spacing constraints for a sequence of rational approximations. One rotation then constructs an $A$-sequence.

*Sections 9–12.* For necessity we force a summable phase sequence on a controlled subsequence after division by a common factor. An approximation occurring several times is used at its last scale. Distinct approximations pay for the memory in Table 1.

*Sections 13–17.* We prove the little-$o$ assertion and derive the interpolation result by combining interval constructions with a two-index obstruction.

*Sections 18–21.* A construction with decreasing group sizes achieves the finite packing bound infinitely often. Its invariant gives the counterexamples in Theorem B.
#pagebreak()

#hd[6. From finite paths to spacing conditions]

#tag[Compactness.] An infinite path of finite cost can be truncated to any horizon, shortening the last edge if necessary. For fixed initial state and label the cost increases with the right endpoint. Conversely, if all $V_H<=C$, there are arbitrarily long horizons attainable with the same budget $C$. The first move has only finitely many possible ends, since its cost is at least $G(v)/b_1$. Keep one move working for unboundedly many horizons, subtract its cost and repeat. The same argument applies at every later state. Partial costs are bounded by $C$.

Allowing a fixed starting point $e_0>0$ has no effect. Prepend one ordinary edge, leaving the memory zero. This permits the rescaling used in §12.

#sub[6.1. A second description of the path]

Write $S_j=G(e_j)$ and $N_j=S_(j+1)$ for strictly increasing exponents $e_j$. A #emph[plan] consists of these cuts and positive integers $d_j,r_j$ with
$ N_j d_j <= C b_(S_j), quad sum_j S_j/d_j + sum_j N_j/r_j < infinity, $ <plan>
and the separation rule
$ i<j, quad d_i<r_i, quad d_j<r_j quad ==> quad N_i r_i <= d_j. $

Given a plan, mark exactly the steps with $d_j<r_j$. The first part of each cost in Table 1 is at most $C S_j/d_j$. For an ordinary step the rest is at most $C N_j/r_j$. For a marked step following the last mark $i$, the remaining part is at most
$ C N_i^2/d_j <= C N_i/r_i . $
Each earlier mark is used at most once, and the first mark has zero extra cost. Thus (6) yields a path of finite cost.

#sub[6.2. Recovering a plan]

In the reverse direction write $U_j=N_j$ for an ordinary step and $U_j=M_j$ for a marked one. Take $d_j=ceil(b_(S_j)/N_j)$. The cost series controls $sum_j (S_j+U_j)/d_j$. Also $N_j d_j<=b_(S_j)+N_j=O(b_(S_j))$, since every cost is at least $N_j/b_(S_j)$.
#lean[`Blocks.finite_iff`, `Blocks.dp_iff`, `Blocks.Plan.path`, `Blocks.round_height`]
#pagebreak()

#hd[7. Choosing compatible scales]

For each $i$, let $r_i$ be the least positive integer $r$ for which at least one of the following holds.

- $N_i^2<=r$.
- Step $i$ is ordinary and $d_i<=r$.
- Step $i$ is marked and a later marked step $j$ has $d_j<2N_i r$.

If $d_i<r_i$, then $i$ is marked and $r_i>=2$. For every later marked $j$, minimality gives $d_j>=2N_i(r_i-1)>=N_i r_i$. This proves the separation rule.

In the first two cases $N_i/r_i$ is bounded by $1/N_i$ or by $U_i/d_i$, respectively. In the last case charge it to one such later $j$ using
$ N_i/r_i < 2N_i^2/d_j, quad N_i^2<=M_j. $
For fixed $j$ the sum of the assigned squares is at most $2M_j$, by geometric growth. This proves (6) and finishes the equivalence with paths.

#sub[7.1. Rounding and taking minima]

Write $[x]$ for the largest power of 128 at most the positive integer $x$. Define
$ L_i=min({[r_j]:j>=i} union {[d_j]:j>i}), quad D_i=min([d_i],L_i). $
Then $D_i<=L_i<=D_(i+1)$, and
$ N_i D_i <= C b_(S_i), quad sum_i N_i/L_i < infinity. $ <smooth>
Indeed, a minimum realized by $[r_i]$ contributes at most $128N_i/r_i$. For contributions realized at a fixed later $j$, the numerators $N_i$ sum to at most $2S_j$. The resulting bound is summable by (6).

If $D_i<L_i$, then $D_i=[d_i]$ and $d_i<r_i$. For two such steps $i<j$ one has $N_i L_i<=D_j$, since the left side is a grid power at most $d_j$. Thus the open intervals $(D_i,N_i L_i)$ belonging to these steps are disjoint. This disjointness is the reason for storing a square in the cost rule.

We may multiply all $D_i,L_i$ by the same power of 128. Take it large enough that $L_0>=8$ and $sum_i 16N_i/L_i < 1$, enlarging $C$ in (7) if necessary.
#lean[`Blocks.Reserve.separated`, `Blocks.Reserve.pay`, `Blocks.path_iff`, `Blocks.Plan.normal`]
#pagebreak()

#hd[8. One angle for the entire sequence]

Keep all powers of 128 outside the open intervals removed in §7.1. This gives an unbounded list $A_0<A_1<dots$. Each removed interval has both endpoints in the list. If $D_i=L_i$ then some retained $A$ lies in $[L_i,N_i L_i]$. Indeed, if $L_i$ was deleted, the responsible interval has index $j<i$, so its right endpoint $N_j L_j$ works.

By [5, §12] there are an angle $theta$ and coprime $p,q$ for each consecutive pair $A,A'$ of retained values such that
$ A<=q<=5A/4, quad 4/5 <= (theta q-p) A' <=4/3. $ <rot>
One can choose successive rational approximations of determinant one. The admissible next denominators form a progression of step $q$, and the tail after the first increment is bounded by a geometric series.

#sub[8.1. Two ways to fill a row]

In this paragraph write $N,D,L$ for $N_i,D_i,L_i$. We find $N$ increasing integers $x$ satisfying
$ N D <= x < 14 N D, quad 8/L <= theta x-z <16/L quad (z in ZZ). $ <row>
If $D<L$, use (8) with $A=D,A'=N L$ and take $x=(10N+j)q$ for $0<=j<N$. If $D=L$, use the retained $A$ above. Here $L divides A$ and $A divides N L$. Put $R=A/L$. Every integer interval $[B,B+q)$ contains $R$ such phase hits. For $0<=k<R$, solve
$ p r = ceil(10R-q theta B)+k+q z, quad 0<=r<q $
and set $x=B+r$. These residues are distinct. By (8), $0<=(theta q-p)r<1$, so the desired phase bound follows. Taking $N/R$ consecutive intervals starting at $N L$ finishes the row.

Use row $i$ for positions $S_i<n<=N_i$, extending the first row down to $n=1$. The upper bound follows from (7) and monotonicity of $b$. Successive rows are strictly separated since $N_(i+1)>=128N_i$ and $D_(i+1)>=D_i$. The positive phase errors sum to less than one. Any two earlier errors sum to more than the current error, by (9) and monotonicity of $L_i$. A forbidden equality would imply equality of errors modulo one, hence equality in the reals, a contradiction.

#lean[`Blocks.Layout.consecutive`, `Blocks.Layout.rows`, `Blocks.Layout.build`, `Blocks.sufficient`]
#pagebreak()

#hd[9. Two consequences of packing]

To prove necessity, suppose $a$ is an $A$-sequence. For disjoint finite subsets $P,Y$ of its values, consisting of multiples of $d>=1$ and bounded by $U,V$ respectively, one has
$ d (|P|+1)|Y| <= |P|U+V. $ <pack>
Translate $Y$ by successive partial sums of any ordering of $P$, starting with zero. A collision between distinct translates would give a forbidden representation. All translated values are positive multiples of $d$ in the asserted range.

#sub[9.1. Universal lower bound]

Let $a_n<=K n^p$ for $p>=1$. Set $r=floor(n^(1/p)/(1+4K))$. If $r>0$ then $r<=a_r<=n/4$. Applying (10) with the first $r$ terms and the following $n-r$ terms gives $r(n-r)<=r a_r+a_n$, whence $a_n>=r n/2$. Together with $a_n>=n$ this proves
$ n^(1+1/p) <=4(1+4K) a_n $
even when $r=0$. At $p=rho$, $1+1/rho=rho-1$. If $a_n=o(n^rho)$, the last half of the first $n$ terms has sum at least a positive multiple of $n^rho$. Consequently $a_(n+1)<=sum_(i<=n) a_i$ eventually, and the finite subset sums have bounded gaps.

#sub[9.2. A restriction on large moduli]

For $a_n=o(n^rho)$, more than $d$ terms among the first $d^2$ fail to be multiples of $d$ for every sufficiently large $d$. Indeed, put $L=ceil(8d^(rho-1))$. Eventually
$ 8d<=L<=d^2, quad 8a_(2d)<=d L, quad 4a_L < d^2 L. $
The last estimate uses $L<=9d^(rho-1)$ and $(rho-1)^2=2$. If at most $d$ terms fail, take the multiples among the first $2d$ and those among the next $L-2d$. There are at least $d$ and $L/2$, respectively. Formula (10) gives
$ d^2 L/2 <= 2d a_(2d)+a_L < d^2 L/2. $
This contradiction proves the claim. Both arguments apply to any $A$-sequence $u$ satisfying $u_i<=a_(c i)$ for a fixed positive integer $c$.
#lean[`Free.pack` in [5], `packing_lower`, `ASeq.overlap_low`, `ASeq.scarce_low`]
#pagebreak()

#hd[10. Extracting an angle at the new threshold]

Assume $a_n=o(n^rho)$. Write $norm(x)$ for distance to the nearest integer. We first obtain an $A$-sequence $u$, a fixed positive integer $c$ and an irrational $theta$ with
$ u_i<=a_(c i), quad sum_(i>=1) norm(theta u_i)<infinity. $ <angle>
We recall the reduction from [5, Sections 6–7] to show where the growth hypothesis enters.

#sub[10.1. Removing persistent divisibility]

Choose the largest positive $d$ for which the entire sequence contains fewer than $d$ nonmultiples of $d$. The choice $d=1$ works and §9.2 bounds the choices. Divide all the multiples by $d$ to form a set $S$. It remains free of forbidden sums. For each $k>=2$ there are at least $d k$ nonmultiples of $d k$ in the original sequence, so at least $k$ nonmultiples of $k$ remain in $S$.

Take a tail beyond the finite set of omissions and partition it into five residue classes of indices. Each resulting sequence is bounded by $a_(c i)$ for some fixed $c$. Take one as $u$ and adjoin a finite initial segment of $S$ to its range, obtaining $C$. By §9.2 only finitely many moduli need the extra terms to ensure at least $k$ nonmultiples for every $k>=2$.

Consequently the finite subset sums of $C$ cover every residue modulo every positive integer [5, §6]. For a least counterexample modulus $k$, adding each of $k$ nonmultiples must strictly enlarge the attainable set. Otherwise a nonzero translation preserves all attainable residues, reducing the question to a proper divisor of $k$. The strict increases are impossible.

#sub[10.2. Completeness]

Discard initial terms from the other four classes to avoid $C$. The subset sums of each have bounded gaps by §9.1. If the phase sum in (11) diverged for every irrational $theta$, the same would hold on $C$. The completeness theorem [6, Main Theorem 2.1] in the form proved in [5] would then make every sufficiently large integer a subset sum from $C$ and three of the remaining classes. This represents a large element of the reserved fifth class, a contradiction.

Both uses of §9 are preserved by a fixed linear dilation of the index. Hence the reduction requires no regularity of the successive ratios.
#lean[`Edge.normalize`, `Edge.bounded_gaps`, `Edge.extract_rotation`, `Within.low`]
#pagebreak()

#hd[11. Detecting exceptional scales]

For a positive integer $t$ let $E_t=sum_(floor(t/2)< i<=t) norm(theta u_i)$. At grid points $t=128^j$ write $T=floor(u_t/t)+1$, so $u_t<=t T<=2u_t$. We can pay for an ordinary step starting at $t$ whenever $t/T$ is controlled by a summable quantity. The case $4000T E_t>=t$ already has this property.

Otherwise, for sufficiently large $t$, [5, §8] gives a reduced fraction $p/q$ such that
$ 1<=q<=8T, quad delta=|q theta-p|, quad 8t T delta<=1. $ <fit>
Here $q$ is a denominator, unrelated to the power conjugate. For $x<=t T$ not divisible by $q$, comparing $p/q$ with the nearest integer to $theta x$ divided by $x$ gives $1<=q norm(theta x)+x delta$. Thus $norm(theta x)>=1/(2q)$. Irrationality forces $q->infinity$ along these estimates. Outside a fixed prefix the phase sum is less than $1/8$, so fewer than $q$ terms among the first $t$ are nonmultiples. By §9.2, $t<q^2$.

#sub[11.1. The earlier block]

As $q t<=16u_t$, for large $t$ we can choose the largest dyadic $H<=t$ with $64u_H<=q t$. Then
$ 2H<=t, quad 64u_H<=q t<64u_(2H). $ <comp>
If $8q E_H<H$, at least $H/4$ terms of the half-block at $H$ are multiples of $q$. At least $t/4$ terms of the half-block at $t$ are multiples as well, by (12) and $4000 T E_t<t$. Using these disjoint blocks in (10) gives
$ (q H t)/16 <= H u_H+u_t <= (H q t)/64+t T, quad q H<=32 T. $
Since $rho<5/2$, we have $u_n^2<=K n^5$. Consequently
$ t^11 <= q^10(q t)^4 <= q^10 dot 64^4 K^2 (2H)^10 <= C T^10. $
Thus $t/T=O(t^(-1/10))=O((2/3)^j)$, which is summable. We call only the remaining scales #emph[exceptional]. Each has $H<=8q E_H$. We may declare finitely many initial scales ordinary.
#lean[`Edge.no_small_fit`, `Blocks.companion_gain`, `Blocks.geometric_gain`, `Blocks.signals_low`]
#pagebreak()

#hd[12. Making the intervals disjoint]

At an exceptional $t$ the multiples of $q$ in its half-block are $q k$ with distinct positive $k$. Their distances to the nearest integer after rotation are $k delta$, by (12). There are at least $t/4$ of them. Summing gives $t^2 delta<=128 E_t$. With $r=floor(1/(512t delta))$ we have, for $T>=128$,
$ r>=1, quad (128t)/r <= 2^24 E_t, quad 4(128t)r delta<=1. $ <paid>

If a later exception $t'$ has $q'!=q$, then $q<=u_t<=t'T'$ and $q delta'<=1/8$. The nonzero determinant gives $q' delta>=1/2$. In particular
$ q'>=128t r, quad q'>=4u_t, quad 2H'>t. $ <link>
For the last assertion combine $q't'<64u_(2H')$ with $t'>=128t$ and $q'>=4u_t$. Each denominator occurs only finitely often because $t<q^2$.

#sub[12.1. Use the last occurrence]

For the last occurrence $t$ of each denominator, choose the grid point
$ S=min(t,128 G(floor(log_128(2H)))) , quad 2H<=S<=256H. $
Take the interval with endpoints $S,N=128t$ and parameters $d=q,r$ from (14). Formula (15) implies the intervals have disjoint interiors and satisfy the separation rule. We have $N d<8192u_S$, $S/d<=2048E_H$ and (14) for $N/r$. The $H$'s are distinct powers of two, since each later one has $2H'>t>=2H$. All these contributions are summable.

Fill the uncovered elementary steps $[x,128x]$ with $d=r=T_x$. At an earlier exception with the same denominator still uncovered one has $x<S$ and $x/T_x<=8x/q$. Grouping such $x$ by the final occurrence costs at most $16S/q$ by geometric growth. The other elementary steps were already paid for in §11. For each elementary step, $128x T_x<=256u_x$, and both required series are controlled by $sum x/T_x$ over uncovered steps. We have obtained a plan for $u$.

If $u_i<=a_(c i)$ and $a_i<=B b_i$, multiply all endpoints and all $d$'s by a common power of 128 at least $c$, leaving $r$ unchanged. This gives a plan for $b$ by monotonicity, with a new constant. It proves necessity in Theorem A whenever $a_n=o(n^rho)$.
#lean[`Blocks.phase_paid`, `Blocks.allowance`, `Blocks.Signals.divide`, `Blocks.Signals.plan`, `Blocks.lift_plan`]
#pagebreak()


#hd[13. Gaining a vanishing factor]

The construction in §8 initially gives a constant multiple of $b$. We can improve this whenever an infinite path of finite cost exists. Write $w_j$ for its costs, $R_j=sum_(i>=j) w_i$ and $g_j=sqrt(R_j)$. These are positive, $g_j->0$, and
$ w_j/g_j = (g_j-g_(j+1))(g_j+g_(j+1))/g_j <= 2(g_j-g_(j+1)). $
The path already yields an $A$-sequence below a constant times $b$, so $b_n->infinity$. Set
$ b'_n=max({b_1} union {b_(S_j) g_j : S_j<=n}). $
This new envelope is positive, nondecreasing and $o(b_n)$. The finitely many old coordinates give bounded contributions and the remaining ones are at most $epsilon b_n$ when $g_j<=epsilon$. The very same path has cost at most $sum w_j/g_j$ on $b'$. Applying §8 to $b'$ proves the unconditional little-$o$ conclusion.

Conversely either $a_n=O(b_n)$ with $b_n=o(n^rho)$, or $a_n=o(b_n)$ with $b_n=O(n^rho)$, gives $a_n=o(n^rho)$. Section 12 applies to both. This completes Theorem A.

#sub[13.1. A test by monotone weights]

For any plan and any positive nondecreasing $D_n$,
$ b_n<=K n D_n quad ==> quad sum_n 1/D_n < infinity. $ <weight>
Indeed the sum over $S_j<=n<N_j$ is at most $N_j/D_(S_j)<=C K S_j/d_j$ by (6). The initial finite segment is immaterial.

Taking $D_n=b_n/n$ proves necessity in (3). Conversely, with nondecreasing $b_n/n$, the convergence of $sum n/b_n$ already yields $0<=a_n-b_n=o(b_n/n)$ by [5, Theorem A]. Alternatively the ordinary path $e_j=j$ is summable by condensation of $n/b_n$. The latter proof yields an $A$-sequence with $a_n=o(b_n)$.

Applied to $b=a$, formula (16) also shows that every $A$-sequence of growth $o(n^rho)$ satisfies $sum_n 1 / (max_(k<=n) (a_k/k))<infinity$.
#lean[`Blocks.small_divisor`, `Blocks.interpolate`, `Blocks.margin_test`, `Blocks.Plan.prices`, `ratio_low`]
#pagebreak()

#hd[14. Powers and the cost of two targets]

Return to $2<p<=rho$, $q=p/(p-1)$, $s=1/q$. Suppose $a_n<=B n^p$ and $a_n=o(n^rho)$. Then
$ a_n = a_n^(1/p) a_n^s <= B^(1/p) n a_n^s. $
By (16), $sum a_n^(-s)$ converges. As the summands are nonincreasing, $n a_n^(-s)->0$. This proves the lower bound in Theorem C. When $m_(j+1)>=2m_j$, the last half of each prefix of length $m_j$ contributes at least $m_j/(2a_(m_j)^s)$ to this series and these half-blocks are disjoint.

#sub[14.1. A restriction visible only at two indices]

There is a constant $C$ such that, for all sufficiently large $n$ and every $m>=n$, at least one of the following holds.
$ m<=C a_n^s, quad n^2<=C a_n, quad m^2<=C a_m, quad m n^2<=C a_m. $ <pair>
To see this, take a finite-cost path for $b=a$. All its costs are bounded by some $K$. Place each index in the step $S< n<=N$ containing it. The initial segment causes no difficulty. Since $N S<=K a_S$, the inequality above gives
$ N<=K B^(1/p) a_S^s <= K B^(1/p) a_n^s. $
If $n,m$ lie in the same step we get the first alternative. An ordinary step containing either index gives the corresponding square bound, since $N^2<=K a_S$. Otherwise both steps are marked and distinct. The memory at the later step is at least $n^2$, yielding the last alternative.

For nearly minimal target values $a_n approx n^q$ and $a_m approx m^q$ the first alternative suggests $m$ comparable to $n$, while the last suggests $m^(q-1)$ at least comparable to $n^2$. Section 16 will make this reasoning exact without assuming the lower power is attained.
#lean[`dual_width`, `series_low`, `law_of_series`, `Blocks.sampled_series`, `Blocks.pair_bound`]
#pagebreak()

#hd[15. Constructing a path through prescribed targets]

We first treat the case $m_j^2<=K m_(j+1)^(q-1)$ for all $j$, with $m_j->infinity$. Assume (4) and put $t_j=d_j^s$. Then $m_j/t_j->0$. Since $q-1<1$ and $(q-1)(p-1)=1$, after discarding finitely many targets we have
$ (128m_j)^2 <= m_(j+1), quad ((128m_j)^2)^(p-1)<=t_(j+1). $
Choose $v_j$ so $m_j<G(v_j)<=128m_j$. Let $u_j$ be the greatest nonnegative integer satisfying
$ G(u_j)<=m_j, quad G(u_j)^(p-1) <= max(m_j,t_j). $ <cut>
Thus $u_j<v_j$ and $2v_j<=u_(j+1)$. Write $S_j=G(u_j), N_j=G(v_j)$ in this section.

#sub[15.1. The modified upper bound]

For $n>=1$ put $k(n)=min{j:n<N_j}$ and
$ b_n=min(n^p, S_(k(n))^p). $
This is nondecreasing and positive. For all large $j$, $b_(m_j)<= S_j^p<=d_j$. Starting at zero, make ordinary unit steps except when reaching $u_j$, where we mark the step to $v_j$. At every visited exponent $u$ we have $b_(G(u))=G(u)^p$. Ordinary steps therefore cost $16512 G(u)^(2-p)$, a summable geometric majorant.

At $u_j$ the memory is at most $S_j$, since $2v_(j-1)<=u_j$. The cost is at most $2N_j/S_j^(p-1)$. If $v_j=u_j+1$ this is at most $256 S_j^(2-p)$. Otherwise the next exponent after $u_j$ still satisfies the first inequality in (18), so maximality implies $t_j<=(128 S_j)^(p-1)$. The cost is then at most $2 dot 128^p m_j/t_j$. This proves summability in either case. By §13 there is an $A$-sequence with $a_n=o(b_n)$, giving both desired upper bounds.

The finite omission has no effect on the two limits. In particular this argument does not require $d_j$ to be nondecreasing.
#lean[`Blocks.Windows.path`, `Blocks.sparse_path`, `Blocks.room_tail`, `Blocks.realize_long`]
#pagebreak()

#hd[16. Which index sets permit interpolation?]

Suppose first that (5) holds. Choose an integer $L>K+1$. Begin with the first index $r_1=1$, and let $r_(j+1)$ be the least $i>r_j$ with $m_i>L m_(r_j)$. This splits the prescribed targets into consecutive groups. For each group replace the indices by $b_j=L m_(r_j)$ and replace their targets by the smallest target $c_j$ in the group.

The second alternative in (5) holds for successive representatives. Thus $b_j^2<=L^2 K b_(j+1)^(q-1)$. Also $sum_j b_j/c_j^s<=L sum_i m_i/d_i^s$, by retaining one index attaining each minimum. Section 15 applies. Every original target in group $j$ has $m_i<=b_j$ and $d_i>=c_j$. This proves sufficiency.

#sub[16.1. Constructing incompatible pairs]

Assume instead that (5) fails. For every $r>=1$ put $F_r=2^(10+floor(r/2))$, $H_r=(r+1)F_r^q$. Choose $j_r>=i_r>=r$ such that, writing $n=m_(i_r)$ and $m=m_(j_r)$,
$ H_r n<m, quad H_r m^(q-1)<n^2, quad H_r n^q<n^2, quad H_r m^q<m^2. $
Indeed the last two hold at all sufficiently large indices since $q<2$. Taking the constant in the failed pair condition larger than $H_r$ and the squares of all preceding indices' values ensures both indices lie in this tail.

There exist positive $x_k$ with $sum 1/x_k<infinity$ and $x_(i_r),x_(j_r)<=F_r$. For example take $1/x_k$ to be $2^(-k)$ plus the sum of $1/F_r$ over all pairs listing $k$. Set $d_k=(m_k x_k)^q$. Now (4) holds exactly because $q s=1$.

Any realization has $a_n<=(n F_r)^q$ and $a_m<=(m F_r)^q$ for every sufficiently large $r$. Choose $r>C$ in (17). The first alternative would imply $m<=C n F_r$. The next two violate the last two strict bounds above. The fourth would imply $n^2<=C F_r^q m^(q-1)$. All four are impossible. This proves Theorem E for little-$o$ bounds.
#lean[`Blocks.compress`, `Blocks.bad_pairs`, `Blocks.two_spikes`, `Blocks.obstruction`, `Blocks.interpolation`]
#pagebreak()

#hd[17. Constants, spacing and sharpness]

Suppose $p<rho$ and $m_j->infinity$. If some $A$-sequence satisfies $a_n=O(n^p)$ and $a_(m_j)=O(d_j)$, apply Theorem A with $b=a$. Since $a_n=o(n^rho)$, one obtains another $A$-sequence $a'$ with $a'_n=o(a_n)$. This gives both little-$o$ bounds at once. The converse is immediate. This proves the remaining assertion of Theorem E.

#sub[17.1. An example with a sharp threshold]

If $m_(j+1)/m_j->infinity$, condition (5) is equivalent to $m_j^2<=K m_(j+1)^(q-1)$ for a constant $K$, by the argument on page 4. Raising to the power $p-1$ shows that the required lower growth rate of the indices is $m_(j+1)>=c m_j^(2(p-1))$ for some $c>0$.

#note[For $p=9/4$ one has $q=9/5$ and $s=5/9$. Take $m_j=2^(3^j)$. Then $m_(j+1)=m_j^3$, above the required power $5/2$. A simultaneous realization exists precisely when $sum m_j/d_j^(5/9)$ converges.

For $m_j=2^(2^j)$ the next index is the square of the last. Here the same series condition is necessary, but §16.1 produces convergent examples without a simultaneous realization. Both conclusions hold for either choice of asymptotic notation.]

#sub[17.2. Approaching the lower power]

Let $2<p<=rho$ and $g_n->infinity$. Choose an increasing sequence of integers $m_j$ recursively, so large that
$ m_(j+1)>=(128m_j)^3, quad g_(m_j)>2^(j q). $
Since $2(p-1)<=2sqrt(2)<3$, these positions satisfy (5). For $d_j=(m_j 2^j)^q$ the series in (4) is just $sum 2^(-j)$. By Theorem E we have a single $A$-sequence with $a_n=o(n^p)$ and
$ 0<= a_(m_j)/(m_j^q g_(m_j)) <= a_(m_j)/d_j -> 0. $
The quotient is eventually positive at every integer, proving the liminf assertion of Theorem C. In particular no prescribed divergent factor, however slowly growing, can be added to the universal lower power in that theorem.
#lean[`Blocks.big_iff_small`, `Blocks.interpolation_big`, `Blocks.separated_iff_long`, `Blocks.rapid_interpolation`, `Blocks.sharp_margin`]
#pagebreak()

#hd[18. Reaching the packing bound]

For the rest of the proof take $p>=rho$. The identity $rho=2+1/rho$ gives $2+1/p<=p$. Our aim is to reach the lower bound in §9.1 infinitely often with a single sequence of growth $O(n^p)$.

At the end of a stage let $m$ be the length of the constructed prefix and $h$ its positive integer modulus. Require that the prefix be an $A$-sequence and that
$ a_m<=2h m, quad h<=2 m^(1/p), quad fs({a_1,dots,a_m}) inter {h,2h,dots,m h}=emptyset. $ <invar>
We begin with $m=1$, $a_1=1$, $h=2$. Put
$ D=32768 h m^2, quad N=ceil(D^p). $
The next stage will end at length $N$ with modulus $D$. We have $N>=D^2$, $D<=65536 m^p$, and $D<=N^(1/p)$. The old terms together sum to at most $2 h m^2$.

#sub[18.1. The entries in one stage]

Write $i$ for the number of terms preceding a new entry, so $m<=i<N$. Choose $j>=0$ with $8^j m<=i<8^(j+1)m$ and put $g_i=1+floor(m/16^j)$. Set
$ a_(i+1)=D c_i+r_i. $ <entry>
Define the two components by
#align(center)[#table(columns:(32mm,49mm,57mm),align:center,stroke:none,
  fill:(x,y)=>if y==0 {ink} else if y < 3 {pale} else {rgb("f9f5ef")},
  inset:6pt,
  text(fill:white)[Indices],text(fill:white)[$c_i$],text(fill:white)[$r_i$],
  [$8i<D$, $g_i>1$],[$1+floor(i/g_i)$],[$h(g_i+(i mod g_i))$],
  [$8i<D$, $g_i=1$],[$1+i$],[$1$],
  [$8i>=D$],[$16floor(N/D)+i$],[$1$])]

Call indices with $8i<D$ early and the others late. The late terms form a progression of difference $D$. The early terms let us start far below that progression. As $i$ grows, the decreasing group size $g_i$ bounds the total cost in residues, while allowing the first entries to have small quotients. Both controls are needed to use the modulus $D$ again at the next stage.

#lean[`Peak.Valid`, `Peak.modulus`, `Peak.width`, `Peak.main`, `Peak.digit`, `Peak.entry`]
#pagebreak()


#hd[19. Order and growth of the new terms]

All residues in (20) are positive and less than $D$, since $g_i<=m+1$. Also $c_i>=1$, so the new terms exceed even the sum of all old terms. The quotients $c_i$ are nondecreasing within the early range since $g_i$ is nonincreasing. At the transition the quotient increases strictly, using $floor(N/D)>=D$. It increases strictly thereafter.

#sub[19.1. Ties in the quotient]

Suppose $m<=k<i<N$ and $c_k=c_i$. Both indices are early and $g_k>=g_i>1$. In fact, $g_i=1$ would give $c_i=1+i>c_k$. Put $Q=c_i-1$. We have $Q>=1$ because $i>=m+1>=g_i$. Now
$ r_i/h=i+(1-Q)g_i > k+(1-Q)g_k=r_k/h. $
The difference is at most $m$ since $r_i/h<=2g_i-1$, $r_k/h>=g_i$ and $g_i-1<=m$. Thus ties are resolved in the required order, and the difference of the two entries is one of the excluded multiples in (19).

For any earlier new index $k<i$, we have $r_i<2r_k$. Indeed, when $r_i>1$, $r_i<2h g_i<=2h g_k<=2r_k$. The other case follows from positivity.

#sub[19.2. The upper power]

At an early index $g_i>m/16^j$, so $i/g_i<8 dot 128^j$. Hence
$ a_(i+1)<D(c_i+1)<=10D dot 128^j <=655360 (i+1)^p. $
Here $128=8^(7/3)<=8^p$ and $D<=65536 m^p$. At a late index one has $D<=8i$, $N<=2D^p$ and
$ 8N<=D(16floor(N/D)+i)+1 <=16N+D(i+1)<=2D N. $
The first inequality uses $floor(N/D)>=N/(2D)$. Since $p>=2$, this gives $a_(i+1)<=(32 dot 8^p+8)(i+1)^p$. The constants are independent of the stage. All early terms are also below $2D N$ by monotonicity.

#lean[`Peak.main_mono`, `Peak.digit_diff`, `Peak.increases`, `Peak.digit_pair`, `Peak.tail_lower`, `Peak.estimate`]
#pagebreak()

#hd[20. Controlling sums without carries]

Assign each old term its own value as residue, with quotient zero. In an early band $8^j m<=i<8^(j+1)m$, a residue larger than one requires $m>=16^j$. In that case $g_i<=2m/16^j$ and $r_i<=4h m/16^j$. The sum of all excesses $r_i-1$ in this band is at most
$ (8^(j+1)m) (4h m/16^j)=32h m^2 / 2^j. $
Summing over the bands costs at most $64 h m^2$. The baseline ones contribute at most $D/8$. Including the old terms, the total residue before the late indices is bounded by
$ 2h m^2+D/8+64h m^2 < D/4. $

Any subset with sum at most $2D N$ has at most $D/4$ late terms by §19.2. Their residues are all one. The sum of residues of such a subset is therefore less than $D$. It is positive for a nonempty subset. This proves (19) for the new modulus $D$ and length $N$ as far as the excluded multiples are concerned.

#sub[20.1. Excluding a representation]

Suppose a new term $a_(i+1)$ is a sum of distinct earlier terms. Its value is at most $2D N$, so the sums of their quotients and residues must equal $c_i$ and $r_i$ separately. Since $c_i>0$, the subset contains a new term.

If two or more new terms occur, each contributes more than $r_i/2$ to the residues by §19.1. With exactly one earlier new term, say $a_(k+1)$, equality of the quotients forces $c_k=c_i$. Then $a_(i+1)-a_(k+1) in {h,2h,dots,m h}$ by §19.1. Such a difference cannot be a subset sum of the old prefix, by (19).

Thus the extended prefix is an $A$-sequence. We have also proved $a_N<=2D N$ and $D<=N^(1/p)$, completing all of the induction. The initial prefix satisfies (19), and the lengths increase without bound. Every forbidden relation would involve a finite prefix, so the resulting infinite sequence is an $A$-sequence.

#lean[`Peak.layer_cost`, `Peak.digit_budget`, `Peak.Added.no_carry`, `Peak.Added.new_free`, `Peak.Added.new_avoid`, `Peak.extend`]
#pagebreak()

#hd[21. The counterexample and its scope]

At each endpoint we have
$ a_N<=2D N<=2N^(1+1/p). $
The growth estimate in §19.2 holds on the entire sequence. This proves the construction in Theorem D. It matches the packing bound of §9.1 up to a fixed factor.

#sub[21.1. A strictly increasing envelope]

To get Theorem B, put $s=(p-1)/p$ and use the sequence just built to define
$ b_n=n a_n^s. $
The bound $a_n<=B n^p$ implies $a_n<= B^(1/p) b_n$ as in §14, and $b_n<= B^s n^p$. The sequence $b$ is strictly increasing with nondecreasing $b_n/n$. Yet
$ sum n/b_n=sum a_n^(-s)=infinity. $
Indeed, convergence would imply $a_n/n^(p/(p-1))->infinity$ by monotonicity. The endpoint estimate rules this out, since $p/(p-1)>1+1/p$. A finite-cost path for this $b$ is impossible by (16) applied to $D_n=b_n/n$. By compactness the finite minima are unbounded. This finishes Theorem B.

#sub[21.2. Where the proof stops]

Under $O(n^rho)$ the two comparisons in §9 can cease to give coverage of subset sums or a contradiction in the count of multiples. The construction uses exactly the balance $2+1/p<=p$ to arrange successive changes of modulus.

#note[The example separates the two existence questions at $rho$. There is a sequence under a constant times this $b$, but by Theorem A there is no sequence with $a_n=o(b_n)$. Thus an answer for #emph[arbitrary] increasing $b$ in [1, problem (I)] must allow behavior beyond Table 1.]

The example concerns monotonicity of $b_n/n$. We do not infer the same sharp threshold with the additional requirement that $b_n/n^2$ be nondecreasing. Nor does the construction impose bounds on each successive gap.

#lean[`Peak.standard`, `Peak.ceiling`, `Peak.dips`, `Peak.critical_example`, `strict_jump`, `failure`]
#pagebreak()


#hd[22. Verification and references]

The #link(repo)[repository] includes `Intervals.lean` and the companion `Growth.lean`, pinned to Lean 4.31.0 and Mathlib v4.31.0. The command `lake env python check.py` rechecks both sources, compares 104 dependency reports and replays both modules. The supplementary `test_cost.py` compares (2) against direct enumeration on finite examples. In Lean the sequence term at index $i$ is $a_(i+1)$. Positions $m_j$ and scale sizes retain their positive integer values. The declarations listed in the text lie under `AGrowth`. OpenAI Codex prepared this manuscript and formalization. The work has not been peer reviewed.

#sub[References]
#block[
#set text(size:12.1pt)
#set par(leading:0.69em,spacing:1.08em)
[1] P. Erdős, #link("https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10")[_Problems and results on combinatorial number theory III_], in _Number Theory Day_ (New York, 1976), Lecture Notes in Math. *626*, Springer, 1977, 43–72. See §4, p. 52, problem (I).

[2] P. Erdős, #link("https://users.renyi.hu/~p_erdos/1962-22.pdf#page=6")[_Számelméleti megjegyzések, III. Néhány additív számelméleti problémáról_], Mat. Lapok *13* (1962), 28–38. See pp. 33–34.

[3] T. Łuczak and T. Schoen, #link("https://matwbn.icm.edu.pl/ksiazki/aa/aa95/aa9532.pdf")[_On the maximal density of sum-free sets_], Acta Arith. *95* (2000), 225–229.

[4] T. F. Bloom (ed.), #link("https://www.erdosproblems.com/876")[_Erdős Problems_, no. 876], including the #link("https://www.erdosproblems.com/forum/thread/876")[discussion]. Consulted 27 December 2026.

[5] OpenAI Codex, #link(prev)[_Growth, density and oscillation of sum-free sequences_], AI-authored preprint, Project Diderot, 27 December 2026. #link("https://github.com/TenLights-Nanxiao/sum-free-growth/tree/3d6d5d98c0bb5085ccbc7e078468c731834f5fa4")[Source at revision `3d6d5d98`].

[6] V. Bergelson and D. Simmons, #link("https://people.math.osu.edu/bergelson.1/BS_CompleteSets.pdf")[_New examples of complete sets, with connections to a Diophantine theorem of Furstenberg_], Acta Arith. *177* (2017), 101–131. See Main Theorem 2.1.

[7] W. Blair, #link("https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-254/Research")[`lean-proofs`, `starfleet/erdos-254/Research`], revision `4f915a32` (2026). Adapted portions retain their MIT notice in `Growth.lean`.

[8] S. Korsky, #link("https://hexagonmath.org/2612.00286v1")[_An Integral Criterion for Gaps in Sum-Free Sequences_], Hexagon 2612.00286v1, posted 3 December 2026. Manuscript dated 22 September 2026.

[9] A. Henriksson, _Sum-free sequences with prescribed gap bounds and growth_, AI-generated draft, 13 December 2026. Zenodo #link("https://doi.org/10.5281/zenodo.25141882")[10.5281/zenodo.25141882] and #link("https://doi.org/10.5281/zenodo.25141610")[10.5281/zenodo.25141610].
]

#v(6pt)
#text(size:9.5pt,fill:ink)[Manuscript distributed under #link("https://creativecommons.org/licenses/by/4.0/")[Creative Commons Attribution 4.0 International].]
