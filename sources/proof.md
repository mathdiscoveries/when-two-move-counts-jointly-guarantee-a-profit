# Proof of the joint move-count theorems

The market starts at integer \(0<x<N\), moves one tick up or down and stops almost surely at the first hit of 0 or \(N\). The trader starts flat, can trade immediately and chooses \(H_t\in[-1,1]\) using the observed history and an independent seed. Net profit through free settlement at \(T\) is
\[
 P=\sum_{t<T}\big[H_t(X_{t+1}-X_t)-c|H_t-H_{t-1}|\big],\qquad H_{-1}=0.
\]
At each of the nested scales \(h=d_1<\cdots<d_L\), each dividing the next and the last dividing \(x,N\), a reference starts at \(x\) and changes on visiting a different multiple, including the final hit. Write \(K_{d_i}\) for its count and \(m_i\) for the prescribed finite mean. We seek the largest worst-case expected profit \(V(m)\) over all such price laws, taking rules with defined expectations. Write
\[
 n=N/d_L\ge3,\quad k=x/d_L,\quad a=\min(k,n-k),\quad F=k(n-k),\quad D=|n-2k|.
\]
The gaps are \(z_i=m_i-(d_{i+1}/d_i)m_{i+1}\) for \(i<L\), and \(z_L=m_L-a\).

## 1. Reduction to the finest observed scale

Use units of \(h\) ticks, so the unit-step reference price runs from \(y=x/h\) to 0 or \(M=N/h\), and the cost is \(g=c/h\). Its length is \(K_h\). Every coarser multiple is a finest multiple, so the reference graph records all the counts exactly. Any rule on this graph, even with history, can be held unchanged between finest moves. Its tick profit is \(h\) times the unit-step profit and is bounded absolutely by \(h(1+2g)K_h\).

For the reverse comparison we use an auxiliary price \(S\), called a shadow price. In normalized units it must lie within \(g\) of the current price and equal the payoff at settlement. It can be adapted to a larger filtration that includes the observable past and extra information used in constructing the law. The trader's independent seed can be added without changing the conditional drifts. At finite expected duration, summation by parts and conditioning give
\[
 \mathbb E[P/h]\le \mathbb E\sum_{t<T}H_t(S_{t+1}-S_t)
 \le\mathbb E\sum_{t<T}|\mathbb E[S_{t+1}-S_t\mid\mathcal F_t]|. \tag{3}
\]
Indeed the difference of the two profits before expectation is the sum of
\(g|\Delta H_t|-(S_t-X_t/h)\Delta H_t\ge0\), with \(\Delta H_t=H_t-H_{t-1}\). All per-step terms are bounded. The same proof works on the unit-step graph.

Suppose a finite-state unit-step construction with finite expected length has at a node shadow \(s\), up probability \(p'\), and next shadows of conditional means \(s_+,s_-\) given the two directions. Fill in any admissible mean for an unused direction. In actual ticks, start at offset 0 and stop on hitting \(\pm h\). At offset 0 step up with probability \(p'\), at every other interior offset use a fair coin. Repeat the prescription on each return. Interpolate the shadow linearly on the two halves through \((-h,s_-),(0,s),(h,s_+)\). At exit sample the successor state conditional on that direction, using its actual shadow. All shadows are in band by interpolation and the band condition at the successor.

A trial from 0 to the next return or exit succeeds with probability \(1/h\) on either chosen side and has mean length \(h\). Indeed from 1 in \([0,h]\) the fair exit probability at \(h\) is \(1/h\) and the mean time is \(h-1\), by the linear and quadratic difference equations with absorbing ends. Finiteness follows from the uniform chance of a straight run to an end, and \(h=1\) is immediate. Thus the up-exit probability is \(p'\), the mean number of visits to 0 before exit is \(h\), and the mean duration is \(h^2\). The only drift is at 0, where it is
\((p's_++(1-p')s_- -s)/h\), also when \(h=1\). The expected sum of absolute drifts is exactly the absolute unit-step conditional drift. Sampling exit information only upon exit ensures these conditional expectations. Concatenation preserves every count and gives finite mean tick duration. Therefore any finite-state upper construction by (3) on the graph works against every tick trader.

## 2. Feasibility and size

Write \(q_i=d_i/h\). Each \(q_{i+1}\)-move requires at least \(p_i=q_{i+1}/q_i\) moves of scale \(q_i\), and the largest count is at least \(a\). To realize any nonnegative gaps, start with a straight path to a nearer endpoint. Before it insert round trips from \(y\) to \(y\pm q_j\) and back, straight both ways, choosing an interior neighbor. Such a neighbor exists even for \(j=L\) because \(n\ge3\). Each trip adds two to just gap \(j\), as it adds \(2q_j/q_i\) to counts \(i\le j\) and zero to the others. References reset at \(y\). Randomize the numbers of trips between adjacent integers to obtain the desired means with finite support.

The graph records the reachable vectors \(v=(r_1,\ldots,r_L)\) of these references in normalized units, \(r_1\) being the current price. Each unit step updates all references and gives a vector \(A(e)\) of indicators of changes. Start at \(o=(y,\ldots,y)\) and stop at the endpoints. The last reference \(r_i\) is a multiple of \(q_i\) strictly less than \(q_{i+1}\) away from \(r_{i+1}\). Otherwise the finer reference would already have reached a new coarser multiple. Thus the number of interior vectors is at most
\[
 (n-1)\prod_{i<L}(2p_i-1)\le(n-1)q_L^2\le M^2.
\]
Use one copy per label \(s\in G_v\), the subset of the list \(\{0,M\}\cup\{i\pm g:1\le i<M,\ i\text{ integer}\}\) in the band at \(v\), using just the payoff at terminals. Join all pairs of copies across every edge. In (1) we minimize the sum over interior copies of the absolute outgoing flow-weighted shadow increments. The nonnegative flows \(f_E\) have outflow minus inflow equal to a starting distribution \(\alpha\) supported over \(o\) at nonterminal copies and meet \(\sum_E f_E A(E)=m\). We will prove the minimum equals \(V(m)/h\).

There are two terminal vectors, at most \(2M\) labels per vertex and at most two outgoing base edges per interior vertex. This gives \(O(M^4)\) variables and constraints after linearizing the absolute values. Any feasible finite-support path law gives a feasible flow by using any allowed labels. Conversely every feasible flow has total mass \(\sum_E f_E=m_1\) because \(A_1=1\). In particular the minimum in (1) exists by compactness of the flows and continuity.

## 3. Why the finite price list suffices for the trader

Work in normalized units. Denote the objective in (1) before scaling by \(J(f)\). Its linear programming dual maximizes \(\beta+\lambda\cdot m\) over unrestricted potentials \(b_{v,s}\) (zero at terminals), \(\beta\), real count multipliers \(\lambda\), and numbers \(u_{v,s}\in[-1,1]\), subject to
\[
 \beta\le b_{o,s},\qquad
 b_{v,s}+\lambda\cdot A(e)\le b_{w,t}+(t-s)u_{v,s}
 \quad(E:(v,s)\to(w,t)). \tag{4}
\]
Indeed the two inequalities bounding each absolute value give a difference of nonnegative multipliers of sum one, hence \(u_{v,s}\). Flow balance, starting mass and counts give the other variables. Equivalently multiply the edge inequalities by flow and sum, using the two signs in the absolute-value epigraph to obtain this dual. Finite linear programming duality gives equality and attainment.

The numbers \(u_{v,s}\) cannot directly serve as positions because \(s\) is hidden. For incoming inventory \(l\in[-1,1]\) put
\[
 R_v(l)=\min_{s\in G_v}(b_{v,s}+sl),\qquad
 D_v(u)=\min_{e:v\to w,\ t\in G_w}
       (b_{w,t}+tu-\lambda\cdot A(e)).
\]
At terminal vertices \(R_v(l)=r_1 l\). The cost in cash of changing from \(l\) to \(u\) is
\(C_v(u-l)=r_1(u-l)+g|u-l|\). We claim
\[
 \max_{|u|\le1}\{D_v(u)-C_v(u-l)\}\ \ge\ R_v(l). \tag{5}
\]
Since the cash cost is the maximum of \(s(u-l)\) over the band \(I=[r_1-g,r_1+g]\), the left side equals
\[
 \min_{s\in I}\{sl+\max_{|u|\le1}(D_v(u)-su)\}.
\]
This interchange follows from finite matrix minimax by taking the two band endpoints and the finitely many breakpoints of \(D_v\) including \(\pm1\). Mixing the latter gives no advantage over their mean by concavity, and mixing band endpoints gives all \(s\in I\).

Every linear piece of the concave function \(D_v\) has a slope from the global price list. Between consecutive elements of \(G_v\) the sign of each piece's slope minus \(s\) is constant, since the band contains all list entries between its ends. Thus one fixed breakpoint or endpoint maximizes \(D_v(u)-su\) throughout that open interval. The minimized expression is affine there and continuous on the closure. Its minimum is reached at a grid point, also for a singleton band. At each such point (4) gives \(\max_u(D_v(u)-su)\ge b_{v,s}\), proving (5).

Choose a maximizing \(u\) in (5), for example the leftmost one, a measurable choice by comparing \(\pm1,l\) and the finitely many breakpoints. For each possible next edge,
\[
 R_w(u)-C_v(u-l)\ge R_v(l)+\lambda\cdot A(e).
\]
Sum along the path, using \(R_o(0)\ge\beta\). Final liquidation at the payoff minus cash spent is profit, so normalized profit is at least \(\beta+\lambda\cdot K\), where \(K\) is the vector of counts. This proves the lower bound for (1) with the asserted information and integrability properties. The pathwise argument also works on a finite history tree with these price bands, arbitrary edge labels and terminal payoff labels included in the global list.

## 4. Realizing flow values even on the boundary

A flow whose positive edges are reachable from positive starting mass is realized by starting with distribution \(\alpha\) and choosing outgoing edges in proportion to their flows. To see absorption, any visited state with no path to settlement would generate a closed set of nonterminal states. Summing balance on that set would force both initial and entering mass to vanish, contradicting reachability. In this finite homogeneous chain a positive uniform chance of absorption within a fixed number of steps now gives finite mean. Its expected visits solve the balance equations uniquely, since powers of its transient transition matrix tend to zero geometrically. Hence expected edge counts equal the specified flows. With the copy labels as shadow prices, the right side of (3) in normalized units is exactly \(J(f)\).

A general optimizer may contain unreachable circulations. Deleting them can change the required means. We show how to keep their contribution. Separate the reachable part, which carries all initial mass. No positive flow enters this part or a terminal from unreachable vertices, by summing balance on the latter. The remaining positive graph is a union of strongly connected components with no edges between them, since every vertex is balanced and the acyclic graph of components can be stripped of sources successively.

For clarity, all gaps have nonnegative local representations. For \(i<L\) let \(P_i(v)=|r_i-r_{i+1}|/q_i\). On each edge,
\[
 A_i-p_i A_{i+1}-\Delta P_i\ \in\ \{0,2\}.
\]
A finer move increases the distance by one unit or decreases it by one, with a reset from \(p_i-1\) to zero on a coarser hit. For the top level put \(P_L=\min(r_L,M-r_L)/q_L\). Then \(A_L+\Delta P_L\ge0\). Summation with the flow gives exactly the gaps \(z_i\), since each lower distance starts and ends at zero and \(P_L\) starts at \(a\) and ends at zero.

Consider one unreachable component and take the largest \(j\) for which some edge changes \(r_j\). It exists since \(A_1=1\). This component contributes strictly positively to gap \(j\) by balance and the absence of any higher change, hence \(z_j>0\). Choose a vertex just after a \(j\)-change, so the first \(j\) references all equal some \(r\).

* If \(j=L\), reach that vertex's base state by going straight from \(y\) to \(r\), then continue straight to an endpoint. This connector path uses only the top gap, possibly zero.
* If \(j<L\), \(r_{j+1}=R\) is fixed throughout the component. All prices are strictly between \(R-q_{j+1}\) and \(R+q_{j+1}\). Translate the first \(j\) references, prices and shadow labels by \(y-R\), and set every higher reference to \(y\). The shift is a multiple of all the first \(j\) spacings. All translated prices are interior, strictly within \(q_{j+1}\) of \(y\), so all transitions remain valid, and every edge keeps its count vector and shadow difference. A straight path from \(y\) to \(r+y-R\) reaches the chosen translated base state. Go straight back to \(y\) and then straight to a nearer endpoint. This connector uses only gap \(j\), possibly zero.

In both cases the connector may start at the chosen state. Give it the designated shadow at that visit and any in-band labels elsewhere, with exact settlement. All states in the translated component are now accessible from that visit. Translated shadows need only be in band, since we are constructing an actual law for the upper bound. We may keep extra copies to distinguish components. The reachable original part and these circulations together still have the original means and objective.

Choose an auxiliary finite-support law of **the same means** giving positive weight to every connector. Indeed take sufficiently small positive weights of total less than one. Their weighted gaps do not exceed \(z\) coordinatewise, because they use only positive coordinates. Divide the residual gaps by the remaining probability and apply Section 2. Give the residual paths arbitrary admissible labels. In the combined graph identify each specified connector visit with the corresponding component vertex. For \(0<\eta<1\) take \(1-\eta\) times the original flow with the above translations plus \(\eta\) times this auxiliary flow. All positive edges are now reachable. The counts remain exact. The absolute drift objective is at most
\((1-\eta)J(f)+\eta J_{\rm aux}\) by the triangle inequality, with \(J_{\rm aux}\) finite. Realize this flow as above, lift by Section 1 and let \(\eta\) decrease to zero. This proves (1) and the simultaneous approximation statement. It also proves sufficiency of the reachability test for exact attainment.

## 5. Necessity of the reachability test

Suppose one price law bounds all traders by \(V(m)\). Its projection to the finest unit-step history tree has finite mean length \(m_1\) and bounds all unit-step rules by \(V(m)/h\). Truncate this tree at depth \(R\), settling for free at the current price there. Use only positive-probability histories. On this finite tree form the same flow program, constraining the flow across each base edge to equal its traversal probability under the projected law. These are just count constraints with one label coordinate per tree edge. 

To use the same price list at every depth, change the payoff at an artificial leaf with price \(j\) to \(j-g\), already in the original list, and use **only the original list** throughout the truncated program. Use true payoffs at genuine terminal nodes. This modification costs at most \(g\) in absolute profit on paths of length greater than \(R\). By Section 3 the minimum objective on this tree is bounded above by the best truncated expected profit. Any truncated rule can be continued by holding its last position to true settlement, with a difference of at most \(M+g\) on the same tail. Thus the minimum is at most
\[
 V(m)/h+(M+g)\Pr(K_h>R).
\]

Take a diagonal subsequence of optimal tree flows converging on every fixed finite prefix and on initial masses. The limits obey balance at every history, with exactly the original traversal probabilities across every base edge. Total edge mass beyond depth \(r\) is bounded by \(\mathbb E[(K_h-r)_+]\), tending to zero. Each finite partial sum of absolute drifts in the limit is bounded by \(V(m)/h\), so the full sum is as well. Now merge tree vertices having the same reference vector and label. Absolute convergence gives balance and the exact counts. Merging can only decrease the objective, so (1) forces optimality. Every positive merged edge has a positive preimage at some finite depth, and backward balance reaches positive starting mass. This proves necessity, even for a tick law with infinite mean tick duration.

## 6. Geometry of the value

The epigraph in normalized units is the projection of the finite system of linear inequalities for (1) with a bound on its objective. Elimination gives a polyhedron. Since it is upward closed in the value coordinate and the minimum is finite at every feasible point, the lower boundary is a maximum of finitely many affine functions there. The change to gap coordinates is invertible and affine.

If \(d_j\le2c\), an interior round trip of size \(q_j\) at the start as in Section 2 can carry a constant shadow at its midpoint. In the copy graph one can take the lower of the two endpoint asks, a global list entry in every band on the trip. The trip returns to the same copy and adds only gap \(j\). Its circulation has zero drift. Adding any nonnegative multiple in (1) cannot raise the optimal value. This applies simultaneously to all such directions.

Conversely, for \(d_j>2c\) let \(n'=N/d_j,\ k'=x/d_j\). Holding \((n'-2i)/(n'-2)\) at reference index \(i\) until the next change gives pathwise profit
\[
 \frac{(d_j-2c)K_{d_j}-d_j k'(n'-k')+2c-c|n'-2k'|}{n'-2}.
\]
Indeed \(i(n'-i)\) changes by \((n'-2i)\delta-1\) on a step \(\delta=\pm1\), and each change of position after opening costs \(2c/(n'-2)\) except at free settlement. Along any nonnegative gap direction increasing coordinate \(j\), \(m_j\) grows at least as fast as that coordinate. The bound therefore grows with positive slope. A finite maximum of affine functions is eventually affine on each ray, and a nonincreasing such maximum bounded below by zero must eventually be constant. This completes Theorem 1.

### Value of adding the finest count

Dropping \(m_1\) gives the market on the remaining grids. Its optimal reference rule is still admissible when \(m_1\) is prescribed, so the full value is at least \(v_0\). Equality holds at \(m_1=p_1^2m_2\). Indeed take the approximating finite-state constructions of Section 4 for the remaining grids, in units of \(d_2\). Refine each \(d_2\)-move to \(h\)-moves by Section 1 with spacing \(p_1\), scaling all prices, shadows and costs into \(h\)-units. Each block now has conditional mean length \(p_1^2\), so the added mean is exact. Refine once more to actual ticks. The drift bounds in money are preserved through both refinements and approach \(v_0\).

By (1) and attainment of its minimum, equality with \(v_0\) holds precisely on the projection specified in the corollary. This is a nonempty polyhedral interval containing \(p_1^2m_2\) and bounded below by \(p_1m_2\). Increasing \(m_1\) alone increases only gap 1. Section 6 therefore makes the upper endpoint infinite for \(2c\ge h\), and finite for \(2c<h\). This proves the corollary.

## 7. Two scales and two trading bounds

Take \(L=2,\ d=d_2,\ c\ge d/2\). Measure money in ticks and observe the \(h\)-grid. Write \(p=d/h,\ K=K_d,\ U=K_h,\ \mu=\mathbb E K,\ \nu=\mathbb E U,\ f=(\nu-p\mu)/2\) and \(b=d-h-c,\ C=h+2c\). We seek the region where the value equals
\[
 R(f)=\max\{0,\ \max_{1\le j<p}(b-(j-1)h/2-Cf/j)\}.
\]
Let \(f_*\) denote its first zero on \(f\ge0\), and \(B(f)=(dF-cD-2b-(n-2)R(f))/(d-2b)\).

Decompose the walk into attempts. Each starts at a multiple \(id\), leaves by an \(h\)-step of sign \(\delta\), and ends at the first subsequent visit to any \(d\)-multiple. An attempt returning to the same point fails, one reaching a new multiple succeeds. Call an attempt outer if it leaves \(d\) toward zero or \(N-d\) toward \(N\), even if it fails. All other attempts are inner. There is exactly one outer success.

Measure depth in each attempt by distance in \(h\)-steps from its starting point. Each step decreases or increases depth by one. Let \(W_o,W_i\) count steps decreasing depth in outer and inner attempts, respectively. Every failure includes at least one such step, while the total net increase over attempts is \(pK\). Thus
\[
 W_o+W_i=(U-pK)/2,\qquad \mathbb E(W_o+W_i)=f. \tag{6}
\]

Use the outer rule in the statement with \(1\le j<p\). In an outer attempt it holds magnitude \(\min(l/j,1)\) at depth \(l\), pointing toward settlement. It stays flat on inner attempts. The two outer corridors are disjoint and the rule holds zero at their starting points. Let \(W_{o,j}\) count decreasing steps across edges between depths \(l-1,l\) with \(l\le j\). The exact profit is
\[
 P_j=b-\frac{(j-1)h}{2}-\frac Cj W_{o,j}. \tag{7}
\]
Indeed across each edge the count of increasing traversals minus decreasing traversals summed over outer attempts is one, due to the unique outer success. The unpaired traversals earn gross \(h\sum_{l=0}^{p-1}\min(l/j,1)=d-(j+1)h/2\), with opening and increases costing \(c\) in total. Each paired traversal across one of the first \(j\) edges loses \(h/j\) gross and costs \(2c/j\). Beyond them the pairs cost and earn zero. There is no change at settlement. Equations (6) and (7) imply \(V\ge R(f)\).

For a second rule set \(t_i=(2i-n)/(n-2)\) for \(1\le i<n\). Start each attempt with position \(t_i\) at the reference. Upon the first \(h\)-step of an inner attempt immediately switch to \(t_{i+\delta}\) and hold through the attempt. On failure reset to \(t_i\) at the return. An inner success ends with the correct next position already held. On outer attempts retain \(t_i\). Holding \(t_i\) throughout each attempt would give gross \(d(F-K)/(n-2)\) by the quadratic identity of Section 6 with opposite sign. The opening costs \(cD/(n-2)\). On each inner success the advance adjustment adds \(2(d-h-c)/(n-2)\) net, since the remaining displacement is \(\delta(d-h)\). On each inner failure it subtracts \(2(h+2c)/(n-2)\), including the reset. There are \(K-1\) inner successes. With \(L_i\le W_i\) the number of inner failures, this profit equals
\[
 P_{\rm in}=\frac{dF-(d-2b)K-cD-2b-2CL_i}{n-2}. \tag{8}
\]

Suppose \(d/2\le c\le d-h\), so \(0\le b\le d/2-h\). For \(0\le f\le f_*\) take a line \(j\) attaining \(R(f)\), using a line equal to zero at the last point. Combine the two rules in proportions \(2j:n-2\). Position limits hold by convexity and turnover costs are at most the weighted costs. Since \(W_{o,j}+L_i\le W_o+W_i\), we obtain
\[
 V\ge\frac{2jR(f)+dF-(d-2b)\mu-cD-2b}{2j+n-2}. \tag{9}
\]
This is strictly larger than \(R(f)\) when \(\mu<B(f)\).

## 8. Matching laws at all corners of the outer bound

Still assume \(d/2\le c\le d-h\). We construct laws on the finest walk, with shadows in ticks. They will then be lifted by Section 1. Put
\[
 r=1+\lfloor b/h\rfloor,\quad b_j=b-(j-1)h,\quad
 f_j=\frac{j(j-1)h}{2C}\qquad(1\le j\le r).
\]
Here \(1\le r\le p/2\). At \(f_j\) line \(j\) has height \(b_j\). Consecutive lines \(j,j+1\) intersect at \(f_{j+1}\), and the slopes \(-C/j\) increase with \(j\). Hence line \(j\) is maximal among the lines from \(f_j\) until the next intersection, with the first interval starting at zero. Line \(r\) reaches zero at \(f_r+r b_r/C\), before the next intersection if there is one, since \(0\le b_r<h\). Consequently \(f_*=f_r+r b_r/C\), and the upper envelope clipped at zero has corners \((f_j,b_j)\) and \((f_*,0)\), with a possible duplicate last point.

### Common dynamics

At the start use shadow \(x+e\), with \(e=-c\,\operatorname{sign}(n-2k)\) if \(n\ne2k\), and \(e=c\) otherwise. At any \(d\)-reference \(id\) choose the first step \(\delta h\) with probabilities making the next shadow
\[
 id+\delta(h+c),\qquad \delta=\pm1,
\]
have conditional mean equal to the current shadow. Both probabilities are positive because the current offset lies in \([-c,c]\). On an inner attempt continue straight to \((i+\delta)d\) with constant shadow. Its offsets at the first step and arrival are \(\delta c\) and \(-\delta b\), both in band since \(b\le c\), as are all intermediate offsets.

On a left outer attempt the first price is \(d-h\) with shadow \(b\). At depth \(l\) use the bid \(d-lh-c\) on arrival from smaller depth and the ask \(d-lh+c\) on arrival from greater depth, except on the final straight run specified below. For a fair step choose probabilities making the next shadow conditionally mean the current shadow. The next deeper bid and next shallower ask strictly straddle either current value. A return to depth zero has shadow \(d+c\) and starts a fresh attempt. Reflect both the price and the shadow about \(N/2\) on the right.

### Law for corner \(j\)

Use fair steps at depths \(1,\ldots,j-1\). Upon hitting depth \(j\) with shadow \(b_j\), continue straight to zero with shadow interpolated linearly from \(b_j\) to zero. This is in band by convexity and monotone since \(b_j\ge0\). For \(j=1\) this run starts immediately after the first step. The right run has the reflected prescription.

All chains here have finitely many states, including the attempt type, direction, depth, shadow and straight-run phase. From each nonabsorbed state a finite positive-probability path to settlement exists. In particular one can choose successive inner moves toward an outer reference and then take the direct outer route. The kernels are homogeneous with the indicated state, so expected duration is finite by the uniform finite-block argument of Section 4. The only drift is on the unique final straight run, giving absolute drift sum \(b_j\).

Both (7) for index \(j\) and (8) achieve this same expected profit. Indeed in (3) equality holds if the shadow equals the ask on purchases and the bid on sales, and the holding equals the sign of the drift wherever it is nonzero. The outer rule sells on increasing depth on the left and buys on decreasing depth, reversing these trades on the right. It is saturated on the final run. The inner rule opens on the prescribed side, adjusts only on the first step of an inner attempt at the corresponding band edge, and holds the saturated outward position throughout every outer attempt. There are no inner failures. This verifies equality for both.

Under this law all decreasing depth steps occur in outer attempts across the first \(j\) edges. Thus (6)–(8) imply, writing \(\bar f=\mathbb E(U-pK)/2\),
\[
 b_j=b-\frac{(j-1)h}{2}-\frac Cj\bar f,\qquad
 (n-2)b_j=dF-(d-2b)\mathbb E K-cD-2b.
\]
The means therefore give exactly \(\bar f=f_j,\ \mathbb E K=B(f_j)\).

### Last zero corner

If \(b_r=0\) it is already constructed. Otherwise use fair steps at depths \(1,\ldots,r\), replacing the deeper successor at \(r\) by shadow zero at depth \(r+1\). This is allowed because \(0\le d-(r+1)h<c\), and the current shadow at \(r\) is at least \(b_r>0\). From depth \(r+1\) continue straight with constant zero shadow, with the reflected convention on the right. All steps now have zero drift. The same finiteness argument works and the two rules with outer index \(r\) still trade at the appropriate shadows, since that rule is saturated by depth \(r\). No decreasing steps occur beyond depth \(r\). Equations (7)–(8) with expected profit zero give \(\bar f=f_*,\ \mathbb E K=B(f_*)\).

Mix adjacent laws to realize every \(f\in[0,f_*]\) at \(\mu=B(f)\), since both \(R\) and \(B\) are affine on each intervening interval. Each mixture bounds all rules by the corresponding interpolated value, by conditioning on its component.

## 9. Extending the matching laws

To increase the coarse mean without changing \(f\), for each corner law choose an interior neighbor \(x+\sigma d\) with \(\sigma=\pm1\). First perform any fixed number \(l\) of straight round trips to this neighbor with constant shadow \(x+\sigma d/2\), allowed by \(c\ge d/2\). Then run the common dynamics with this as initial shadow. The continuation still has finite mean independently of \(l\). Its absolute drift bound at the corner is unchanged. The outer rule starts flat and still realizes the bound on the continuation, so (7) gives exactly the same \(\bar f\) there. The prefix contributes \(2l\) to \(K\) and \(2pl\) to \(U\). Thus one has unbounded coarse means with the same gap and bound. Use the same interpolation between corners as before, then mix with the original law at \(B(f)\) to reach any \(\mu\ge B(f)\). This proves the equivalence by (9).

For \(f>f_*\), take a zero law at \(f_*\) and the desired \(\mu\ge B(f_*)\) from the preceding construction. In each component the initial shadow is at distance \(c\) or \(d/2\) from \(x\). Insert round trips of size \(h\) from \(x\) toward that shadow with shadow fixed. They fit the band because \(h\le d/2\le c\), are interior, and do not change \(K\). Randomize their number between adjacent integers of mean \(f-f_*\). This realizes the required means with zero drift. In particular at \(c=d-h\), \(b=f_*=0\) and \(B(0)\le F\). Increasing costs can only reduce profits, while the flat rule remains available, proving the claim also for \(c>d-h\).

For \(d/2\le c\le d-h\) we have \(d-2b\ge2h\), hence \(B(f)\le dF/(2h)\le pF\). This proves (2) throughout its stated range. All mixtures above have finite mean duration and can be lifted to ticks by (3) and Section 1.

Finally, at any one scale \(s\) with \(2c\ge s\) and \(N/s\ge3\), start with the symmetric reference walk with mid as shadow. Its expected length is \((x/s)((N-x)/s)\) by the quadratic difference equation, and it has zero drift. Arbitrarily large means with zero drift follow by taking a fixed number of round trips to an interior neighbor at constant midpoint shadow, then choosing the next reference step so its new mid has mean that midpoint, and thereafter using the symmetric walk. The remaining mean after the special step is at most \((N/s)^2/4\). Mix with the symmetric law and lift as in Section 1. Thus either mean alone gives zero in (2), since \(\mu\ge pF\ge F\) and \(\nu\ge p\mu\ge p^2 F\). For the example, \(F=2,\ p=8,\ b=3,\ C=9\). At \(f=0\) line 1 gives three and at \(f=1/2\) line 3 gives one half, both on the envelope. This proves Theorem 2.

