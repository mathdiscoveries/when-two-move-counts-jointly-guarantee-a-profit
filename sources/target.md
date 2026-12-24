# Exact trading guarantees from mean move counts on nested price grids

## Market and data

Let \(N,x\) be integers with \(0<x<N\). Choose positive integer scales
\[
 h=d_1<\cdots<d_L,\qquad d_i\mid d_{i+1},\qquad
 d_L\mid x,\quad d_L\mid N,\qquad n=N/d_L\ge3
\]
with \(L\ge1\). Write \(k=x/d_L\), \(a=\min(k,n-k)\), \(F=k(n-k)\), \(D=|n-2k|\).
The price starts at \(X_0=x\), moves by one tick up or down and stops at the first visit \(T\) to 0 or \(N\), almost surely finite. At each scale \(d\), the reference starts at \(x\). On visiting a multiple of \(d\) different from the reference, replace the reference by that multiple and add one to \(K_d\), including at settlement.

Fix \(c\ge0\). A trader starts flat, \(H_{-1}=0\), and chooses \(H_t\in[-1,1]\) at each \(0\le t<T\), including time zero, using the price history through \(t\) and possibly an independent seed. Profit in ticks is
\[
 P=\sum_{t<T}\left[H_t(X_{t+1}-X_t)-c|H_t-H_{t-1}|\right].
\]
Cash earns zero and settlement is free. Given finite real numbers \(m_i\), let
\[
 V(m)=\sup_H\inf_{Q:\ \mathbb E_Q K_{d_i}=m_i\ (1\le i\le L)}\mathbb E_Q P
\]
over all such price laws, using measurable rules with defined expectations (possibly extended) under all of them. Include the seed in expectations. Define
\[
 p_i=d_{i+1}/d_i,\qquad
 z_i=m_i-p_i m_{i+1}\quad(i<L),\qquad z_L=m_L-a.
\]

## Theorem 1. One finite linear program for the whole joint value

The feasible region is exactly \(z\ge0\). The following program works throughout this closed region at every cost.

Use units of \(h\) ticks. Put \(M=N/h,\ y=x/h,\ q_i=d_i/h,\ g=c/h\).
Form the directed graph of reachable reference vectors \(v=(r_1,\ldots,r_L)\) on the integer interval \([0,M]\), starting at \(o=(y,\ldots,y)\). Here \(r_1\) is the price. From an interior price take either step \(\pm1\), updating each reference to the new price if it is a multiple of \(q_i\). Stop at 0 or \(M\). Each edge \(e:v\to w\) has label \(A_i(e)=\mathbf1_{r_i(v)\ne r_i(w)}\).

For interior \(v\), make copies \((v,s)\) for
\[
 s\in G_v=[r_1-g,r_1+g]\cap
 \big(\{0,M\}\cup\{j-g,j+g:1\le j<M,\ j\in\mathbb Z\}\big).
\]
At a terminal vertex take only \(s=r_1\). For every original edge join **every** pair of its endpoint copies by a directed edge \(E:(v,s)\to(w,t)\) with the original label. Write \(\Delta_E=t-s\).

Use nonnegative flows \(f_E\) and a probability vector \(\alpha\) on the copies of \(o\). Impose, at each nonterminal copy \(u\),
\[
 \sum_{E\text{ out of }u} f_E-\sum_{E\text{ into }u} f_E=\alpha_u,
 \qquad \alpha_u=0\text{ off the starting copies},
 \qquad \sum_E A_i(E) f_E=m_i\quad(1\le i\le L),
\]
where the count constraints are global. Then
\[
 \boxed{\displaystyle V(m)=h\min_{f,\alpha}\ \sum_{u\ \mathrm{nonterminal}}
 \left|\sum_{E\text{ out of }u}\Delta_E f_E\right|.} \tag{1}
\]
Use one upper bound variable for each absolute value and minimize their sum. There is no reachability restriction on positive flow in (1). The program has \(O(M^4)\) variables and constraints. The value is a maximum of finitely many affine functions on its entire domain.

* An optimal deterministic rule trades only at inception and changes of the finest reference. Its new holding can be chosen as a function of the current reference vector and incoming holding. Requiring integrable profits under every allowed law gives the same value.
* For each \(\epsilon>0\) a law with the **exact** prescribed means and finite expected tick duration bounds every rule's expected profit by \(V(m)+\epsilon\). Such a simultaneous bound with \(\epsilon=0\) exists, even allowing arbitrary almost surely finite durations, if and only if (1) has an optimizer in which every positive edge is reachable along positive edges from a copy with positive initial mass. When it exists it can be achieved with finite expected tick duration.
* Write \(V\) in the coordinates \(z\). For any \(u\ge0\), the value along \(z+\lambda u\), \(\lambda\ge0\), is bounded if and only if \(u_i=0\) whenever \(d_i>2c\). In the bounded case it is nonincreasing and eventually constant. Otherwise it eventually grows affinely with positive slope.

### Corollary. Exactly when an extra count helps

For \(L\ge2\), fix feasible means \(m_2,\ldots,m_L\) and let \(v_0\) be (1) in ticks for just those scales, with finest step \(d_2\). In the full program retain the constraints at scales 2 through \(L\), free \(m_1\) and impose the objective upper bound \(v_0/h\) in normalized units. Let \(\ell\) and \(u\) be the minimum and supremum of \(\sum_E f_E\) in this system. Then knowing \(m_1\) strictly improves the guarantee exactly for feasible \(m_1\) outside \([\ell,u]\), where
\[
 p_1m_2\le\ell\le p_1^2m_2\le u,\qquad
 u=+\infty\quad\Longleftrightarrow\quad 2c\ge h.
\]

## Theorem 2. Sharp joint profit at or above the half-step cost

Take two scales \(h,d\) with \(p=d/h\ge2\), and let
\(\mu=m_2,\ \nu=m_1,\ f=(\nu-p\mu)/2\). Thus \(\mu\ge a,\ f\ge0\).
Suppose \(c\ge d/2\). Define
\[
 b=d-h-c,\quad C=h+2c,\qquad
 R(f)=\max\left\{0,\ \max_{1\le j<p}
 \left(b-\frac{(j-1)h}{2}-\frac{Cf}{j}\right)\right\},
\]
where \(j\) runs over integers. Then
\[
 \boxed{\displaystyle V(\nu,\mu)=R(f)\qquad(\mu\ge pF).} \tag{2}
\]
Throughout this range either mean alone gives zero value. The pair gives strictly positive value exactly when
\[
 f<f_*=\max\left\{0,\ \max_{1\le j<p}
 \frac{j}{C}\left(b-\frac{(j-1)h}{2}\right)\right\}.
\]
In particular such pairs exist exactly for \(d/2\le c<d-h\) within the assumed cost range. For a maximizing positive term \(j\), at finest reference price \(s\le d\) hold
\(-\min(1,(d-s)/(jh))\), at \(s\ge N-d\) hold \(+\min(1,(s-N+d)/(jh))\), and elsewhere stay flat. The zero term uses the flat rule.

More precisely, for \(d/2\le c\le d-h\) put
\[
 B(f)=\frac{dF-cD-2b-(n-2)R(f)}{d-2b}.
\]
For every \(0\le f\le f_*\) and **all** feasible \(\mu\),
\[
 V(p\mu+2f,\mu)=R(f)\quad\Longleftrightarrow\quad\mu\ge B(f).
\]
Below this boundary the value is strictly larger. For \(f\ge f_*\) it is zero whenever \(\mu\ge B(f_*)\). For \(c\ge d-h\) it is zero whenever \(\mu\ge F\). All equality bounds in this theorem admit simultaneous attaining laws of finite mean duration.

For example, with \(N=24,\ x=8,\ h=1,\ d=8,\ c=4,\ \mu=16\), the pair with \(\nu=128\) guarantees three ticks, and that with \(\nu=129\) guarantees half a tick. Each of the individual means gives zero on its own.

