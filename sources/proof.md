# Signed powers and equidistribution under multiplication

> This package omits the external scripts described here.

Let \(p\) be prime, \(\mathcal D=\{0,\ldots,p-1\}\), and \(M\) an infinite set of positive integers coprime to \(p\). For an integer \(n\), let \(s_p(n)\) be the least number of terms summing to \(n\) of the form \(\pm p^e\) with integer \(e\ge0\), allowing repetitions and the empty sum. On the circle \(\mathbb T=\mathbb R/\mathbb Z\), let \(T_m(z)=mz\bmod 1\) for positive integers \(m\). The pushforward \((T_m)_*\mu\) is the law of \(T_m(z)\) for \(z\) of law \(\mu\). Weak convergence is tested against every continuous function along all of \(M\). Entropy is measure-theoretic entropy for \(T_p\), with logarithms to base \(p\).

Write each \(y\) in the ring of \(p\)-adic integers \(\mathbb Z_p\) as \(\sum_{j\ge0}y_jp^j\), \(y_j\in\mathcal D\). The distance between distinct points is \(p^{-j}\) at their first differing index \(j\). For an integer \(d\ge1\), a nonempty proper subset \(B\) of \(\mathcal D^d\) and a real \(0\le\delta\le1\), give a word cost zero in \(B\) and one otherwise. Write \(0^d\) for the all-zero word and identify one-letter words with digits. Put
\[
 C(y)=\limsup_{N\to\infty}N^{-1}\#\{0\le j\le N-d:(y_j,\ldots,y_{j+d-1})\notin B\},\qquad U=1-|B|/p^d .
\]
Here \(N\) runs through positive integers and all starts \(j\) are integral. Let \(c=c_B\) be the minimum mean cost over periodic digit sequences, counting every start modulo the period with wraparound. Let \(E_\infty\) and \(E_{\rm all}\) consist of \(x\in\mathbb Z_p\) satisfying \(C(mx)\le\delta\) for infinitely many and for all \(m\in M\), respectively. All dimensions use this metric. Packing dimension is the infimum over countable covers of the supremum of the pieces' upper box dimensions, where upper box dimension is \(\limsup_{N\to\infty}N^{-1}\log_p n_N\) for \(n_N\) occupied residue classes modulo \(p^N\). The empty set has dimension zero. In the powers-of-two case \(n\) ranges over nonnegative integers.

**Theorem.** The following conditions are equivalent.

* **(A)** For every integer \(D>0\) and integer \(R\ge1\), only finitely many \(m\in M\) have \(s_p(Dm)\le R\).
* **(B)** For every ergodic \(T_p\)-invariant Borel probability \(\mu\) of positive entropy, \((T_m)_*\mu\) converges weakly to Lebesgue probability on \(\mathbb T\) as \(m\to\infty\) in \(M\).
* **(C)** For every \(d,B,\delta\) as above with \(0^d\in B\), the Hausdorff and packing dimensions of \(E_\infty\) and \(E_{\rm all}\) are all \(\min(1,\delta/U)\).

It suffices in (C) to require the Hausdorff dimension upper bound for \(E_\infty\) for the single target \(d=2,\ B=\{(a,a):a\in\mathcal D\}\), for all \(\delta\).

Under (A), for arbitrary \(B\) as above and any fixed sets \(J_m\subseteq\mathbb Z_p\) of packing dimension zero, the set
\[
 E_J=\{x:\text{for infinitely many }m\in M\text{ there exists }b\in J_m
                       \text{ with }C(mx+b)\le\delta\}
\]
is empty for \(\delta<c\), and both its dimensions are bounded above by
\[
 F_B(\delta)=\max\{0,\min\{1,(\delta-c)/(U-c)\}\}.
\]
In particular this gives the upper bound \(\min(1,\delta/U)\). If the prime divisors of the elements of \(M\) belong to a fixed finite set \(S\) of primes excluding \(p\), then (A) holds and both dimensions of \(E_\infty\) equal \(F_B(\delta)\) for every \(B\). In particular for \(p=3,\ M=\{2^n:n\ge0\},\ B=\{0,1\}\) the four dimensions in (C) are \(\min(1,3\delta)\).

## 1. The arithmetic selection

We use \([x]_a\) for the representative of \(x\bmod p^a\) between \(0\) and \(p^a-1\), including \([x]_0=0\). A unit has nonzero residue modulo \(p\). Denote the finite cost before the limsup in the statement by \(C_N\). We first prove (A) implies (B) and the upper bounds. Each application uses a finite list selected inside a possibly very thin infinite subset of \(M\).

**Selection lemma.** Assume (A), and fix integers \(r\ge2,\ q,K\ge1\). From any infinite \(M'\subseteq M\) we can take \(K\) different \(m_i\) with
\[
 m_i=\sum_{l=1}^r a_{il}p^{e_{il}},\qquad
 E_i=e_{i1}>e_{i2}>\cdots>e_{ir}=0 .                 \tag{1}
\]
Here all \(a_{il}\) are units in \(\mathbb Z_p\), and for \(l\ge2\) they are independent of \(i\), written \(a_l\). Adjacent gaps are at least \(q\). The sets
\(\{e_{il}-e_{ih}:l<h\}\) for different rows \(i\) are disjoint.

**Proof.** Begin with a sequence of distinct elements of \(M'\). Work from \(l=r\) down to \(2\). Initially the residual is \(m=p^0 m\). At step \(l\), write the residual as \(p^{e_l(m)}v_l(m)\) with \(v_l(m)\) a unit. Keep a subsequence on which these units converge to a unit \(a_l\). This is possible by nesting infinite subsequences constant modulo successively higher powers of \(p\), then choosing a diagonal sequence in increasing index order.

Suppose \(v_l(m)=a_l\) on infinitely many of the retained rows. On those rows the equations
\[
 \sum_{h=l}^r p^{e_h(m)}z_h=m
\]
have a common solution in \(\mathbb Q_p\), namely the already chosen coefficients. Choose a basis of the rational row span from among the coefficient rows. This finite subsystem has full row rank, so elimination with free variables set to zero gives a rational solution. For any remaining row the rational linear combination of basis rows representing it also gives its right side by evaluation at the common \(p\)-adic solution. Thus the rational solution works throughout. Multiplying it by a common positive denominator \(D\) gives integers \(b_h\) and \(s_p(Dm)\le\sum_h|b_h|\) for infinitely many \(m\). The sum of absolute values is positive since the right sides are positive. This contradicts (A).

Discard the finitely many equalities and subtract \(p^{e_l(m)}a_l\). The new exponent is \(e_{l-1}(m)=e_l(m)+v_p(v_l(m)-a_l)\) and the new normalized residual is a unit. After discarding finitely many initial terms the gap is positive and tends to infinity. After step \(2\) use the remaining unit for role \(1\). Each gap, hence each positive difference, tends to infinity on the final subsequence. Select rows one at a time so that the smallest gap is at least \(q\) and exceeds every difference already selected. This proves (1). \(\square\)

## 2. Sampling windows conditional on their original prefixes

All entropies below use base \(p\). For a finite law \(\pi\), \(H(\pi)=-\sum\pi\log_p\pi\), with zero terms omitted. Conditional entropy averages this expression over the conditioning values. For finite laws \(\pi,\lambda\), put
\(D_p(\pi\Vert\lambda)=\sum\pi\log_p(\pi/\lambda)\), infinite if \(\lambda\) vanishes on positive \(\pi\)-mass. Then
\[
 \|\pi-\lambda\|_1\le 2\sqrt{\ln(p)D_p(\pi\Vert\lambda)}.       \tag{2}
\]
Indeed \(-\ln t\ge1-t\) at \(t=\sqrt{\lambda/\pi}\) gives
\(\ln(p)D_p\ge 2-2\sum\sqrt{\pi\lambda}=\sum(\sqrt\pi-\sqrt\lambda)^2\).
Apply Cauchy–Schwarz after factoring the differences, using
\(\sum(\sqrt\pi+\sqrt\lambda)^2\le4\).

Write \(I(A;B\mid P)\) for the mean divergence of the conditional joint law from the product of conditional marginals. Expanding the logarithm gives
\(H(A\mid P)-H(A\mid P,B)\), symmetric in \(A,B\). Factoring a joint probability into marginal and conditional probabilities gives
\(H(A,A'\mid P)=H(A\mid P)+H(A'\mid P,A)\).
Subtracting this identity with \(B\) added to the conditioning gives
\[
 I(A,A';B\mid P)= I(A;B\mid P)+I(A';B\mid P,A).
\]
Thus adjoining variables on either side can only increase information. Adjoining a function of that side and \(P\) adds zero, so applying such a function can only decrease information. Also \(H(A)\le\log_p|\operatorname{range}(A)|\) by comparison with the uniform law in (2).

Let \(X=(X_0,\ldots,X_{N-1})\) have any law on \(\mathcal D^N\), \(N\ge q\). Use
\[
 P_j=(X_0,\ldots,X_{j-1}),\qquad W_j=(X_j,\ldots,X_{j+q-1}),
 \qquad j\in J=\{0,\ldots,N-q\},
\]
also defining \(P_j\) through \(j=N\). For each \(j\in J\) let \(Z_j\) be any function of \((P_j,W_j)\) with at most \(Q\) possible values. Define \(Y_j\) by drawing from the law of \(Z_j\) conditional on \(P_j\), at the actual prefix of \(X\), with a separate uniform seed for each \(j\), independent of all other seeds and of \(X\). To do so partition the unit interval into intervals of the conditional probabilities. Null prefixes can be assigned any law. Given \(X\) these draws are independent, though the prefixes used to generate them can overlap.

**Sampling lemma.** Consider a finite indexed family of tuples \(\tau=(j_1,\ldots,j_r)\) in \(J\) with \(j_{l+1}-j_l\ge q\). For each fixed role \(l\) and position \(j\) assume at most \(K\) tuples have \(j_l=j\), with pairwise disjoint sets of later positions \(F_{\tau,l}=\{j_{l+1},\ldots,j_r\}\) among these tuples. For each tuple let \(f_\tau\) use \(P_{j_1}\) and the letters at its positions, with complex values of modulus at most one. Keep that prefix fixed in both evaluations. Then
\[
 \frac1{KN}\sum_\tau
 |\mathbb E f_\tau(Z)-\mathbb E f_\tau(Y)|
 \le \Delta(K),\quad
 \Delta(K)=2\sqrt{\ln p}\inf_{0<\rho<1}
 \sum_{k=1}^{r-1}
 \sqrt{q\rho\log_p Q+\frac{q}{\sqrt{K\rho^k}}}.             \tag{3}
\]
For fixed \(p,q,r,Q\) this tends to zero, by choosing \(\rho\) small first.

**Proof.** Replace one letter at a time in decreasing order of role. At role \(l\) write \(j=j_l,\ F=F_{\tau,l},\ k=r-l\). Conditional on \(P_j\), all earlier letters still equal their original values and are determined because their windows end before digit \(j\). The test prefix is determined too. The remaining pair before replacement is \((Z_j,Y_F)\). After replacement its conditional law is the product of the two previous conditional marginals since the seed at \(j\) is independent of \((X,\text{seeds at }F)\). For a bounded test the absolute change of expectation is at most the mean conditional \(L^1\) difference. By (2), Cauchy–Schwarz over prefixes and the function property of information, this is at most
\[
 2\sqrt{\ln(p)\,I_j(F)},\qquad I_j(S)=I(W_j;Y_S\mid P_j).
\]
It is zero when \(k=0\).

For any deterministic \(S\subseteq J\) we have \(0\le I_j(S)\le q\) and
\[
 \sum_{j\in J} I_j(S)
 =\sum_{j\in J}\sum_{a=j}^{j+q-1} I(X_a;Y_S\mid P_a)
 \le q I(X;Y_S)\le q|S|\log_p Q.                         \tag{4}
\]
The equality uses the chain rule with the full prefix up to each digit. Each digit occurs at most \(q\) times. The final inequality follows from the size of the range of \(Y_S\).

Now average these deterministic quantities over \(S\) formed by independent inclusions with probability \(\rho\). At one fixed role with \(k>0\), let \(D_j\) count the tuples based at \(j_l=j\) with \(F_{\tau,l}\subseteq S\). Those inclusion events are independent for this \(j,l\) by disjointness, each with probability \(\rho^k\). If there are \(n_j\le K\) tuples there, the mean is \(n_j\rho^k\) and the variance is \(n_j\rho^k(1-\rho^k)\). Monotonicity and (4) give
\[
\begin{aligned}
 \rho^k\sum_\tau I_{j_l}(F_{\tau,l})
 &\le\sum_j\mathbb E_S[D_j I_j(S)]\\
 &\le K\rho^k\sum_j\mathbb E_S I_j(S)
       +q\sum_j\mathbb E_S|D_j-\mathbb E_S D_j|\\
 &\le K\rho^k q\rho N\log_p Q+qN\sqrt{K\rho^k}.
\end{aligned}
\]
In particular the second line bounds the centered term using \(I_j(S)\le q\), allowing arbitrary dependence. Divide by \(KN\rho^k\), apply Cauchy–Schwarz to the square roots over at most \(KN\) tuples and add the changes over roles. This yields (3). \(\square\)

## 3. Modular products and character bounds

Regard \(X\) also as the integer \(\sum_{a<N}X_ap^a\). Define
\[
 w_{j,q}(x)=\frac{[x]_{j+q}-[x]_j}{p^j},\qquad
 e_h(z)=\exp(2\pi i h z).
\]
For rows (1) and arbitrary fixed \(b_i\in\mathbb Z_p\), take one tuple for each \(i\) and \(E_i\le v\le N-q\), with \(j_l=v-e_{il}\). Define the circle points
\[
 z_\tau=p^{-q}w_{v,q}(m_iX+b_i),\qquad
 A_\tau=p^{-q}\left(w_{v,q}(b_i)+\sum_l w_{j_l,q}(a_{il}X)\right)
                \pmod1.
\]
Then
\[
 \operatorname{dist}_{\mathbb T}(z_\tau,A_\tau)\le r p^{-q}.      \tag{5}
\]
Indeed the \(r\) shifted summands have the indicated windows at \(v\). Adding the \(r+1\) residues below \(p^v\) creates a carry between \(0\) and \(r\). Reducing the window sum modulo \(p^q\) accounts for all higher carries. This calculation uses canonical residues even for negative or nonintegral rational \(p\)-adic units.

**Product lemma.** There are variables \(\widetilde A_\tau\) to which (3) applies in place of \(A_\tau\) for arbitrary circle tests bounded by one, with \(Q=p^{qr}\). Given \(X\), each \(\widetilde A_\tau\) has the law of the same scaled sum with its \(r\) windows drawn independently from their respective laws given \(P_{j_l}\), evaluated at the original prefixes.

**Proof.** For fixed \(j_l=j\) each row specifies at most one \(v\). A shared future position \(j'>j\) in two rows would give the same positive difference \(j'-j\) of exponents in them. Thus the sampling hypotheses hold. Use at every start the common vector
\[
 Z_j=(w_{j,q}(X),w_{j,q}(a_2 X),\ldots,w_{j,q}(a_r X)).
\]
Its entries use only \(P_j,W_j\). In role \(l\ge2\) project to component \(l\). In role \(1\) use the first component \(x\) and the test prefix to output
\[
 [a_{i1}x+w_{j_1,q}(a_{i1}[X]_{j_1})]_q .
\]
This equals \(w_{j_1,q}(a_{i1}X)\) by reduction modulo \(p^{j_1+q}\). Hence only the earliest role needs a row-specific coefficient in the test. Perform these same operations on \(Y\) to obtain \(\widetilde A_\tau\). Its conditional law follows from the separate seeds. \(\square\)

**Character lemma.** Fix a finite nonempty set \(\mathcal H\) of nonzero integer frequencies and \(v_*=\max_{h\in\mathcal H}v_p(|h|)\). Choose \(q\ge L>v_*\) and \(0<\alpha<1\). For \(s=j+q-L\), let \(G_j\) be an event determined by \(P_s\) on which every subset of at most \(p^{v_*}\) possible final \(L\)-digit blocks has conditional probability at most \(1-\alpha\) given \(P_s\). Put
\[
 b(j)=\mathbb P(G_j\mid P_j),\qquad
 B_\tau=r^{-1}\sum_{l=1}^r b(j_l),\qquad
 \kappa=\tfrac{\alpha}{2}(1-\cos(2\pi/p^L)).
\]
For each \(h\in\mathcal H\),
\[
 |\mathbb E(e_h(\widetilde A_\tau)\mid X)|
 \le \exp(-\kappa r B_\tau).                              \tag{6}
\]

**Proof.** For one unit \(a=a_{il}\) at \(j=j_l\), the conditional mean of its sampled phase given \(X\) is the original
\(\mathbb E(e_h(p^{-q}w_{j,q}(aX))\mid P_j)\).
Compute this by conditioning first on \(P_s\). That prefix fixes the low \(q-L\) digits in the window and makes the upper \(L\) digits the image of the corresponding input block \(u\) under
\(u\mapsto [au+w_{s,L}(a[X]_s)]_L\), a permutation. Up to a fixed phase the character on the image is \(e_h(u'/p^L)\). Every fiber has size \(p^{v_p(|h|)}\), since equality is congruence modulo \(p^{L-v_p(|h|)}\). This accounts also for \(p\mid h\).

On \(G_j\) the probability of a phase collision for two independent conditional draws is at most \(1-\alpha\), by bounding the sum of squared masses by the largest mass. Distinct phases have angular separation at least \(2\pi/p^L\) in circular distance. The squared modulus of the conditional mean is the mean cosine of the difference, at most \(1-2\kappa\). Its modulus is therefore at most \(1-\kappa\) on \(G_j\), and at most one elsewhere. Averaging to \(P_j\) gives \(1-\kappa b(j)\) as an upper bound. The intercept contributes a phase of modulus one. Multiply the bounds by conditional independence and use \(1-u\le e^{-u}\). In particular \(\kappa\) is independent of \(q\) for fixed \(L,\alpha\). \(\square\)

We will use uniform trigonometric approximation preserving the integral. Convolution with
\(n^{-1}|\sum_{j=0}^{n-1}e_j|^2\) gives such polynomials, real for real input. Indeed this nonnegative kernel integrates to one by character orthogonality and is bounded by \(4/(n|1-e_1(z)|^2)\) away from zero by geometric summation. For a continuous function split the convolution error into a small neighborhood of zero, controlled by uniform continuity, and its complement, where the kernel mass tends to zero. This proves uniform approximation.

## 4. Positive entropy and the circle

Write \(\xi_i\), \(i\ge1\), for the base-\(p\) digits of the representative in \([0,1)\), with terminating expansion at ambiguous points. The shift of these digits represents \(T_p\). Invariance and ergodicity pass to the digit process by taking preimages of events. Write \(\xi_{a:b}\) for the block from \(a\) through \(b\) inclusive, empty if \(b<a\).

The entropy in (B) equals \(\lim_n H(\xi_{1:n})/n\). Here are details from the partition definition. For any finite partition the entropy of its first \(n\) successive labels is subadditive by the chain rule, stationarity and nonnegativity of information. Dividing by \(n\) gives a limit equal to the infimum of the ratios, by cutting into blocks of any fixed size and a bounded remainder. The digit partition is one of these partitions. Conversely any Borel set can be approximated in probability by finite unions of digit cylinders. The approximable sets contain the cylinders, are closed under complements and finite unions by the union bound, and under countable unions by truncation in probability. Cylinders generate the Borel sets. The same approximation applies modulo null sets. Hence a partition label with \(k\) possibilities can be predicted from the first \(l\) digits with error probability \(t\) arbitrarily small, by approximating each atom and breaking ties in a fixed order. Write
\[
 H_p(t)=-t\log_p t-(1-t)\log_p(1-t).
\]
Recording the error flag and the label on error bounds its conditional entropy by \(H_p(t)+t\log_p k\). The chain rule and conditioning on the first \(n+l-1\) digits thus bound the entropy of \(n\) successive labels by
\(H(\xi_{1:n+l-1})+n(H_p(t)+t\log_p k)\).
Let \(n\to\infty\) with \(l\) fixed after dividing by \(n\), then let \(t\to0\). Taking the supremum over partitions proves the equality.

**Conditional atom lemma.** For a stationary ergodic digit process of positive entropy rate,
\[
 \lim_{L\to\infty}\sup_{n\ge0}
 \mathbb E\max_{w\in\mathcal D^L}
 \mathbb P(\xi_{1:L}=w\mid \xi_{L+1:L+n})=0 .             \tag{7}
\]

**Proof.** Let \(T\) be the shift and \(f_{a,n}=\mathbb P(\xi_1=a\mid\xi_{2:n+1})\). For \(m\ge n\) averaging on the coarser partition gives
\(\mathbb E(f_{a,m}-f_{a,n})^2=\mathbb E f_{a,m}^2-\mathbb E f_{a,n}^2\).
These second moments increase to a finite limit, so the functions are Cauchy in \(L^1\). One can choose a subsequence with summable successive \(L^1\) distances, hence summable absolute changes almost surely, giving a limit \(f_a\) also in \(L^1\) by boundedness. The whole sequence converges to it. The limit vector is a probability vector almost surely.

The expected entropy of \((f_{a,n})_a\) is \(H(\xi_{1:n+1})-H(\xi_{1:n})\) by stationarity. These expectations converge to the expected entropy of the limit vector by bounded uniform continuity on the simplex and convergence in probability. Their Cesàro averages telescope to the entropy rate in the limit. Consequently with \(g_n=\sum_a{\bf1}_{\xi_1=a} f_{a,n}\) and \(g=\sum_a{\bf1}_{\xi_1=a} f_a\),
\[
 g_n\to g\text{ in }L^1,\qquad
 \mathbb E g=\lim_n\mathbb E\sum_a f_{a,n}^2
             =\mathbb E\sum_a f_a^2<1 .
\]
The strict inequality holds because with positive probability the limit law is not a point mass. Choose \(b<1\) with \(\mathbb P(g\le b)>0\). The event \(g\circ T^i\le b\) infinitely often is invariant. If it had probability zero the individual indicators would tend to zero almost surely and in mean, violating stationarity. By ergodicity the event has probability one. Thus \(\prod_{i=0}^{L-1}g\circ T^i\to0\) almost surely and in mean.

For fixed \(L\), let \(\pi_{w,n}\) denote the conditional probabilities in (7). The quantities \(\mathbb E\sum_w\pi_{w,n}^2\) are nondecreasing in \(n\), again by conditional averaging. They equal the expected conditional mass of the observed word. Factor that mass from its last digit to its first, conditioning each digit on all later observed digits. Stationarity identifies the factors, giving
\[
 \mathbb E\sum_w\pi_{w,n}^2
 =\mathbb E\prod_{i=1}^L g_{n+L-i}\circ T^{i-1}
 \ \longrightarrow\ \mathbb E\prod_{i=0}^{L-1}g\circ T^i
 \quad(n\to\infty).
\]
The factorization holds on all positive-probability observations. The product error is bounded in mean by the sum of the \(L\) individual \(L^1\) errors. By Cauchy–Schwarz the expected maximum is bounded by the square root of the expected sum of squares. The limiting product therefore supplies one bound for all \(n\), tending to zero with \(L\). \(\square\)

### Proof that (A) implies (B)

If (B) fails, uniform trigonometric approximation and the vanishing of all nonconstant character integrals for Lebesgue probability give a fixed ergodic measure \(\mu\) as in (B), a nonzero \(h\), \(a>0\), and an infinite \(M'\subseteq M\) such that
\[
 |\widehat\mu(hm)|\ge a\quad(m\in M'),\qquad
 \widehat\mu(n)=\int e_n\,d\mu.
\]
Fix \(0<\epsilon<a/6\). Take \(\mathcal H=\{h\}\) and choose \(L>v_*\) so that the supremum in (7) is at most \(\epsilon/(2p^{v_*})\). For every \(N\) take \(z\) with law \(\mu\) and set \(X_j=\xi_{N-j}(z)\) for \(0\le j<N\). For any \(q\ge L\) and \(s=j+q-L\), the last \(L\) input digits of this window are the reverse of \(\xi_{N-s-L+1:N-s}\). Its conditioning prefix \(P_s\) is exactly the reverse of the next \(s\) circle digits. Reversal is bijective on each block, so stationarity and (7) bound the expected maximum of the conditional law by the same quantity. By Markov's inequality, except with probability at most \(\epsilon\) this maximum is at most \(1/(2p^{v_*})\). Use this latter event for \(G_j\). Then (6) holds with \(\alpha=1/2\), and \(\mathbb E b(j)\ge1-\epsilon\).

Choose \(r\ge2\) with \(\exp(-\kappa r/2)\le\epsilon\), then \(q\ge L\) with \(2\pi|h|(r+1)p^{-q}\le\epsilon\), then \(K\) making (3) at most \(\epsilon\) for \(Q=p^{qr}\). Select (1) from \(M'\) and keep all rows fixed henceforth. Use \(b_i=0\). For each tuple, \(\mathbb E(1-B_\tau)\le\epsilon\) implies \(\mathbb P(B_\tau<1/2)\le2\epsilon\). Thus
\[
 |\mathbb E e_h(\widetilde A_\tau)|\le 3\epsilon
\]
by (6), without any independence assumption on the \(b(j)\).

In real place-value order \([X]_{v+q}/p^{v+q}\) is the truncation after \(v+q\) digits of \(T_p^{N-v-q}z\). On the circle,
\[
 z_\tau\equiv m_i[X]_{v+q}/p^{v+q}-[m_i X]_v/p^{v+q}.
\]
The error in replacing \(z_\tau\) by \(m_i T_p^{N-v-q}z\) is at most \(m_i p^{-v-q}+p^{-q}\). Combining invariance, (5) and the Lipschitz constant \(2\pi|h|\) gives
\[
 |\widehat\mu(hm_i)-\mathbb E e_h(A_\tau)|
 \le \epsilon+2\pi|h|m_i p^{-v-q}.
\]
For large \(N\) each row supplies \(N-q-E_i+1\) tuples. The geometric tail in the last bound, summed over all tuples and divided by \(KN\), is \(O(1/N)\) since each \(m_i\) is fixed. Applying (3) to the character and averaging absolute values gives
\[
 a\,\frac{\#\{\tau\}}{KN}
 \le \frac{1}{KN}\sum_{i,v}|\widehat\mu(hm_i)|
 \le \epsilon+O(1/N)+\Delta(K)+3\epsilon.
\]
Letting \(N\to\infty\) yields \(a\le5\epsilon\), impossible. Since the rows came from the infinite failure set itself, this proves full convergence.

### Proof that (B) implies (A)

Failure of (A) gives \(D,R\) and infinitely many \(m\) with
\[
 Dm=\sum_{\nu=1}^{l_m}\sigma_\nu p^{e_\nu},\qquad
 1\le l_m\le R,\quad \sigma_\nu\in\{-1,1\},\quad e_\nu\ge0 . \tag{8}
\]
Use independent digits with probabilities \(1-\theta,\theta\) at \(0,1\), \(0<\theta<1/2\). These can be realized by successive subdivisions of the unit interval in the given proportions. The associated circle law is invariant by stationarity, since ambiguous expansions have probability zero (eventual constant extreme tails have probability zero). An invariant event agrees modulo null sets with an event depending only on the digits after any given finite prefix. It is independent of every cylinder, hence independent of itself by cylinder approximation. This proves ergodicity. Independence gives entropy rate \(H_p(\theta)>0\).

For a circle representative \(z\in[0,1)\), factor \(e_{Dm}(z)\) using (8). Telescoping the product of unit-modulus factors, applying invariance and \(|e_{\pm1}(u)-1|\le 2\pi u\) for \(0\le u<1\), gives
\[
 |\widehat\mu(Dm)-1|\le 2\pi R\mathbb E z
   =2\pi R\theta/(p-1).
\]
Choose \(\theta\) making this less than \(1/2\). The fixed character \(e_D\) contradicts (B) along this infinite set, whether or not \(p\mid D\). \(\square\)

## 5. Cost per digit and entropy

**Cycle lemma.** The minimum \(c\) exists, \(0\le c<U<1\), and any word of length \(w\ge d\) has average cost over its internal starts at least
\[
 c-\frac{p^{d-1}-1}{w-d+1}.                               \tag{9}
\]

**Proof.** Use vertices the words of length \(d-1\) and an edge per \(d\)-word from its prefix to its suffix of length \(d-1\), weighted by its cost. For \(d=1\) these edges are loops at the empty word. A cyclic digit string gives a closed walk. Conversely repeating a closed walk and taking the first digit of each edge label recovers the labels as consecutive \(d\)-words by overlap, even for periods below \(d\). By cutting off simple cycles at repeated vertices, every walk decomposes into simple cycles and a path with at most \(p^{d-1}-1\) edges, with no path edges left for a closed walk. Thus the least periodic mean is the least simple cycle mean. The path remainder costs at least zero, giving (9) for a walk of \(w-d+1\) edges since \(c\le1\).

Every vertex has in-degree and out-degree \(p\). Remove a loop corresponding to a constant word, then decompose the rest into cycles. Indeed removing any cycle preserves balance, and a nonempty balanced finite graph has a cycle by following outgoing edges until a vertex repeats. The total edge mean is \(U\in(0,1)\). Therefore \(c\le U\), and equality would force every cycle in this decomposition, including the chosen loop, to have mean \(U\). A loop has mean zero or one, proving strictness. \(\square\)

In particular \(C(y)\ge c\) for every \(y\), since the factor \((N-d+1)/N\) tends to one.

**Finite entropy estimate.** For \(0<\epsilon<1/4\) there are \(r,q,K\) depending only on \(p,d,B,\epsilon\) such that for any fixed rows as in (1) with the stated separation, for all sufficiently large \(N\),
\[
 \frac1K\sum_i\mathbb E C_N(m_i X+b_i)
 \ge c+(U-c)\frac{H(X)}N-7\epsilon-O(1/N).                  \tag{10}
\]
This holds for every input law and all fixed intercepts, with an error constant independent of both. The constant and length threshold may depend on the selected positions.

**Proof.** Take \(w\ge d\) with the loss in (9) at most \(\epsilon\). For a representative \(z\in[0,1)\) read \(\lfloor p^w z\rfloor\) in exactly \(w\) digits from low to high, padding with zeros, and let \(g(z)\) be the mean cost at the \(w-d+1\) internal starts. All words are equally likely for Lebesgue \(z\), giving \(\int g=U\). Pointwise \(0\le g\le1\) and \(g\ge c-\epsilon\). Construct a continuous \(f\le g\) by setting its value at each partition endpoint to the smaller adjacent value and interpolating linearly back to the two plateau values within disjoint neighborhoods of total length below \(\epsilon\), including the endpoint at zero on the circle. Then
\[
 0\le f\le1,\qquad f\ge c-\epsilon,\qquad \int f\ge U-\epsilon .
\]
Take a real trigonometric polynomial \(P\) within \(\epsilon\) of \(f\) uniformly with constant coefficient \(\int f\), as in Section 3. Let \(\mathcal H\) contain all its nonzero frequencies and \(1\), and let \(A\) be the sum of the moduli of its nonconstant coefficients.

Choose \(L>v_*\) with \(\log_p2+v_*\le\epsilon L/2\). At \(s=j+q-L\) let \(h_s(P_s)\) be the entropy of the conditional \(L\)-digit input law at that specific prefix. Set \(G_j=\{h_s(P_s)\ge\epsilon L\}\). If a set of at most \(p^{v_*}\) possible blocks has outside probability \(t\), the entropy is at most
\(\log_p2+v_*+tL\), by recording the membership bit and using the respective range bounds on the two parts. Hence (6) holds with \(\alpha=\epsilon/2\). Choose \(r\ge2\) making \(A\exp(-\kappa r\epsilon)\le\epsilon\). Take \(q\ge\max(L,w)\) so that \(f\) varies by at most \(\epsilon\) over distances at most \(rp^{-q}\). Finally take \(K\) making (3) at most \(\epsilon\) with \(Q=p^{qr}\). This order is possible because \(\kappa\) was fixed before \(r,q\).

Where \(B_\tau\ge\epsilon\), the conditional expectation of \(P(\widetilde A_\tau)\) given \(X\) differs from its constant coefficient by at most \(\epsilon\), by (6) and the choice of \(r\). Thus the conditional expectation of \(f(\widetilde A_\tau)\) is at least \(U-3\epsilon\) there. Everywhere it is at least \(c-\epsilon\). In combination,
\[
 \mathbb E(f(\widetilde A_\tau)\mid X)
 \ge c-3\epsilon+(U-c){\bf1}_{B_\tau\ge\epsilon}.             \tag{11}
\]

We next count how frequently the entropy can give this improvement. The inequality \(h_s(P_s)/L\le\epsilon+{\bf1}_{G_j}\) gives
\[
 \mathbb E b(j)\ge
 L^{-1}\sum_{a=s}^{s+L-1} H(X_a\mid P_a)-\epsilon,            \tag{12}
\]
by the entropy chain rule. For a particular row and role with offset \(e=e_{il}\), \(s\) runs once through all integers from
\(E_i-e+q-L\) through \(N-L-e\). Every digit \(a\) from \(E_i-e+q-1\) through \(N-L-e\) is counted \(L\) times in (12), since \(s=a-L+1,\ldots,a\) all occur. The omitted end ranges have total length at most \(E_i+q+L\), and each digit entropy is at most one. Summing over \(v\), averaging over roles and rows and dividing by \(N\) gives
\[
 \frac1{KN}\sum_\tau\mathbb E B_\tau
 \ge H(X)/N-\epsilon-O(1/N).
\]
Since \(B_\tau\le\epsilon+{\bf1}_{B_\tau\ge\epsilon}\) and the number of tuples is at most \(KN\),
\[
 \frac1{KN}\sum_\tau\mathbb P(B_\tau\ge\epsilon)
 \ge H(X)/N-2\epsilon-O(1/N).                              \tag{13}
\]

The integer \(\lfloor p^w z_\tau\rfloor\) gives exactly the upper \(w\) digits of the output window in Section 3. Its low-to-high reading starts at \(v+q-w\). In any one row a forbidden start occurs in at most \(w-d+1\) of these words because their starting positions are distinct. Consequently
\[
\begin{aligned}
 \frac1K\sum_i\mathbb E C_N(m_iX+b_i)
 &\ge \frac1{KN}\sum_\tau\mathbb E g(z_\tau)\\
 &\ge \frac1{KN}\sum_\tau\mathbb E f(\widetilde A_\tau)-2\epsilon.
\end{aligned}
\]
The last step uses \(g\ge f\), (5) and the modulus of continuity, then the sampling estimate for \(f\). There are \(KN-O(1)\) tuples as \(N\to\infty\) with the list fixed. Substituting (11) and (13) loses at most another \(3\epsilon+2\epsilon(U-c)+O(1/N)\), proving (10). The intercepts only affected constant phases, translations and the carry bound (5), so the asserted uniformity holds. \(\square\)

## 6. Packing and Hausdorff upper bounds

A length-\(N\) cylinder is a residue class modulo \(p^N\) and has diameter \(p^{-N}\). If \(s\) exceeds the upper box dimension of a set, covering it by occupied cylinders has total \(s\)-cost \(n_Np^{-Ns}\to0\). For countably many pieces with supremum of upper box dimensions below \(s\), choose such covers with costs below \(\gamma2^{-i}\) for piece \(i\ge1\) and arbitrarily small common maximum diameter. Letting \(\gamma\to0\) proves Hausdorff dimension is at most packing dimension. Both are at most one since there are \(p^N\) cylinders.

Suppose (A) holds. Below \(c\) the cycle lemma gives emptiness. For \(\delta\ge c\) take \(\eta>\delta\), choose \(\epsilon\) and then \(r,q,K\) as in (10). Call an ordered list admissible if it has a representation (1) satisfying the selection lemma. Fix one such representation for each admissible list, independently of the point being covered. There are countably many lists since the entries are integers.

For a fixed list and fixed intercept residues modulo \(p^N\), let \(\mathcal X_N\) be the input residues satisfying \(C_N(m_iX+b_i)\le\eta\) for every \(i\). Only residues matter. If this set is nonempty, give it the uniform law. Then \(H(X)=\log_p|\mathcal X_N|\) and (10) gives
\[
 |\mathcal X_N|\le
 p^{N(\eta-c+7\epsilon)/(U-c)+O(1)} .                       \tag{14}
\]
This also bounds the empty count. The error is independent of the intercept residues, even if they vary with \(N\).

For any \(\zeta>0\), cover each \(J_m\) by countably many pieces of upper box dimension at most \(\zeta\), possible by the definition of packing dimension. For a point of \(E_J\), select an admissible list from its infinitely many successful multipliers, and choose one successful intercept for each entry. Select a covering piece for each intercept. Since each limsup is at most \(\delta<\eta\) and the list is finite, there is one integer \(N_0\) such that all the finite costs are at most \(\eta\) for all \(N\ge N_0\). Form groups specified by the list, the indices of the \(K\) pieces and \(N_0\), allowing all witnesses in those pieces. These countably many groups cover \(E_J\). No measurability of the pieces or choice functions is required.

For a fixed nonempty group the number of possible intercept tuples modulo \(p^N\) is at most \(p^{N(K\zeta+o(1))}\) by the upper box bounds on its finitely many pieces. Multiplying by (14) bounds the group's upper box dimension by
\[
 K\zeta+\frac{\eta-c+7\epsilon}{U-c}.
\]
This bounds the packing dimension of the union by its defining infimum. First send \(\zeta\) to zero at fixed \(K\), then \(\eta\downarrow\delta\) and \(\epsilon\downarrow0\). With the ambient bound this gives \(F_B(\delta)\) in both dimensions. For \(c\le\delta\le U\), the comparison with \(\delta/U\) follows from \(c(U-\delta)\ge0\), and the other ranges follow directly. Taking all \(J_m=\{0\}\) covers \(E_\infty\) and its subset \(E_{\rm all}\). When \(0^d\in B\), \(c=0\) by the zero loop.

## 7. Lower bounds by prescribing runs

We give the elementary probability and dimension facts that will be used. For bounded independent identically distributed real variables, the means through \(k^2\) observations deviate from the expectation by more than \(\gamma>0\) with probability at most \(\operatorname{Var}(X_1)/(k^2\gamma^2)\) by the second moment bound and independence. The sum from \(k=K\) onward tends to zero as \(K\to\infty\), so almost surely there are only finitely many such deviations. Taking all \(\gamma=1/l\), \(l\ge1\), gives convergence along squares. Boundedness and \(((k+1)^2-k^2)/k^2\to0\) fill the gaps. For independent uniform digits the cost per digit thus tends to \(U\) almost surely, since within each residue class of starting indices modulo \(d\) the words are disjoint and the indicators are independent with mean \(U\). The missing final \(d-1\) starts do not affect the limit.

If a probability \(\nu\) on \(\mathbb Z_p\) gives a measurable set \(E\) full measure and almost surely
\[
 \liminf_N -N^{-1}\log_p\nu([x]_N+p^N\mathbb Z_p)\ge t,
                                                               \tag{15}
\]
then \(\dim_H E\ge t\). Indeed for \(0<s<t\) a subset of \(E\) of positive measure has cylinder masses at most \(p^{-Ns}\) for all \(N\) beyond a common cutoff, by taking a countable union over cutoffs. A set of positive diameter \(p^{-N}\) meeting that subset is contained in a length-\(N\) cylinder at a point of the subset, by the metric. These are the only positive diameters since the possible distances form a decreasing sequence tending to zero. Singletons in the subset have measure zero. Thus any sufficiently fine countable cover has \(s\)-cost at least the measure of the subset, by replacing its intersecting members with these cylinders or singletons. Let \(s\uparrow t\), with \(t=0\) automatic.

**Run lemma.** Let \(\mathcal M\) be a countable family of positive integers prime to \(p\). Suppose \(y\in\mathbb Z_p\) and \(c'\in[0,1]\) satisfy, for each \(m\in\mathcal M\),
\[
 n C_n(my+k)=nc'+O_m(1)\qquad(n\ge1,\ 0\le k<m,\ k\in\mathbb Z).
                                                               \tag{16}
\]
For \(0\le t\le1\), the set on which
\[
 \lim_{N\to\infty} C_N(mx)=tU+(1-t)c'\quad\text{for all }m\in\mathcal M
                                                               \tag{17}
\]
has Hausdorff dimension at least \(t\).

**Proof.** Build \(x\) from low to high. At stage \(j\ge1\) place \(\lfloor tj\rfloor\) independent uniform digits and then the first \(j-\lfloor tj\rfloor\) digits of \(y\), always restarting at digit zero of \(y\). All free digits are independent across stages. Up to \(N\) positions there are \(O(\sqrt N+1)\) runs since \(J\) completed stages use \(J(J+1)/2\) positions. Rounding loses less than one free digit per stage, and a partial stage has length \(O(\sqrt N+1)\). Thus the number of free digits is \(f_N=tN+O(\sqrt N+1)\), and each occupied cylinder has probability \(p^{-f_N}\).

Fix \(m\). At position \(a\) the incoming carry is \(k=\lfloor m[x]_a/p^a\rfloor\), in \(\{0,\ldots,m-1\}\). For any prefix of length \(n\) of that run, with value \(u\) in low-to-high order, the corresponding output block equals \([mu+k]_n\), by reducing the full product modulo \(p^{a+n}\) and dropping the low \(a\) digits. Thus a copied run, including a partial one, has the cost count (16). For a free run the block map is a permutation modulo \(p^n\) since \(p\nmid m\). Conditional on every preceding input the free output block is therefore uniform. Successive conditioning shows that concatenating all free output blocks gives independent uniform digits for this \(m\).

If \(t>0\), the concatenated free output through \(N\) has \(Uf_N+o(N)\) forbidden starts almost surely by the digit frequency fact. For \(t=0\) its count is zero. Undoing the free joins and inserting copied runs changes the count beyond the internal run counts by at most \(d-1\) per cut or join, since only crossing starts are affected. The copied counts total \((N-f_N)c'+O_m(\sqrt N+1)\). Dividing by \(N\) proves (17) almost surely for each \(m\), hence simultaneously by countability. The limit conditions are measurable by the cylinder definition. Apply (15) to the input law. \(\square\)

For \(0^d\in B\) take \(y=0\), \(\mathcal M=M\). Every \(k\) in (16) has digits eventually zero, uniformly over the finitely many \(k\) for fixed \(m\). Hence \(c'=0\) works. Taking \(t=\min(1,\delta/U)\) gives the desired Hausdorff lower bound already for \(E_{\rm all}\), and hence for \(E_\infty\). Section 6 now proves (A) implies (C) for both dimensions.

## 8. The single test that forces (A)

Assume (8) again, and let \(d=2,\ B=\{(a,a):a\in\mathcal D\}\), so \(U=1-1/p\). Choose independent \(p\)-adic digits \(y_j\) supported on \(0,1\) with probability \(\theta\in(0,1/2)\) of one, and put \(x=Dy\). The density of ones is almost surely \(\theta\). For any fixed \(m\) in (8) the raw coefficient of \(p^j\) in \(mx\) is
\[
 z_j=\sum_{\nu=1}^{l_m}\sigma_\nu y_{j-e_\nu},
\]
where negative indices have digit zero. Nonzero coefficients occur with upper density at most \(R\theta\), since their support is contained in at most \(R\) fixed shifts of the ones.

Normalize with \(k_0=0\) and
\[
 k_{j+1}=\left\lfloor (z_j+k_j)/p\right\rfloor,\qquad
 d_j=z_j+k_j-pk_{j+1}.
\]
Then \(d_j\in\mathcal D\) even for negative \(z_j+k_j\). The weighted sum of the first \(N\) digits equals \(\sum_{j<N}p^jz_j-p^Nk_N\), so the digits indeed give \(mx\). By induction \(|k_j|\le R+1\), since \(|z_j+k_j|\le2R+1\) gives a quotient with floor between \(-R-1\) and \(R+1\). Fix an integer \(b\ge1\) with \(p^b>R+1\). Across \(b\) consecutive zero coefficients the carry becomes \(\lfloor k/p^b\rfloor\) for the incoming \(k\), by iterated integer division with nonnegative remainders. It is now \(0\) or \(-1\). On further zeros it remains there, giving constant digits zero or \(p-1\), respectively.

For \(j\ge b\), a change between \(d_j,d_{j+1}\) requires a nonzero coefficient in \([j-b,j+1]\). Therefore the upper change density is at most \(C_R\theta\) with \(C_R=(b+2)R\), by a finite union of shifts. Whenever the input has density \(\theta\) of ones, the argument works simultaneously for every multiplier in (8). In particular \(x\in E_\infty\) almost surely at \(\delta=C_R\theta\) when this is at most one.

A cylinder at \(y\) of length \(N\) with \(h\) ones has probability \(\theta^h(1-\theta)^{N-h}\). Its negative logarithm divided by \(N\) tends almost surely to \(H_p(\theta)\). If \(N>v_p(D)\), the preimage under multiplication by \(D\) of the length-\(N\) cylinder at \(Dy\) is exactly the length-\((N-v_p(D))\) cylinder at \(y\), since \(v_p(D(y'-y))=v_p(D)+v_p(y'-y)\) for \(y'\ne y\). Thus (15) for the image law gives \(\dim_H E_\infty\ge H_p(\theta)\), also when \(p\mid D\). Since \(H_p(\theta)/\theta\ge\log_p(1/\theta)\), choose \(\theta\) so small that \(C_R\theta<U\) and \(H_p(\theta)>C_R\theta/U\). This violates the asserted upper bound just for the diagonal target. Consequently that upper bound for all \(\delta\) implies (A), and follows from (C). Together with Sections 4 and 7 this proves the equivalence.

## 9. A finite set of prime factors

**Arithmetic lemma.** Suppose the prime factors of the elements of \(M\) all belong to a fixed finite set \(S\) excluding \(p\). Then (A) holds.

**Proof.** The paper cites the finiteness consequence of [J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836, Theorem 1.1, pp. 807–808](https://arxiv.org/pdf/math/0409604#page=2). For \(n\ge 2\), fixed nonzero complex \(a_i\) and a finitely generated subgroup \(\Gamma\) of \((\mathbb C^\times)^n\), only finitely many \(x\in\Gamma\) solve \(\sum_i a_ix_i=1\) with \(\sum_{i\in I}a_ix_i\ne0\) for every nonempty index set \(I\). This specializes the theorem to an algebraically closed field of characteristic zero and a subgroup of finite rank. Here we need only rational coefficients and \(\Gamma=G^n\) for a finitely generated subgroup \(G\le\mathbb Q^\times\). Lean proves this case for every \(n\ge1\) in `rational_unit_finiteness`. For nonzero coefficients it applies `NumberField.finite_setOf_sum_mem_eq_one` over \(\mathbb Q\) from Ralf Stephan’s Subspace-Theorems, included in the package. A zero coefficient would give a vanishing singleton subsum, so in that case the solution set is empty.

If (8) held, delete nonempty zero subsums repeatedly from each representation. The process terminates since length decreases, and \(Dm>0\) leaves at least one term. Restrict to an infinite subfamily with the same remaining length \(n\) and the same ordered signs. Set
\[
 G=\langle S\cup\{p\}\rangle\le\mathbb Q_{>0}^\times,\qquad
 \Gamma=G^n,\qquad a_i=\sigma_i/D,\qquad x_i=p^{e_i}/m .
\]
By unique prime factorization \(\Gamma\) is finitely generated of rank \(n(|S|+1)\). Here \(D\) only enters the coefficients. The coordinates lie in \(G\), division of the reduced representation by \(Dm\) gives the required equation, and deletion gives nondegeneracy. In fact, only finiteness for rational unit equations is needed. Enlarge \(S\cup\{p\}\) by the prime divisors of \(D\) to obtain a fixed finite set \(T\). Then \(u_i=a_ix_i\) are rational \(T\)-units, since their numerators and denominators have no prime factors outside \(T\). They sum to one with no vanishing nonempty subsum. Finiteness of these unit tuples gives finiteness of the original tuples, since \(x_i=u_i/a_i\) with \(a_i\) fixed and nonzero (for \(n=1\) we simply have \(u_1=1\)). But \(v_p(x_1)=e_1\) since \(p\nmid m\), so \(m=p^{v_p(x_1)}/x_1\) is determined by the tuple. This contradicts infinitude. \(\square\)

**Periodic construction.** For each \(B\) there exist costs \(c'\ge c\) approaching \(c\), each with an infinite \(\mathcal M\subseteq M\) and a \(y\) satisfying (16).

**Proof.** Start with a periodic minimizing sequence from the cycle lemma. For arbitrarily large prime lengths \(\ell>\max(S\cup\{d,2\})\), put \(P=p^\ell-1\) and let \(g\) be the largest divisor of \(P\) supported on \(S\). Such prime lengths exist since any finite list of primes omits a prime divisor of its product plus one. If \(s\in S\) divides \(P\), the order of \(p\bmod s\) divides \(\ell\) by division with remainder and is at most \(s-1\) by distinctness of the powers before repetition. Thus it is one. For \(s\mid p-1\) in \(S\),
\[
 P/(p-1)=1+p+\cdots+p^{\ell-1}\equiv\ell\not\equiv0\pmod s.
\]
Consequently \(v_s(P)=v_s(p-1)\) for those primes and \(g\mid p-1\).

Take the first \(\ell\) digits of the minimizing sequence as a low-to-high word. Choose a fixed \(b\) with \(p^b>3(p-1)\), and take \(\ell>b\). Varying the lowest \(b\) digits gives \(p^b\) consecutive integers in \([0,P]\), containing at least three multiples of \(g\). Choose one \(A\) with \(0<A<P\) and \(g\mid A\). Let \(c'\) be the mean cost when this new word is repeated. The original first \(\ell\) starts have total cost \(\ell c+O(1)\) by complete periods and a bounded remainder. Wrapping at \(\ell\) changes at most \(d-1\) starts and modifying the \(b\) digits affects at most \(bd\) cyclic starts. Hence \(c\le c'\le c+O(1/\ell)\).

Put \(H=P/g>1\). All \(m\in M\) are units modulo \(H\), since the full powers of all primes in \(S\) were removed. Infinitely many lie in a single class \(a\bmod H\), defining \(\mathcal M\). Solve \(az\equiv A/g\pmod H\) with \(0<z<H\), possible by invertibility and \(0<A/g<H\). For \(C_0=gz\) we have \(m C_0\equiv A\pmod P\) on this subfamily. Set \(y=-C_0/P\), a \(p\)-adic integer because \(p\nmid P\). For each such \(m\) and incoming carry \(0\le k<m\),
\[
 my+k=-A/P+\left(k-\frac{mC_0-A}{P}\right),\qquad
 -A/P=A\sum_{j\ge0}p^{\ell j}.
\]
The parenthesis is an ordinary integer. The geometric series repeats the word of \(A\), since \(1-p^\ell=-P\). This tail has infinitely many digits above zero and infinitely many below \(p-1\), by the strict endpoint exclusions. Adding an ordinary integer changes only finitely many digits. Indeed beyond a place value larger than its magnitude the sole possible remaining correction is a unit carry or borrow, stopped at the next digit below \(p-1\) or above zero, respectively. Thus for each fixed \(m\) the output agrees with the periodic word past a common finite cutoff obtained by maximizing over all \(m\) carries. The initial digits, the last \(d-1\) starts and the incomplete period contribute bounded errors, proving (16). \(\square\)

By the arithmetic lemma and Section 6 the desired upper bounds hold. For \(c<\delta<U\) use the periodic construction with \(c'<\delta\) and (17) with
\[
 t=\frac{\delta-c'}{U-c'} .
\]
That set is contained in \(E_\infty\) since \(\mathcal M\) is infinite, and its dimension is at least \(t\). Let \(c'\to c\), allowing the subfamily to vary, to obtain the Hausdorff lower bound \((\delta-c)/(U-c)\). At \(\delta\ge U\) use all free digits in (17), for example with any one of the periodic constructions. At \(\delta=c\) the upper bound is zero, sufficient even for an empty set. At \(\delta<c\) every cost is too large. This proves the exact formula for both dimensions of \(E_\infty\).

Finally \(p=3,\ M=\{2^n:n\ge0\}\) satisfy the prime-factor hypothesis with \(S=\{2\}\), including \(m=1\). For \(B=\{0,1\}\) the zero digit is allowed and \(U=1/3\). Part (C) gives \(\min(1,3\delta)\) for both dimensions of both sets. \(\square\)

## 10. Finite consistency checks

The proof above uses no numerical extrapolation. The numerical illustrations in Section 11 of the article use the external script and cover a different set of examples. The additional checks below come from an earlier script, the external script, which is absent from this Lean package. Its probability counts are integers, with floating-point evaluation of logarithms and Fourier products.

* **Fourier samples.** Put \(\Phi_b(t)=\prod_{j\ge1}(3+e_1(t/b^j))/4\). This is the transform of independent bits of bias \(1/4\) at places \(b^{-j}\) by independence and convergence of the digit sums. In base three a doubled bit contributes \(4/9^j\) times that bit. Shifting once multiplies the circle point by three, so the equally mixed transform at integer \(t=h2^k\) is \((\Phi_9(4t)+\Phi_9(12t))/2\). The shifted term is also \((3+e_1(t/3))\Phi_9(4t/3)/4\) by separating the first factor. Truncating any product at \(J\) has error at most \(2\pi|t|/((b-1)b^J)\) for its argument \(t\), by bounding the omitted digit sum. The script reduces phases by integer arithmetic before taking trigonometric functions. It prints maxima for both frequencies \(1,2\) in dyadic blocks through \(512\) and on square indices. Over \(256\le k\le512\) both maxima are below \(3\cdot10^{-9}\), and on the squares in that range below \(6\cdot10^{-10}\).
* **Control.** At frequency two and multiplier \((3^k-1)/2\) the argument has a two-term signed representation. The first \(k\) factors of \(\Phi_3(3^k-1)\) are the conjugate of the first \(k\) factors of \(\Phi_3(1)\), and the rest give \(\Phi_3(1-3^{-k})\). The first product differs from \(\overline{\Phi_3(1)}\) by at most \(\pi3^{-k}\) by the tail bound. The last factor product differs from \(\Phi_3(1)\) by at most \(\pi3^{-k}\), using the digit sum bound \(1/2\). The limiting modulus \(|\Phi_3(1)|^2\) is approximately \(0.39458\).
* **Conditional sampling.** For all 32 fair inputs \((a,b,c,d,e)\) use the ten bits \((a,b,c,d,a,e,b,a\oplus c,d,b\oplus e)\). Use OR and then XOR on adjacent pairs. The script counts seed probabilities from rows with the same original prefix. It enumerates each law after successive replacements for triples with gaps two or three. For each step it computes the \(L^1\) change retaining the first prefix, the change retaining the current prefix, and the information bound in Section 2. All 512 reveal sets are weighted equally. The sum and variance tests use the two equal-gap patterns together, with each mixed-gap pattern in a separate family to preserve disjointness. For the middle role of the equal-gap family with XOR, \(\sum_j\mathbb E_S[D_j I_j(S)]=2.25\) bits and \(\sum_j\mathbb E_S D_j\,\mathbb E_S I_j(S)=2\) bits. This exhibits the dependence handled in (3).
* **Carry checks.** For ternary lengths \(6,9,12\), direct residue enumeration and seven successive doublings with carried digits both count \(3,3,122\) inputs respectively satisfying the digit-two budget \(1/6\) simultaneously for exponents \(0,\ldots,7\). For the binary word \(01\), the minimum simple cycle mean is \(1/2\). Starting at each carry and either alternating phase for \(m=1,7,49\), every cycle after the first state repetition has cost \(1/2\). With \(U=3/4\) the corresponding free proportions at budgets \(1/2,5/8\) are zero and \(1/2\). A separate check tests signed normalization on every eight-bit input with \(D=p,\ m=p^3-1\) for \(p=2,3\).
