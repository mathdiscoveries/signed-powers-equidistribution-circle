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
