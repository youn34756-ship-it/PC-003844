# PC-3844 · Relative mixing of the open brickwork second moment

This argument gives both registered mathematical conclusions. The two proofs compile in Lean 4.35.0. See the verification record in [README.md](README.md).

Belkin, Allen and Clark obtain the sign-block formula for the multiplicative error and give numerical evidence for logarithmic depth on the open line. Heinrich, Haferkamp, Roth and Helsen prove the state-design implication. [Registered problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3844) · [Belkin, Allen and Clark, Appendix A](https://arxiv.org/html/2510.23726v1#A1) · [Heinrich et al.](https://arxiv.org/abs/2510.23719)

## Relationship to prior work

The $q=2$ case of the logarithmic-depth theorem on even open chains overlaps with Theorem 1 of Zixuan He, which covers open qubit chains with either starting parity. The proofs share the reduction of the two-copy Choi comparison to probability ratios in the local swap sectors (§3), the use of prefix parities to express bond updates as alternating Ising heat-bath updates (§4), and the contraction of the log-likelihood oscillation under a single spin flip by changing at most two adjacent Bernoulli resampling laws (§5 and Appendix B). [He, *Logarithmic-depth relative two-designs in ordinary brickwork circuits*, Zenodo v1.0, 30 November 2026](https://doi.org/10.5281/zenodo.24670314)

The depth argument below extends the estimate to local dimensions $q>2$ on the registered even open chains. The contraction estimates use the $q$-dependent conditional probabilities and the decay parameter $\gamma=2q/(q^2+1)$. The other result beyond He's depth theorem is the collision-to-relative-unitary-design implication. A lower bound on the normalized all-zero-input collision excess controls the scale in the uniform channel bound, yielding a power-law bound on the relative unitary two-design error from that collision statistic.

## Exact channel reduction

For $q\ge2$, let $r=1/q$, $J=\operatorname{atanh}r$, and $\gamma=2r/(1+r^2)=\tanh(2J)$. At each site let $\Pi_i^{s_i}=(I+s_i S_i)/2$ be the projector onto local two-copy swap sign $s_i\in\{-1,1\}$. Its rank is $d_{s_i}=q(q+s_i)/2$. The projectors $\Pi_s=\bigotimes_i\Pi_i^{s_i}$ have ranks $D_s=\prod_i d_{s_i}$. Local two-copy Haar twirling is the conditional expectation onto their span by the symmetric and alternating decomposition of two tensor copies.

The first matching covers every site. Its Haar average is a product of bond swap-sector averages. A bond projector of sign $\eta$ is the sum of the two products of site projectors with signs multiplying to $\eta$. Expanding the input bond projectors therefore shows that the first layer depends on $X$ through the traces $\operatorname{Tr}(\Pi_s X)$, and expanding the output projectors puts its range in the span of the $\Pi_s$. Every later layer preserves this span. A bond replaces its two local projectors by a normalized bond projector of their product sign, and each idle site retains its projector. Independence of the gate slots gives the ordered composition of these layer averages. Thus

$$
\Phi_t(X)=\sum_{s,z}\operatorname{Tr}(\Pi_s X)\,K_t(s,z)\frac{\Pi_z}{D_z},
$$

where $K_t(s,z)$ is the transition matrix on swap signs. Haar twirling on a pair replaces the two signs by their dimension-weighted distribution conditioned on their product. Indeed, the pair's two-copy swap is the product of the two single-site swaps, and each of its two eigenspaces is twirled to the normalized projector. The signs on unoccupied sites are unchanged. This gives exactly the alternating parallel conditional resampling with single-site weights $d_{s_i}$. The stationary distribution on the sector $\prod_i s_i=\eta$ is

$$
\pi_\eta(s)=\frac{D_s}{\sum_{\prod z_i=\eta}D_z}.
$$

The full-system Haar twirl replaces the signs by $\pi_\eta$, because the total swap is $\bigotimes_i S_i$. With the registered Choi index order, the Choi matrix of the displayed measure-and-prepare expression is the sum of orthogonal projector blocks $\Pi_z\otimes\Pi_s^{\mathsf T}$ with coefficients $K_t(s,z)/D_z$. Hence the two relative Choi inequalities are exactly

$$
\left|K_t(s,z)/\pi_\eta(z)-1\right|\le\delta
\quad\text{for all }s,z\text{ in each of the two sectors}.
$$

For different sectors both Choi coefficients are zero. The doubled all-zero state lies entirely in the all-plus sign block. The collision ratio $Z_t/Z_H$ therefore equals $K_t(+,+)/\pi_+(+)$, where $+$ denotes the all-plus configuration. This agrees with the sign-block characterization of Belkin, Allen and Clark. [Choi blocks and Haar normalization, equations (59) and (68)](https://arxiv.org/html/2510.23726v1#A1.SS5)

## From swap signs to Ising heat baths

Set $y_0=1$ and $y_i=s_1\cdots s_i$ for $1\le i\le n$. The endpoint $y_n=\eta$ is fixed. The inverse is $s_i=y_{i-1}y_i$. Changing a pair of signs without changing its product resamples the intervening variable $y_i$. The stationary weight is

$$
\pi_\eta(y)\ \propto\ \prod_{i=1}^n(1+r y_{i-1}y_i)
\ \propto\ \exp\left(J\sum_{i=1}^n y_{i-1}y_i\right).
$$

Successive layers update the odd and even free sites of this Ising path in parallel. A block update is a conditional expectation given the opposite parity, hence is a self-adjoint projection in $L^2(\pi_\eta)$. The individual updates in that block are conditionally independent. At site $i$, the probability of a plus spin, given its two neighbors, is

$$
p(a,b)=\frac12+\frac{\gamma}{4}(a+b),\qquad
\mathbb E[y_i\mid a,b]=\frac{\gamma}{2}(a+b).
$$

## A uniform multiplicative upper bound

For a positive function $f$, let $\ell_i(f)$ be the largest difference in $\log f$ between configurations that differ only at $i$, taken in absolute value. Let $L(f)=\max_i\ell_i(f)$. For a block $A$, let $P_A$ be its conditional expectation. Then $\ell_i(P_A f)=0$ for $i\in A$. For $i\notin A$ the following estimate holds with both choices of $h$ specified below.

$$
\ell_i(P_Af)\le \ell_i(f)+\sum_{j\in A:\,|i-j|=1}h(\ell_j(f)).
\tag{1}
$$

To see (1), flip the input spin $i$ first in the argument of $f$ with the conditional distributions held fixed. Each summand in the expectation changes by a factor in $[e^{-\ell_i(f)},e^{\ell_i(f)}]$. Next change the conditional distributions of the at most two updated neighbors, one at a time. Integrate the other sites first. The ratio of the two remaining possible function values lies in $[e^{-\ell_j(f)},e^{\ell_j(f)}]$, since that bound holds before integration with the same weights. Changing the Bernoulli parameter from $p$ to $p'$ changes the log expectation by

$$
F_p(x)-F_{p'}(x),\qquad
F_p(x)=\log(1-p+p e^x),\quad |x|\le\ell_j(f).
$$

For a single flipped neighbor the parameters are adjacent in the ordered list $(1-\gamma)/2,1/2,(1+\gamma)/2$. For the upper adjacent pair, put $s=e^{2J}>1$. The derivative of $F_{(1+\gamma)/2}-F_{1/2}$ at $x$ is

$$
d_s(e^x),\qquad
d_s(u)=\frac{(s^2-1)u}{(1+u)(1+s^2u)},\qquad
r-d_s(u)=\frac{r(su-1)^2}{(1+u)(1+s^2u)}.
$$

For the lower adjacent pair the derivative is $d_s(e^{-x})$. These derivatives are at most $r$ and equal $r$ at only one point, which differs from zero. Thus every nonzero secant from zero has slope of magnitude strictly less than $r$. The secant ratios are continuous at zero with value $\gamma/2<r$ and tend to zero at either infinity, since the difference of the two logarithms is bounded. A maximum is attained, and the two pairs have a common bound $\kappa<r$. This proves (1) with $h(a)=\kappa a$.

Also $d_s(u)\le d_s(1)\max(u,u^{-1})$, since for $u\ge1$ each denominator factor is at least its value at one, and for $u\le1$ each factor is at least $u$ times its value at one. Using $d_s(1)=\gamma/2$ and the mean value theorem in the full interval between zero and $x$ proves (1) with $h(a)=(\gamma/2)e^a a$.

Starting at a fixed configuration, let $f_t$ be the likelihood ratio of its law after $t$ updates relative to $\pi_\eta$. After two updates every configuration is possible. The probability of a final configuration is a product of conditional probabilities, one at each free site, since each site has been updated once and the final configuration determines the intermediate configuration. Changing one final spin affects at most three factors. Each factor is between $(1-\gamma)/2$ and $(1+\gamma)/2$, so its log oscillation is at most $4J$. Also the log of the stationary probability changes by at most $4J$ under a flip. Thus $L(f_2)\le M=16J$.

Each conditional expectation is self-adjoint, so $f_{t+1}=P_A f_t$ at a layer updating $A$. The likelihood ratio $f_t$ is independent of the spins updated at the preceding layer. These are the sites outside $A$, so in (1) the first term vanishes. With $\beta=2\kappa<1$ because $r\le1/2$, the two bounds give

$$
L(f_{t+1})\le\beta L(f_t),
\qquad L(f_{t+1})\le \gamma e^{L(f_t)}L(f_t),\qquad t\ge2.
$$

The geometric bound gives $\sum_{t\ge2}L(f_t)\le M/(1-\beta)$. Iterating the second inequality then yields $L(f_t)\le M\exp(M/(1-\beta))\gamma^{t-2}$. At most $n-1$ spin flips connect any two free configurations. Since $\mathbb E_{\pi_\eta}f_t=1$, for a constant $B_q>0$ independent of $n,t,\eta$,

$$
\left|\log f_t(y)\right|\le B_q n\gamma^t,\qquad
\max_y |f_t(y)-1|\le \exp(B_q n\gamma^t)-1.
\tag{2}
$$

Taking $t\ge2$ with $B_q n\gamma^t\le\delta/2$ proves the logarithmic-depth conclusion, since $e^{\delta/2}-1\le\delta$ for $0<\delta<1$. Rounding $t$ up changes the constant in front of $\log(n/\delta)$ by a fixed amount.

## A matching collision lower estimate

Take the plus endpoint sector and start at all plus. Write $m_i=\mathbb E_{\pi_+}y_i$ and $d_i(k)=\mathbb E_+[y_i(k)]-m_i$. By stationarity, the conditional mean formula gives $|m_i|\le\gamma$ at free sites. The deficits start at $d_i(0)\ge 1-\gamma$ on free sites and vanish at the endpoints. Each update replaces the deficit at an updated site by $\gamma/2$ times the sum of its neighbors' deficits. The other deficits are unchanged. In particular, they stay nonnegative. Induction gives the two estimates

$$
\begin{aligned}
d_i(k)&\ge (1-\gamma)\gamma^k &&(k<i<n-k),\\
d_i(k)&\ge (1-\gamma)(\gamma/2)^k &&(i=1,2,\ n\ge4).
\end{aligned}
$$

For the first estimate, both neighbors of a site in the stated interval lie in the preceding interval. For the second, vertices 1 and 2 are adjacent free vertices, so at least one neighbor contributes the preceding lower bound whenever either vertex is updated.

Let $\nu$ be the unconditioned path law with left endpoint plus and one-step kernel $P(a,b)=(1+rab)/2$. Its increments are independent signs of mean $r$, so $\mathbb E_\nu[y_i]=r^i$ and $\mathbb E_\nu[y_i y_j]=r^{|j-i|}$. Its endpoint is plus with probability $(1+r^n)/2\ge1/2$, and conditioning on that endpoint gives $\pi_+$. For any subset $S$ of free sites and $H=\sum_{i\in S}y_i$, these facts give

$$
\operatorname{Var}_{\pi_+} H
\le \mathbb E_{\pi_+}\big[(H-\mathbb E_\nu H)^2\big]
\le 2\operatorname{Var}_\nu H
\le 2\,\frac{1+r}{1-r}|S|.
$$

The last inequality sums the covariance bound $r^{|j-i|}$ over the chosen sites. For a single spin the variance under $\pi_+$ is at most $1$.

At odd depth $m=2k-1$, the update sequence is a palindrome of self-adjoint projections. Its operator equals $Q^*Q$ for $Q=P_{k-1}\cdots P_0$, by idempotence of the middle projection. With $f_0$ the normalized point density at all plus, the collision excess $f_m(+)-1$ equals $\|Q(f_0-1)\|_{L^2(\pi_+)}^2=\|f_k-1\|_2^2$. Applying Cauchy–Schwarz to $H-\mathbb E_{\pi_+}H$ bounds this excess below by $(\sum_{i\in S}d_i(k))^2/\operatorname{Var}_{\pi_+}H$.

When $m\le n/4$, take $S=\{i:k<i<n-k\}$. Its size is $n-m-2\ge n/4$ for $n\ge4$. When $m>n/4$, take $S=\{1\}$. Substituting the two deficit bounds and the corresponding variance bounds gives a constant $a_q>0$ with

$$
f_m(+)-1\ge
\begin{cases}
a_q n\gamma^{m+1},&m\le n/4,\\
a_q(\gamma/2)^{m+1},&m> n/4.
\end{cases}
\tag{3}
$$

The density $f_0$ is increasing in the coordinatewise spin order, and each conditional expectation preserves increasing functions by coupling the independent Bernoulli draws with the same uniforms. The value of an increasing function at all plus is its maximum. Each extra update can therefore only decrease the likelihood ratio at all plus. Thus (3) also gives a bound for $f_t(+)-1$ with $m$ the first odd integer at or after $t$.

## Anticoncentration implies relative design

Suppose $Z_t/Z_H-1\le\varepsilon<1$, with $\varepsilon>0$. At $n=2$, the first Haar gate is the full-system Haar gate and any positive depth is exact. Depth zero cannot meet the hypothesis for $n\ge2$ because $Z_0=1$ and $Z_H\le1/10$.

Take $n\ge4$ and let $m$ be the first odd depth at or after $t$. If $m\le n/4$, (3) and $m+1\le t+2$ give $n\gamma^t\le \varepsilon/(a_q\gamma^2)$. In the other case $n<4(t+1)$ and (3) gives $\varepsilon\ge a_q(\gamma/2)^{t+2}$. Let $\theta=\log(\gamma)/(2\log(\gamma/2))\in(0,1)$. Then

$$
n\gamma^t\le \bigl(a_q(\gamma/2)^2\bigr)^{-\theta}\,n(\sqrt\gamma)^t\varepsilon^\theta .
$$

The prefactor is bounded uniformly because $n<4(t+1)$ and $\sqrt\gamma<1$. For all $t\ge2$, (2) now bounds the relative error by $C_q\varepsilon^\theta$, after enlarging $C_q$ to bound the exponential on this fixed interval.

At $t=1$ and $n\ge4$, the same scale estimate $n\gamma\le K_q\varepsilon^\theta$ bounds $n$ above by $K_q/\gamma$ and gives $\varepsilon^\theta\ge\gamma/K_q$. In either parity sector each stationary atom is at least $((1-r)/2)^n$, since conditioning can only enlarge the corresponding product atom. This bounds the relative error at those finitely many $n$. Multiplying this bound by $K_q/\gamma$ gives a constant for the desired power-law estimate at depth one. This completes the mathematical argument for the two registered claims.
