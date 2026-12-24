# Invariant curves of exact symplectic maps close to the identity

## Question

Let $F$ be an analytic exact symplectic map of the annulus or the plane that is
$h$-close to the identity, such as the step map of a symplectic integrator with
step $h$. Let $K$ parametrize a closed curve with $F(K(\theta)) \approx K(\theta+\tau)$.
Is there an exact invariant curve near $K$ on which $F$ is the rotation by $\tau$,
with a smallness condition that is uniform in $h$? The theorem below says yes. Its formal proof is
`exists_invariant_curve` in `Geomnum/Dynamics/TwistTheorem.lean`, with explicit constants in
`newton_step` (`TwistNewton.lean`) and Lemma 1 as `exists_strip_solution` (`StripCohomology.lean`).

## Notation

- $S_\rho = \{\theta\in\mathbb C : |\mathrm{Im}\,\theta| < \rho\}$,
  $|f|_\rho = \sup_{S_\rho}|f|$, sup norm on $\mathbb C^2$.
- $\langle f\rangle = \int_0^1 f\,d\theta$, $f^+(\theta) = f(\theta+\tau)$ with $\tau\in\mathbb R$.
- $\Omega(a,b) = a_1b_2 - a_2b_1$.
- $e = (1,0)$ for curves around the annulus and $e = 0$ for closed curves in the plane.
- $M \ge 1$ bounds all data, $C$ is a constant that depends on $M$, $\nu$, $\rho_0$ and $r$ only, not
  on $h$, $K$ or the error. It may grow from line to line.

## Hypotheses

On an open set $V\subset\mathbb C^2$ with $V+e\subset V$, $F: V\to\mathbb C^2$ and
$P: V\to\mathbb C$ are holomorphic, and with $0<h$, $hM\le1$

$$F(z+e)=F(z)+e,\quad P(z+e)=P(z),\quad \Omega(DF\,a,DF\,b)=\Omega(a,b), \tag{1}$$
$$dP(z)v = F_2(z)\,(DF(z)v)_1 - z_2v_1, \tag{2}$$
$$|DF(z)-1|\le hM,\qquad |DF(z)-DF(w)|\le hM|z-w|, \tag{3}$$
$$|\tau|\le hM,\qquad |e^{2\pi i k\tau}-1| \ge \frac{h}{M}|k|^{-\nu},\quad k\in\mathbb Z\setminus\{0\},\ \nu\in\mathbb N. \tag{4}$$

A curve $K$ is *admissible* on $S_\rho$ if it is holomorphic, $K(\theta+1)=K(\theta)+e$, the
closed ball of radius $r$ around $K(\theta)$ lies in $V$, and with $u=K'$, $d = u_1^2+u_2^2$

$$|u|\le M,\quad |d|\ge 1/M,\quad |\langle S\rangle|\ge h/M, \tag{5}$$
$$N = d^{-1}(-u_2,u_1),\qquad S = \Omega(DF(K)N, N^+). \tag{6}$$

$\Omega(u,N)=1$, so $(u,N)$ is a symplectic frame along the curve. $S$ is the shear per step, and
$\langle S\rangle\ne0$ is the twist condition. For $F_0(x,y)=(x+h\alpha(y),y)$ and
$K=(\theta,y_0)$ it reads $S=h\alpha'(y_0)$.

The error is $E = F\circ K-K^+$.

## Small divisors

**Lemma 1.** Let $f$ be holomorphic and 1-periodic on $S_\rho$, $|f|_\rho\le A$,
$\langle f\rangle=0$. There is a holomorphic 1-periodic $g$ on $S_\rho$ with $g^+-g=f$ and
$|g|_{\rho-\delta}\le C\,A\,h^{-1}\delta^{-\nu-1}$ for $0<\delta\le\min(\rho,1)$. If $f$ is real on
$\mathbb R$, so is $g$.

*Proof.* $f_k=\int_0^1 f(\theta)e^{-2\pi ik\theta}d\theta$. Periodicity and Cauchy's theorem move the
path to $\mathrm{Im}\,\theta=\mp\rho'$, $\rho'<\rho$, so $|f_k|\le A e^{-2\pi|k|\rho}$. The series
$\sum_k f_ke^{2\pi ik\theta}$ converges on $S_\rho$ to $f$. Put
$g=\sum_{k\ne0}f_k(e^{2\pi ik\tau}-1)^{-1}e^{2\pi ik\theta}$. By (4),

$$|g|_{\rho-\delta}\le \frac{AM}{h}\sum_{k\ne0}|k|^\nu e^{-2\pi|k|\delta}
\le \frac{2AM}{h}\sum_{k\ge1}\frac{\nu!}{\delta^\nu}e^{-(2\pi-1)k\delta}\le\frac{CA}{h\delta^{\nu+1}},$$

with $x^\nu\le\nu!\,e^x$ for $x=k\delta$ and $\sum_{k\ge1}e^{-k\delta}\le1/\delta$. If $f$ is real on
$\mathbb R$, $\tfrac12(g(\theta)+\overline{g(\bar\theta)})$ solves the same equation with the same bound
and is real. $\square$

**Cauchy.** $|f'|_{\rho-\delta}\le|f|_\rho/\delta$.

## Exactness

**Lemma 2.** $\langle\Omega(u^+,E)\rangle = -\langle E_2E_1'\rangle$.

*Proof.* By (2), $\frac{d}{d\theta}P(K)=(F\circ K)_2(F\circ K)_1'-K_2K_1'$, and $P\circ K$ is
1-periodic, so $\langle(F\circ K)_2(F\circ K)_1'\rangle=\langle K_2K_1'\rangle=\langle K^+_2K_1^{+\prime}\rangle$.
Insert $F\circ K=K^++E$:

$$0=\langle E_2K_1^{+\prime}+K_2^+E_1'+E_2E_1'\rangle
=\langle E_2u_1^+-u_2^+E_1\rangle+\langle E_2E_1'\rangle,$$

where the second term is integrated by parts. $K_2^+$ and $E$ are periodic. $\square$

## Newton step

**Lemma 3.** Let $K$ be admissible on $S_\rho$, $|E|_\rho\le h\varepsilon$,
$0<2\delta<\rho$, $\delta\le1$. With $\kappa=2\nu+4$ there is a holomorphic 1-periodic $\Delta$
on $S_{\rho-2\delta}$ with

$$|\Delta|_{\rho-2\delta}\le C\varepsilon\delta^{-\kappa}, \tag{7}$$

and if the right side of (7) is at most $r$, the error of $K+\Delta$ satisfies

$$|E_{\rm new}|_{\rho-2\delta}\le h\,C\varepsilon^2\delta^{-2\kappa}. \tag{8}$$

*Proof.* Differentiate $F\circ K=K^++E$, and expand $DF(K)N$ in the frame $(u^+,N^+)$:

$$DF(K)u=u^++E', \tag{9}$$
$$DF(K)N=S\,u^++\lambda N^+,\qquad \lambda=\Omega(u^+,DF(K)N)=1-\Omega(E',DF(K)N). \tag{10}$$

(10) uses (1) and (9). Let $E=a\,u^++b\,N^+$, $a=\Omega(E,N^+)$, $b=\Omega(u^+,E)$, and
$\Delta=\xi_1u+\xi_2N$. Then

$$E+DF(K)\Delta-\Delta^+=(a+\xi_1+S\xi_2-\xi_1^+)u^++(b+\xi_2-\xi_2^+)N^++\xi_1E'+\xi_2(\lambda-1)N^+. \tag{11}$$

Lemma 1 gives $\xi_1,\xi_2$ with

$$\xi_2^+-\xi_2=b-\langle b\rangle,\qquad \xi_1^+-\xi_1=a+S\xi_2, \tag{12}$$

where $\xi_2=\xi_2^0+c$ and $c=-\langle a+S\xi_2^0\rangle/\langle S\rangle$ makes the mean of the second right side
zero. The remaining error is

$$E_{\rm new}=\bigl[F(K+\Delta)-F(K)-DF(K)\Delta\bigr]+\xi_1E'+\xi_2(\lambda-1)N^++\langle b\rangle N^+. \tag{13}$$

Bounds, in this order:

1. $|N|_\rho\le C$, $|a|_\rho,|b|_\rho\le Ch\varepsilon$, $|E'|_{\rho-\delta}\le h\varepsilon/\delta$.
2. $S=\Omega(N,N^+-N)+\Omega((DF(K)-1)N,N^+)$ and $|N^+-N|\le\tau|N'|$, so
   $|S|_{\rho-\delta}\le Ch/\delta$.
3. $|\xi_2^0|_{\rho-\delta}\le C\varepsilon\delta^{-\nu-1}$ from Lemma 1. The factor $h$ of $b$ cancels $h^{-1}$.
4. $|c|\le Ch\varepsilon\delta^{-\nu-2}\cdot M/h=C\varepsilon\delta^{-\nu-2}$.
5. $|a+S\xi_2|_{\rho-\delta}\le Ch\varepsilon\delta^{-\nu-3}$, hence
   $|\xi_1|_{\rho-2\delta}\le C\varepsilon\delta^{-2\nu-4}$.
6. $|\Delta|_{\rho-2\delta}\le C\varepsilon\delta^{-2\nu-4}$, which gives (7).
7. $K+\Delta\in V$, and by (3) the bracket in (13) is at most $hM|\Delta|^2$.
8. $|\xi_1E'|\le Ch\varepsilon^2\delta^{-\kappa-1}$ and
   $|\lambda-1|\le Ch\varepsilon/\delta$.
9. $|\langle b\rangle|\le h^2\varepsilon^2/\delta$ from Lemma 2 and step 1.

The sum is (8). $\square$

**Lemma 4.** Let $K,\tilde K$ be curves on $S_\rho$, $\rho\ge\rho_0/2$, with $|K'|,|\tilde K'|\le M$,
$|d|,|\tilde d|\ge1/M$, and $|K-\tilde K|_\rho+|K'-\tilde K'|_\rho\le\eta$. Then
$|\langle S\rangle-\langle\tilde S\rangle|\le Ch\eta$.

*Proof.* $|N-\tilde N|_\rho\le C\eta$, so $|(N-\tilde N)'|\le C\eta$ on $\mathbb R$ by Cauchy with radius
$\rho_0/2$. With $n=N-\tilde N$,
$\Omega(N,N^+-N)-\Omega(\tilde N,\tilde N^+-\tilde N)=\Omega(n,N^+-N)+\Omega(\tilde N,n^+-n)$ is at most
$C\tau\eta$. The terms with $DF-1$ differ by at most $Ch\eta$ by (3). $\square$

## Iteration

**Theorem.** Let $K_0$ be admissible on $S_{\rho_0}$ with the constant $M/2$ in (5),
$\rho_0 \le 1$. There are $\varepsilon_*>0$ and $C$, depending on $M$, $\nu$, $\rho_0$ and $r$ only, such that
$|F\circ K_0-K_0^+|_{\rho_0}\le h\varepsilon$ with $\varepsilon\le\varepsilon_*$ implies: there is a holomorphic $K$ on
$S_{\rho_0/2}$ with

$$F\circ K=K^+,\quad K(\theta+1)=K(\theta)+e,\quad |K-K_0|_{\rho_0/2}\le C\varepsilon,\quad K'\ne0.$$

If $F$ and $K_0$ are real on real arguments, so is $K$.

*Proof.* $\delta_n=\rho_0 2^{-n}/12$, $\rho_{n+1}=\rho_n-3\delta_n\ge\rho_0/2$, $K_{n+1}=K_n+\Delta_n$,
$\sigma=2^{-2\kappa-1}$. Claim: $|E_n|_{\rho_n}\le h\varepsilon\sigma^n$ and $K_n$ is admissible with $M$ and the
ball radius $r/2$. By (8),

$$|E_{n+1}|\le h C\varepsilon^2\sigma^{2n}\delta_n^{-2\kappa}
=h\varepsilon\sigma^{n+1}\cdot\Bigl[C\varepsilon\,\sigma^{-1}(12/\rho_0)^{2\kappa}\,(2^{2\kappa}\sigma)^n\Bigr]\le h\varepsilon\sigma^{n+1}$$

for small $\varepsilon$. By (7) and Cauchy, $|\Delta_n|_{\rho_{n+1}}+|\Delta_n'|_{\rho_{n+1}}\le
C\varepsilon\sigma^n\delta_n^{-\kappa-1}\le C\varepsilon2^{-n}$. The sum over $n$ is at most $C\varepsilon$, so the
ball condition and (5) keep the constant $M$ by Lemma 4 for small $\varepsilon$. $K_n$ converges uniformly on
$S_{\rho_0/2}$, and $|E_n|\to0$. $|d|\ge1/M$ passes to the limit. $\square$

## Source

The scheme follows R. de la Llave, *A tutorial on KAM theory*, sections 3.4 (small divisors) and
6.4 (proof without changes of variables, equations (6.36)-(6.56) and Proposition 6.12),
<https://web.ma.utexas.edu/mp_arc/c/01/01-29.ps.gz>. The uniformity in $h$ and Lemma 2 for curves in the
plane and the annulus are worked out here.
