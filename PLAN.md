# Plan

geomnum aims at machine-checked theory for geometric mechanics and its
structure-preserving discretization: ODEs and PDEs, symplectic, Poisson and
metriplectic structures, possibly degenerate and state-dependent, and their
discrete counterparts.

## Scope and structure

- geomnum holds general definitions and theorems with a stable API. Each
  general theorem gets a worked example from the sources below in
  `Geomnum/Examples/`.
- A result from a paper lives in its own repository. That repository pins a
  tagged geomnum release, states the paper's theorem in one file and proves it
  from geomnum. Lemmas that turn out to be general move into geomnum,
  including general results that Mathlib lacks.
- The next piece of general theory is chosen by the paper that needs it.
- Work happens on open subsets $U \subseteq \mathbb{R}^n$ (or normed spaces)
  until Mathlib has differential forms on manifolds.

Sources: Arnold, *Mathematical Methods of Classical Mechanics*. Abraham and
Marsden, *Foundations of Mechanics*. McDuff and Salamon, *Introduction to
Symplectic Topology*. Hairer, Lubich and Wanner, *Geometric Numerical
Integration*. Leimkuhler and Reich, *Simulating Hamiltonian Dynamics*.
Sanz-Serna and Calvo, *Numerical Hamiltonian Problems*. Marsden and West,
*Discrete mechanics and variational integrators*.

## Mathlib v4.36.0 baseline

| Available | Missing |
|---|---|
| `Matrix.symplecticGroup` with $\det A$ a unit | $\det A = 1$ on $\mathrm{Sp}(2n,\mathbb{R})$ |
| `extDeriv` on normed spaces, $d^2 = 0$, pullback | Forms on manifolds, wedge product of forms, Cartan's formula |
| Picard–Lindelöf, integral curves, Gronwall | Flow maps with smooth dependence on initial data |
| Alternating and bilinear forms, `Nondegenerate` | Poisson and metric brackets |

## Layers

Notation: $\omega$ is a 2-form on $U$ with matrix $\Omega(x)$, $\omega_0 =
dq\wedge dp$ with matrix $J$ is the canonical form, and $H, S, C : U \to
\mathbb{R}$ are smooth functions.

**A. Bracket algebra.**

- Poisson: $P(x)$ antisymmetric with the Jacobi identity, equations of motion $\dot x = P\nabla H$, Casimirs $C$ with $P\nabla C = 0$.
- Presymplectic: closed $\omega$ of constant rank with $\ker\omega \neq 0$.
- One-forms $R\,ds + P\,d\theta + Q\,d\varphi - H\,dt$ with $P, Q$ functions of $(s,\rho)$: equations of motion, the exact shift of the angles that removes $R$, the bound of the change of $H$ and, with a common symmetry of $R$ and $H$, the same orbit in $(s,\chi,\rho)$ at another speed (`lagrangeEq_radial_iff`, `lagrangeEq_shift_iff`, `abs_shift_hamiltonian_le`, `radial_same_orbit`).
- Metric: $G(x)$ symmetric positive semidefinite.
- Metriplectic: $\dot x = P\nabla H + G\nabla S$ with $P\nabla S = 0$ and $G\nabla H = 0$, so that $\dot H = 0$ and $\dot S \ge 0$.
- Linear normal forms: $\det A = 1$ on $\mathrm{Sp}(2n)$, eigenvalues in reciprocal pairs, linear Darboux.

**B. Phase-space Lagrangians.** $L(z,\dot z) = \theta(z)\cdot\dot z - H(z)$ for a 1-form $\theta$. Its Euler–Lagrange equations are $\iota_{\dot z}\,\omega = dH$ with $\omega = -d\theta$. Instances: canonical $\theta = p\,dq$, and the guiding-centre Lagrangian of charged-particle motion in a strong magnetic field, where $\omega$ is degenerate in the original coordinates.

**C. Maps preserving a structure.** A map $\Psi : U \to U$ preserves $\omega$ if

$$D\Psi(x)^\top\,\Omega(\Psi(x))\,D\Psi(x) = \Omega(x).$$

Composition, inverse, and conjugation $\chi^{-1}\circ\Psi\circ\chi$ by a coordinate change $\chi$ with $\chi^*\omega_0 = \omega$. The Poisson-map analogue.

**D. Discrete mechanics.**

- Generating functions of types 1–4 with invertible mixed Hessian give symplectic maps.
- A regular discrete Lagrangian $L_d(q_0,q_1)$ defines a map through the discrete Euler–Lagrange equations, and that map preserves the discrete symplectic form. The degenerate case is stated once a target paper fixes its hypotheses.
- Instances: both symplectic Euler variants, Störmer–Verlet, implicit midpoint.
- Runge–Kutta methods: $b_i a_{ij} + b_j a_{ji} = b_i b_j$ for all $i,j$ is sufficient for symplecticity, and necessary for irreducible methods. Gauss–Legendre methods. Exact preservation of quadratic invariants.
- Composition, adjoint methods, and splitting for Poisson systems, which preserves Casimirs.
- Ge–Marsden: if every first integral is a function of $H$, an energy-preserving symplectic one-step map equals the exact flow at a time $\tau(h,H)$.
- A step as a relation between `x` and `y` through stages in a domain (`IsStep`), with a
  unique solution in a ball for small steps. Symmetric methods, and reversible step maps
  $\Psi\circ\rho\circ\Psi = \rho$ (`IsStep.symm`, `reversible_map`).
- A solved step continues to a $C^n$ step map near its initial point, and the map is symplectic
  (`exists_local_step_symplectic`). For stages in a non-canonical chart $\chi$ the step map
  preserves $\chi^*\omega_0$ (`chart_step_symplectic`).
- Implicit midpoint on a Banach space with a bilinear form $\omega$: exactly one step in a ball of
  radius $r$ where $|h|M\le 2r$ and $|h|L<2$, with $M$, $L$ bounds of $f$ and $Df$ on the ball
  (`exists_unique_midpoint`), and a symplectic local step map (`midpointStep_symplectic`).
- Cohomological equation $g(z+\tau) - g(z) = f(z)$ on the strip $|\mathrm{Im}\,z| < \rho$ for
  holomorphic periodic $f$ with mean zero: a solution bounded by $4\nu!\,|f|/(\sigma\delta^{\nu+1})$ on the
  strip of width $\rho-\delta$ if $|e^{2\pi i k\tau} - 1| \ge \sigma|k|^{-\nu}$ (`exists_strip_solution`).
- Moser's twist theorem in a posteriori form (`exists_invariant_curve`, circles of the annulus
  `exists_invariant_circle`, proof in `docs/twist-theorem.md`): a curve with $F(K(\theta)) = K(\theta+\tau) + O(h\varepsilon)$,
  mean shear per step at least $h/M$ and $|e^{2\pi i k\tau} - 1| \ge (h/M)|k|^{-\nu}$ has an invariant
  curve within $C\varepsilon$, for real-analytic exact symplectic $F$ with $|DF - 1| \le hM$. $C$ and the
  bound on $\varepsilon$ do not depend on $h$.
- Invariant circles of reversible maps in a posteriori form (`exists_reversible_circle`, proof in
  `docs/reversible-circles.md`): holomorphic $F$ with $F\circ R\circ F = R$, any finite number of actions, a symmetric
  circle with error $\varepsilon$ and nonzero mean twist has an exactly invariant symmetric circle within $C\varepsilon$.
  No symplectic form is assumed.
- Invariant circles in a family $\Phi_a$ of holomorphic reversible maps (`exists_reversible_circle_family`): if $\Phi_0$
  has a symmetric invariant circle with Diophantine rotation whose neighbours rotate at a different rate, then
  $\Phi_a$ has one within $Ca$ of it for every small $a \ge 0$. `quotient`: $(g(m+\delta)-g(m))/\delta$ is $C^n$ through
  $\delta = 0$, which removes the amplitude from maps scaled around a fixed point.
- Invariant curves of the implicit midpoint rule near a closed orbit of period $T(E)$ of a real-analytic
  Hamiltonian system with one degree of freedom (`exists_midpoint_invariant_curve`): for $T'(E) \ne 0$ and
  every small $h$ with $|e^{2\pi i k h/T} - 1| \ge h\gamma|k|^{-\nu}$ there is a closed invariant curve within
  $Ch^2$ of the orbit. The rule is an exact symplectic map (`HamTube.exists_midpoint_exactMap`), its shear per
  step is $hs + O(h^2)$ (`norm_shear_sub_le`), and $\langle s\rangle = -T'(E)/T^3$ (`mean_twist`).
- The same for real-analytic $H$ on an open set of the $(q,p)$ plane and a $C^2$ family of closed orbits with
  the energy as parameter (`OrbitFamily.exists_invariant_curve`), or one closed orbit whose monodromy is not
  the identity (`exists_invariant_curve_of_monodromy`), with $|H - E| \le Ch^2$ on the curve. The curves are
  real-analytic, and $T'(E) \ne 0$ implies the monodromy condition (`OrbitFamily.monodromy`). The proof uses a global holomorphic extension
  (`exists_global_extension`) and holomorphic solutions of the orbit equation (`exists_complex_curve`).
  The steps in $(0,s)$ that violate the Diophantine condition have measure at most $2\gamma s^2$ for
  $\nu \ge 2$ (`volume_resonant_le`).
- A closed $C^1$ curve without self-intersection and with $x' \ne 0$, in the plane or on a cylinder, keeps this
  property under perturbations that are small in $C^1$ (`Simple.exists_perturbation`). A periodic orbit has no
  self-intersection over its least period (`simple_of_least_period`).
- Step criterion of the implicit midpoint rule for a field with Lipschitz constant $L$: the bound
  $|h|L < 2$ is sharp, and the fixed-point iteration converges with the ratio $|h|L/2$. Newton's method converges
  quadratically for $|h|L_2|y_0 - m| < 2(2 - |h|L)$ (`Numerics.MidpointCriterion`). At an elliptic
  point the linear step is a rotation by $2\arctan(h\omega/2)$ for every $h$, with a relative
  frequency error of at most $(h\omega)^2/12$. It is the derivative of the nonlinear step map
  (`Numerics.MidpointOscillator`). For
  $H = p^2/(2M) + U(q)$ with $U'$ of period $\lambda$ the phase portrait of the step repeats in $p$ with
  the period $2M\lambda/h$, with resonant orbits at $p = Ml\lambda/h$ (`Numerics.StepResonance`).
- Midpoint equations near a singular limit: perturbations that vanish with their Lipschitz constants
  leave the step bound of the limit field (`exists_unique_midpoint_perturbed`).
- Convergence: a local error $Ch^{p+1}$ gives the global error $CTe^{\kappa T}h^p$
  (`global_error`). Order one for $\sum b_i = 1$, order two if also
  $\sum_i b_i\sum_j a_{ij} = 1/2$ and the same for $\hat a$, on compact time intervals and open
  domains (`convergence_order_one`, `convergence_order_two`).
- The classical Runge–Kutta method has the local error $Ch^5$ and order four for $f \in C^4(U)$
  (`rk4_local_error`, `rk4_convergence`). For an oscillator with $x = h\omega$ one step multiplies the
  energy by $1 - x^6/72 + x^8/576$ (`rk4_oscillator`), which after $n$ steps with $x^2 \le 8$ is a loss of
  at most $nx^6/72$ (`rk4_oscillator_iterate`). Restoring an invariant along a direction in which it
  varies keeps the order (`restored_order`).
- Energy over long times: for a symplectic method of order $p \in \{1,2\}$, $f \in C^{2M+3}(U)$
  and numerical orbits in a compact subset of $U$,
  $|H(u_n) - H(u_0)| \le C|h|^p + Cn|h|^{M+1}$ (`energy_drift_one`, `energy_drift_two`). The
  modified energy is $\hat H = (S - \int_0^1 \tfrac12\omega(\gamma,\gamma')\,dt)/h$ with the
  generating function $S$ of the step (`step_exact`) and the Newton interpolation $\gamma$ of the
  numerical orbit (`modEnergyAt_step`, `defect_bound`). For real-analytic $f$ and $M \approx \kappa/|h|$ the
  drift is exponentially small, $|H(u_n) - H(u_0)| \le C|h|^p + Cn\,e^{-\kappa/|h|}$
  (`energy_exponential_one`, `energy_exponential_two`).
- Regularized simple poles: if $\zeta$ has one simple zero $r_0$ in $(a,b)$, then
  $\int_a^b \varphi/(\zeta \pm i\varepsilon) \to \mathrm{PV}\int_a^b \varphi/\zeta \mp i\pi\varphi(r_0)/|\zeta'(r_0)|$
  for $\varepsilon \to 0^+$ (`tendsto_integral_div_add_pos`, `tendsto_principalValue`).
- Remainders with constants that do not depend on the function: second central differences
  (`norm_central_difference_le`), central differences of curves (`norm_symm_sub_le`,
  `norm_symm_add_le`), derivatives of $g\circ f$ (`exists_iteratedFDeriv_comp_bound`), and the
  implicit Gronwall inequality $a_{k+1} \le a_k + \lambda(a_{k+1}+a_k) + \eta$, $\lambda\le 1/2$
  (`implicit_gronwall`).
- A real-analytic function on $\mathbb{R}^n$ extends locally to a holomorphic one on
  $\mathbb{C}^n$ (`exists_complex_extension`).

**E. Flows.** Group law, variational equation, $\Phi_t^*\omega = \omega$, Liouville volume preservation, Noether correspondence. Cartan's formula for forms on normed spaces.

The truncated series $T_K$ of $\dot z = az + b$ deviates from the solution by
at most $\tau^{K+1}/K!\,\|a^K\|\,\|az_0+b\|\,e^{\|a\|\tau}$
(`taylor_error`). For $a = a_0 + a_1$ with $a_0^2 = 0$ every two orders cost
one factor $\|a_1\|$: $\|a^{2m}\| \le (\|a_1\|(2\|a_0\|+\|a_1\|))^m$
(`taylor_error_even`, `taylor_error_odd`).

A scalar equation $\dot y = F(t,y)$ with $|F(t,y)| \le \beta|y| + \alpha$ and $F$
Lipschitz in $y$ on bounded sets has a unique solution on all of $[a,b]$, and
$y(a) \mapsto y(b)$ is an increasing bijection of $\mathbb{R}$
(`exists_solution_of_linearGrowth`, `exists_flow_strictMono_bijective`).

If $F(t,y)$ is only continuous in $t$ and $C^1$ in $y$ with a derivative
continuous in $(t,y)$, the solution at every $t \in [a,b]$, end points included,
is $C^1$ in the initial point and in parameters (`contDiffAt_of_timeC1`).
On a Banach space the solution of $\dot y = g(y)$ is $C^n$ jointly in time, initial point and
parameters if $g$ is $C^n$, for every $1\le n\le\omega$ including real-analytic, up to the end points of
the time interval (`contDiffOn_flow`).
An orbit of a planar system with a first integral $H$ that stays in a compact set
with $f \neq 0$ and $dH \neq 0$ is periodic. On a cylinder it is periodic up to a
deck translation (`ClosedOrbit.exists_period`).

For $H(q,p,a,b)$ with closed orbits at frozen $(a,b)$ the action $J=\oint p\,dq$ has
$dJ = T\,dH - (\oint\partial_a H\,dt)\,da - (\oint\partial_b H\,dt)\,db$ (`FastSlow.fderiv_action`).
If $(a,b)$ is a slow canonical pair, $\{a,b\}=\varepsilon$, then
$|J(t)-J(0)| \le C\varepsilon(1+\varepsilon t)$ in compact sets of closed orbits, by one explicit averaging
step (`FastSlow.action_adiabatic`). The theorem admits the velocity-dependent terms of
guiding-centre Lagrangians (`FastSlow.modulated_of_slowForm`).

**F. Piecewise-smooth Hamiltonians.** $H$ continuous, smooth on both sides of a hypersurface with normal $n$, and the flow $f_\pm = J\nabla H_\pm$ crossing it transversally ($n^\top f_- \neq 0$). Continuity of $H$ gives $\nabla H_+ - \nabla H_- = \beta n$, so the derivative of the flow map jumps by the saltation matrix

$$S = I + \frac{(f_+ - f_-)\,n^\top}{n^\top f_-} = I + \alpha\,J n n^\top, \qquad \alpha = \frac{\beta}{n^\top f_-},$$

and $S^\top J S = J$ because $n^\top J n = 0$.

For any two cell flows that preserve matrix forms $\Omega_\pm$ and a saltation
matrix with $S^\top\Omega_+S = \Omega_-$ at the crossing, the time-$t$ flow
map across the face carries $\Omega_-$ to $\Omega_+$
(`flowMap_preserves_of_orbits`), and so does the composition over a finite
sequence of faces (`chain_preserves_of_orbits`). Transversal crossings do not
accumulate in a compact time interval (`finite_crossings`). For $f = P\nabla H$
with constant $P = \Omega^{-1}$ and $C^2$ Hamiltonians that agree on the faces,
the chain preserves $\Omega$ and $H$ (`canonical_chain_preserves`,
`canonical_chain_energy`), and so is the momentum $(\Omega e)\cdot z$ of a
cyclic direction $e$ (`canonical_chain_momentum`). Orbits of a differentiable
flow through an affine subspace of codimension two, such as an edge, a vertex
or the tangential points of a face, form a null set (`flowOut_null`).
For countably many cells with global $C^1$ flows, the initial points of all
piecewise orbits that reach such a subspace after finitely many transversal
crossings form a null set (`exceptional_null`): near each such orbit the
crossing times are $C^1$ functions of the end point (implicit function
theorem), and a countable subcover of the chain parameters finishes the proof.

**G. Semi-discrete PDEs.** A discrete de Rham complex: matrices for grad, curl and div with $\mathrm{curl}\circ\mathrm{grad} = 0$ and $\mathrm{div}\circ\mathrm{curl} = 0$. Poisson systems $\dot x = P(x)\nabla H$ built on it, such as particle-in-cell Vlasov–Maxwell, where the discrete Gauss law is a Casimir of $P$. Metric terms $G\nabla S$ for collisions, with conservation of particle number, momentum and energy and the H-theorem.

For a first-order operator $Pu = \sum_k P_k\partial_k u$ with constant $P_k$ on an open
$\Omega\subseteq\mathbb{R}^d$, the pairs $(u, Pu)$ in $L^2\times L^2$ form a Hilbert space,
that is $H^1$, $H(\mathrm{curl})$ or $H(\mathrm{div})$ (`graph`, `isClosed_graph`), and
$QP = 0$ holds for weak derivatives (`IsWeak.comp_zero`). On every closed subspace, such as
the space with homogeneous boundary values or a finite element space,
$\int\langle N Pu, Pw\rangle + \langle Mu, w\rangle = \ell(w)$ with uniformly positive
definite $N$, $M$ has exactly one solution (`exists_unique_weak`), and Galerkin solutions are
quasi-optimal (`cea`). For $M = 0$ see `kernel_iff`, `solvable_iff_of_finiteDimensional` and
the Dirichlet problem `exists_unique_dirichlet`. Boundary data are classes modulo the fields with
zero trace, and determine the solution uniquely and continuously (`exists_unique_affine`,
`affine_bound`). Coefficients that degenerate at the boundary are treated in weighted spaces
(`weightedGraph`, `hardy`).

On a bounded planar open set, with any number of holes, every $C^1$ function is $\partial_1a_2 -
\partial_2a_1$ of a $C^1$ field (`exists_curl_eq`).

On a conforming triangular `Mesh` of a planar $\Omega$, piecewise $C^1$ fields whose traces
agree across the interior edges lie in the graph space (`glue_isWeak`), and Green's formula
holds with the boundary edges only (`sum_green`). The lowest-order Lagrange, Nédélec and
Raviart–Thomas elements are conforming (`lagrange_isWeak`, `nedelec_isWeak`,
`raviartThomas_isWeak`), their sequence is exact on a mesh without holes (`exact_of_disk`),
and interpolation by edge circulations commutes with grad and curl (`circ_grad`, `sum_circ`).
On meshes with edges of length at most $h$ and a fixed shape constant, the interpolation
errors for $C^2$ fields are $O(h)$ in $H(\mathrm{curl})$ and $H^1$ (`norm_sub_nedelecPair_le`,
`norm_sub_lagrangePair_le`), and $O(h^2)$ for the values of Lagrange functions
(`lagrange_interp`). Céa's estimate carries the order over to Galerkin solutions.
Modulo gradients every Nédélec field has one representative that vanishes on a spanning tree
of the edges (`Mesh.exists_unique_gauge`), and the curl–curl system on the cotree is uniquely
solvable on a mesh without holes (`Mesh.exists_unique_gauged`).
Inhomogeneous boundary data are classes modulo the fields with zero trace, with Céa's estimate for
forms with and without a zeroth-order term (`cea_affine`, `cea_affine_of_poincare`). On a box, Green's
formula with the boundary term holds for every such operator (`box_green`).

**H. Discrete phase spaces and quantization.** For odd $N$ and prime $p$:

- $\mathbb{Z}_N^{2n}$ with $\langle x,y\rangle = x^\top J y \bmod N$, $\tau = e^{2\pi i/N}$ and Weyl–Heisenberg operators with $W(x)W(y) = \tau^{2^{-1}\langle x,y\rangle}\,W(x+y)$.
- The Weil representation of $\mathrm{Sp}(2n,\mathbb{F}_p)$, which realizes symplectic maps as unitaries $U_A$ with $U_A W(x) U_A^{-1} = W(Ax)$, and the discrete Wigner function.
- Quantized cat maps $A \in \mathrm{SL}(2,\mathbb{Z})$ on the torus, under the parity condition that makes them quantizable, with the same exact conjugation property.
- The Moyal product on polynomials, an exact finite sum $f\star g = \sum_k \frac{1}{k!}\left(\frac{i\hbar}{2}\right)^k \Pi^k(f,g)$ with the Poisson bivector $\Pi$, and the Weyl algebra it defines.
- Strang splitting $e^{hA/2}e^{hB}e^{hA/2} = e^{h(A+B)} + O(h^3)$ for matrices.

**I. Symplectic manifolds.** $\Omega^k(M)$, Darboux, the cotangent bundle with $\omega = -d\theta$, Hamiltonian vector fields, momentum maps, reduction. Blocked until Mathlib has forms on manifolds.

**J. Long-time averages.** For a map $T$ with an invariant probability measure $\mu$ and the averages $A_n g = \frac1n\sum_{k<n} g\circ T^k$:

- Birkhoff: $A_n g \to E[g\,|\,\text{invariant sets}]$ almost everywhere for $g \in L^1$ (`tendsto_birkhoffAverage_condExp`).
- Unique ergodicity on a compact set: $A_n g \to \int g\,d\mu$ uniformly for continuous $g$ (`UniquelyErgodicOn.tendstoUniformlyOn_birkhoffAverage`).
- Products of rotations and strains $z\mapsto e^{i\theta_n}(\sqrt{1+|r_n|^2}\,z+r_n\bar z)$: boundedness for all times if the total angle of a period keeps a distance from $\pi\mathbb Z$ (`norm_le_of_rotation_gap`), exponential growth at first-order resonance (`unstable_of_resonance`), bounds over finitely many steps (`norm_le_of_partial_sums`), and the Kusmin–Landau inequality (`norm_sum_exp_le_of_monotone`).
- Reversible maps $T\rho T = \rho$: averages of observables with $f\circ\rho = -f$ vanish on $\rho$-symmetric invariant sets (`UniquelyErgodicOn.tendsto_average_odd`, `ae_tendsto_average_odd`).
- A periodic orbit is uniquely ergodic, with the mean of its point masses as invariant measure (`uniquelyErgodicOn_periodicOrbit`).
- Diophantine rotations of the torus: the sums $\sum_{k<n}(g - \int g)(x + k\omega)$ stay bounded for $g \in C^n$ with $n > \nu + d$ (`Diophantine.exists_solution`, example `diophantine_sqrt_two`), also along an invariant torus of a map that carries such a rotation (`abs_sum_invariantTorus_le`).
- Nearly odd observables: if $|g(a-y)+g(y)| \le \varepsilon$ on the torus, then $|\langle g\rangle| \le \varepsilon/2$, and the sums along a sequence within $\eta$ of $g(y + k\omega)$ are at most $N(\eta + \varepsilon/2)$ plus a constant (`abs_torusMean_le_of_near_odd`, `abs_sum_le_of_near_quasiperiodic`).
- The transport equation $\omega\cdot\nabla u = g$ on the torus: $\hat g(k) = 2\pi i\,(k\cdot\omega)\,\hat u(k)$, uniqueness, inherited symmetry, a bound of $u-\langle u\rangle$ under a Diophantine condition, no solution at a resonance and no bound uniform in $\omega$ (`transport_coeff`, `transport_unique`, `transport_translate`, `abs_transport_sub_mean_le`, `transport_no_solution`, `transport_not_uniform`).

## Priority: SIMPLE, GORILLA and MEPHIT

The first goal is complete proofs of every exact claim in the papers behind
three codes of the TU Graz plasma group:

- SIMPLE: implicit and semi-implicit symplectic integrators for guiding-centre
  orbits with non-canonical quadrature (JCP 2020, PPCF 2025, NME 2026).
- GORILLA: guiding-centre orbits in piecewise linear fields, a Hamiltonian
  that is only piecewise smooth (PoP 2020 with preprint, EPS 2021, EPS 2022,
  JOSS 2023, PPCF 2025).
- MEPHIT: Fourier finite elements for magnetostatics in curvilinear
  coordinates, magnetic field as differential form and as tensor density
  (CPC 2022, 2016 talk, Varenna 2022).

Each code gets one repository `itpplasma/<code>-formal` that holds a claim
inventory per paper, the paper-specific Lean proofs and the fortsym
derivations. The papers of one code share their algorithm, so one repository
per code avoids duplicated definitions.

### Placement of the building blocks

| Block | Content | Lives in | Used by |
|---|---|---|---|
| Symplectic one-step methods | partitioned Runge–Kutta criterion $b_i\hat a_{ij} + b_j a_{ji} = b_i b_j$, symplectic Euler, Störmer–Verlet, implicit midpoint | geomnum D | SIMPLE |
| Conjugation | a method in non-canonical stages is the canonical method for $H\circ\Phi^{-1}$, pullback of $\omega$ | geomnum C | SIMPLE |
| Cyclic coordinates | a conserved conjugate momentum stays conserved under every (P)RK step | geomnum D | SIMPLE, GORILLA |
| Time reparametrization | same orbits, invariance of $\oint\theta$ on energy surfaces | geomnum E | SIMPLE, GORILLA |
| Affine constant-coefficient ODEs | $e^{\tau a}$, truncated series, RK4 equals the 4th-order Taylor step | geomnum E | GORILLA |
| Piecewise smooth flows | saltation matrix at transversal crossings, measure-zero exceptional sets | geomnum F | GORILLA |
| Discrete de Rham complex on tetrahedra | P1, Nédélec, Raviart–Thomas, $\nabla\times$ P1 $\subset$ divergence-free RT0 | geomnum G | GORILLA, MEPHIT |
| Densities and forms | covariant tensor densities as differential forms, reluctivity density $\nu_{kl} = g_{kl}\nu/\sqrt{g}$ as Hodge operator, metric-free grad, curl and div | geomnum (new layer on normed spaces) | MEPHIT |
| Guiding-centre Lagrangian | $L = \frac{e}{c}A^*_i\dot x^i - H$, canonical form when $A^*_r = 0$, invariance of $v_\parallel^2 - 2U$ | geomnum `Models/GuidingCentre` | SIMPLE, GORILLA |
| Comparison of numerical settings | drift of an invariant after $n$ steps, exponential bounds on marker counts, certificate for the difference of two loss fractions from the same starts | geomnum `Statistics`, D | SIMPLE |
| Implicit function theorem, Lax–Milgram, Neumann series | applications only | Mathlib | all |
| Canonicalizing coordinate ODE, exit time from a tetrahedron, Fourier reduction, linearized ideal MHD | paper-specific | `<code>-formal` | one code each |

### Critical path

1. fortsym export to Lean for symbolic identities. Most exact claims are
   identities (canonical form of the Lagrangian, constraint invariance, Hodge
   star in coordinates, Fourier reduction), so this unblocks the largest
   share.
2. geomnum C: maps preserving a state-dependent $\omega$, pullback and
   conjugation. Needed by SIMPLE and GORILLA.
3. geomnum E and F: affine cell flows and the saltation matrix, then the
   GORILLA symplecticity theorem. No paper proves it yet, so this result has
   the highest value.
4. geomnum D: the partitioned Runge–Kutta criterion and its instances, then
   the SIMPLE theorems with their chart conditions stated explicitly.
5. geomnum G and the density layer, then the MEPHIT theorems.

## Verification chain

A formula from a paper or book enters once, as fortsym input, and a person
compares its rendered LaTeX with the source. fortsym derives identities and
generates code. Each derived identity goes to Lean as a statement with a
certificate (cofactors, inverses, exact coefficients) that the kernel checks.
Generated Lean files are committed, so neither the build nor a registry needs
fortsym. Each generated kernel is tested at random points against fortsym's
exact or interval evaluation of the same expression. For a registry
submission, `Challenge.lean` states the claim in Mathlib terms and is the one
file a person reviews in full.

| Level | Meaning |
|---|---|
| candidate | produced, not checked |
| checked | two independent engines agree, or the generated code passed its differential test |
| proved | Lean kernel, standard axioms only |
| registered | the registry comparator accepts the Challenge/Solution pair |

## Order

1. Priority above, steps 1–5.
2. A and the rest of C, D and E.
3. H. Finite phase spaces, which need no calculus.
4. G beyond tetrahedral elements.
5. I, together with Mathlib.

## Later paper repositories

| Paper result | Uses |
|---|---|
| Variational integrators for degenerate Lagrangians: the projected discrete map preserves the non-canonical form | B, D |
| Metriplectic relaxation of a magnetic field $B$: the magnetic energy decreases and the helicity is conserved when $G B = 0$ | A, G |
| Particle-in-cell Vlasov–Maxwell: antisymmetry, Jacobi identity and Gauss-law Casimir of the semi-discrete bracket | A, G |
| Discrete gravity on triangulations: presymplectic structure of the discrete evolution steps | D |
