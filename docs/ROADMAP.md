# Roadmap

The classical theorems a textbook on symplectic geometry and geometric
integration proves, as targets for geomnum. Sources: Arnold, *Mathematical
Methods of Classical Mechanics*; McDuff and Salamon, *Introduction to Symplectic
Topology*; Hairer, Lubich, and Wanner, *Geometric Numerical Integration*;
Leimkuhler and Reich, *Simulating Hamiltonian Dynamics*; Sanz-Serna and Calvo,
*Numerical Hamiltonian Problems*.

Three tiers, ordered by what Mathlib `v4.36.0` already supports.

## Layer 0: linear symplectic algebra and integration on phase space

Provable now. Mathlib carries the symplectic group, matrix determinants, the
integral-curve existence and uniqueness theorems, and Gronwall.

Done:

- `Symplectic A ↔ det A = 1` on the plane (`symplectic_iff_det`).
- Group structure: closure under product, `J² = -1`, `J` symplectic.
- Worked maps: identity, oscillator rotation, shear, non-symplectic scaling.
- Symplectic Euler on the oscillator: unit determinant; exact conservation of
  the modified energy `x² + v² + h x v`.
- Explicit Euler: determinant `1 + h²`, not symplectic for nonzero step.

Open:

- General `Sp(2n,ℝ)`: `det = 1` (Mathlib stops at `IsUnit (det A)`), reciprocal
  eigenvalue pairs, the linear Darboux normal form.
- Stormer-Verlet and implicit midpoint: symplecticity and order.
- Runge-Kutta symplecticity criterion `bᵢaᵢⱼ + bⱼaⱼᵢ − bᵢbⱼ = 0`, Gauss-Legendre
  methods, exact preservation of quadratic first integrals.
- Ge-Marsden no-go: a constant-step method cannot be both symplectic and exactly
  energy-conserving for a non-integrable system unless it is the exact flow.
- Backward error analysis: a symplectic method is the exact flow of a modified
  Hamiltonian; energy near-conservation over exponentially long times.
- Flow group law, smooth dependence on initial data, the variational equation.

## Layer 1: symplectic manifolds

Gated on differential forms `Ω^k(M)` and the exterior derivative `d` on
manifolds. Mathlib `v4.36.0` has `d`, `d² = 0` and pullback only for forms on a
normed space (`Mathlib/Analysis/Calculus/DifferentialForm`), and no wedge
product of forms. The first task is contributing the manifold version to
Mathlib, then building on it.

- A symplectic form is closed and nondegenerate; the manifold has even dimension.
- Darboux's theorem: locally every symplectic manifold is `(ℝ²ⁿ, ω₀)`.
- The cotangent bundle `T*Q` carries the canonical `ω = -dθ`.
- Hamiltonian vector field `X_H` from `ι_{X_H} ω = dH`; existence and uniqueness
  from nondegeneracy.
- The Hamiltonian flow preserves `ω` (Cartan's formula) and `H`; symplectomorphisms.
- Liouville: the flow preserves the volume `ωⁿ / n!`.
- Poisson bracket, Jacobi identity, `ḟ = {f, H}`; Noether's correspondence
  between symmetries and conserved quantities.

## Layer 2: structure-preserving PDE numerics

Research scale. Mathlib's finite-element and PDE analysis is thin. Mimetic and
finite-element exterior calculus discretizations, symplectic-in-time and
multisymplectic schemes. Listed for completeness, not scheduled.
