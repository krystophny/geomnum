# geomnum

[![Lean](https://github.com/krystophny/geomnum/actions/workflows/ci.yml/badge.svg)](https://github.com/krystophny/geomnum/actions/workflows/ci.yml)

Lean 4 proofs about symplectic maps and the integrators that preserve them,
built on Mathlib only.

## Contents

With $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, a real $2\times2$
matrix $A$ is symplectic if $A^\top J A = J$.

[`Geomnum/Symplectic/Linear.lean`](Geomnum/Symplectic/Linear.lean)

| Theorem | Statement |
|---|---|
| `symplectic_iff_det` | $A$ symplectic $\iff \det A = 1$ |
| `symplectic_mul` | products of symplectic matrices are symplectic |
| `J_sq` | $J^2 = -1$ |
| `symplectic_rotation`, `symplectic_shear` | rotations and shears are symplectic |
| `not_symplectic_scaling` | $aI$ is symplectic only if $a^2 = 1$ |

[`Geomnum/Numerics/SymplecticEuler.lean`](Geomnum/Numerics/SymplecticEuler.lean)
treats one step of size $h$ for the oscillator $\dot x = v$, $\dot v = -x$.

| Theorem | Statement |
|---|---|
| `symplecticEuler_symplectic` | symplectic Euler is symplectic |
| `symplecticEuler_modEnergy` | it conserves $x^2 + v^2 + h\,x v$ exactly |
| `explicitEuler_det` | explicit Euler has $\det = 1 + h^2$ |
| `explicitEuler_not_symplectic` | explicit Euler is not symplectic for $h \neq 0$ |

Mathlib's `Matrix.symplecticGroup` proves only that $\det A$ is a unit.

Planned results and what each needs from Mathlib are listed in
[`docs/ROADMAP.md`](docs/ROADMAP.md).

## Build and checks

Lean and Mathlib `v4.16.0`.

```bash
lake exe cache get
lake build
python3 scripts/check_sources.py              # no sorry, admit or axiom; root imports every module
lake env lean --run scripts/CheckAxioms.lean  # only propext, Classical.choice, Quot.sound
```

## License

Apache 2.0, see [`LICENSE`](LICENSE).
