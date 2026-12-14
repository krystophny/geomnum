# geomnum

[![Lean](https://github.com/krystophny/geomnum/actions/workflows/ci.yml/badge.svg)](https://github.com/krystophny/geomnum/actions/workflows/ci.yml)

Symplectic geometry and structure-preserving numerics in Lean 4, on top of
Mathlib. Crisp classical mathematics, machine-checked, zero `sorry`.

The library stands alone: it depends on Mathlib only and never on any
credence or many-valued logic. A separate project (`cred`) consumes geomnum
and overlays a graded "how structure-preserving" status on its theorems; the
dependency runs one way, geomnum to Mathlib, cred to geomnum.

## What is here now (Layer 0)

Everything provable against Mathlib `v4.16.0` without differential forms.

- `Geomnum/Symplectic/Linear.lean`: the canonical form `J = (0,1;-1,0)`, the
  symplectic predicate `Aᵀ J A = J`, and the sharp characterization
  `symplectic_iff_det : Symplectic A ↔ det A = 1` for `2×2` real matrices
  (`Sp(2,ℝ) = SL(2,ℝ)`). Closure under product, `J² = -1`, and worked maps:
  identity, oscillator rotation, shear, and a non-symplectic scaling witness.
- `Geomnum/Numerics/SymplecticEuler.lean`: the harmonic oscillator
  `x' = v, v' = -x` under two one-step methods. Symplectic Euler has unit
  determinant (`symplecticEuler_symplectic`) and conserves the modified energy
  `x² + v² + h x v` exactly (`symplecticEuler_modEnergy`), the backward-error
  invariant behind long-time stability. Explicit Euler has determinant `1+h²`
  and is not symplectic for any nonzero step (`explicitEuler_not_symplectic`).

Mathlib's `Matrix.symplecticGroup` covers the general `2n × 2n` group but proves
only `IsUnit (det A)`. The plane gives the exact `det A = 1`, which the numerics
build on.

## Roadmap

The full textbook catalog and what blocks each tier is in
[`docs/ROADMAP.md`](docs/ROADMAP.md). Symplectic geometry on manifolds (Darboux,
Hamiltonian vector fields, Poisson brackets, Liouville) waits on differential
forms and the exterior derivative, which Mathlib `v4.16.0` does not yet carry.

## Build

```bash
lake exe cache get   # fetch the Mathlib build cache
lake build
python3 scripts/check_sources.py                  # sorry, admit, axiom, imports
lake env lean --run scripts/CheckAxioms.lean      # standard axioms only
```

Toolchain: Lean `v4.16.0` with Mathlib `v4.16.0`.

## License

Apache 2.0, matching Mathlib and the Lean ecosystem. See [`LICENSE`](LICENSE).
