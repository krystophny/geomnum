/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Symplectic.Linear

/-!
# Structure preservation of one-step integrators for the harmonic oscillator

The harmonic oscillator `x' = v, v' = -x` (Hamiltonian `H = (x²+v²)/2`) is the
standard testbed for geometric integration (Hairer-Lubich-Wanner,
*Geometric Numerical Integration*).

Two one-step methods at step `h`:

* **Symplectic (semi-implicit) Euler**: matrix `(1, h; -h, 1-h²)`, determinant `1`.
  It is symplectic, so it preserves phase volume exactly. It does **not** preserve
  the true energy, but it preserves a *modified* energy `x² + v² + h x v` exactly
  (`symplecticEuler_modEnergy`). This is the backward-error mechanism behind the
  long-time stability of symplectic integrators, here in closed form.

* **Explicit (forward) Euler**: matrix `(1, h; -h, 1)`, determinant `1+h²`. For any
  nonzero step it is not symplectic and inflates phase volume.

## Main results

* `symplecticEuler_symplectic`, `symplecticEuler_det`
* `symplecticEuler_modEnergy` : exact conservation of the modified energy
* `explicitEuler_det`, `explicitEuler_not_symplectic`
* `euler_comparison` : the two schemes side by side at `h = 1`
-/

namespace Geomnum

open Matrix

/-! ## Symplectic Euler -/

/-- Symplectic (semi-implicit) Euler step matrix for `x' = v, v' = -x` at step `h`:
    `(1, h; -h, 1-h²)`. -/
def symplecticEuler (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, h; -h, 1 - h ^ 2]

/-- The symplectic Euler step has unit determinant. -/
theorem symplecticEuler_det (h : ℝ) : (symplecticEuler h).det = 1 := by
  rw [symplecticEuler, Matrix.det_fin_two_of]; ring

/-- The symplectic Euler step preserves the canonical symplectic form. -/
theorem symplecticEuler_symplectic (h : ℝ) : Symplectic (symplecticEuler h) := by
  rw [symplectic_iff_det, symplecticEuler_det]

/-- Symplectic Euler as a map on the phase plane `(x, v)`. -/
def symplecticEulerStep (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + h * z.2, -h * z.1 + (1 - h ^ 2) * z.2)

/-- The modified energy `x² + v² + h x v` exactly conserved by symplectic Euler. -/
def modEnergy (h : ℝ) (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2 + h * z.1 * z.2

/-- Symplectic Euler conserves the modified energy exactly, at every step `h`.
    The true energy `x² + v²` is only conserved up to `h`; this nearby quadratic
    form is invariant on the nose, which is why the discrete orbit stays bounded. -/
theorem symplecticEuler_modEnergy (h : ℝ) (z : ℝ × ℝ) :
    modEnergy h (symplecticEulerStep h z) = modEnergy h z := by
  simp only [modEnergy, symplecticEulerStep]; ring

/-! ## Explicit Euler -/

/-- Explicit (forward) Euler step matrix for `x' = v, v' = -x` at step `h`:
    `(1, h; -h, 1)`. -/
def explicitEuler (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, h; -h, 1]

/-- The explicit Euler step determinant is `1 + h²`: phase volume inflates. -/
theorem explicitEuler_det (h : ℝ) : (explicitEuler h).det = 1 + h ^ 2 := by
  rw [explicitEuler, Matrix.det_fin_two_of]; ring

/-- For any nonzero step the explicit Euler matrix is not symplectic. -/
theorem explicitEuler_not_symplectic {h : ℝ} (hh : h ≠ 0) :
    ¬ Symplectic (explicitEuler h) := by
  rw [symplectic_iff_det, explicitEuler_det]
  intro hdet
  have : h ^ 2 = 0 := by linarith
  exact hh (by nlinarith [this])

/-- Side-by-side at `h = 1`: symplectic Euler preserves the structure (determinant
    `1`); explicit Euler does not (determinant `2`). -/
theorem euler_comparison :
    Symplectic (symplecticEuler 1) ∧ ¬ Symplectic (explicitEuler 1) :=
  ⟨symplecticEuler_symplectic 1, explicitEuler_not_symplectic one_ne_zero⟩

end Geomnum
