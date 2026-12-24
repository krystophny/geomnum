/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ImplicitMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The implicit midpoint rule at an elliptic point

Let `A` be a bounded operator with `A² = -ω²`, `ω > 0`. The flow of `y' = A y` is the rotation
`cos(ω t) + sin(ω t) A/ω`. The implicit midpoint rule with step `h` gives

  `z_n = cos(n θ) z_0 + sin(n θ) A z_0/ω`,  `θ = 2 arctan(h ω/2)`.                          (1)

* `midpointStep_rotation_iff`, `midpointStep_rotation_iterate`: (1), for every real `h`. The orbit is
  bounded by `(1 + ‖A‖/ω) |z_0|` for all `n` (`midpointStep_rotation_bound`).
* `rotationAngle_error`: `(hω)²/12 - (hω)⁴/80 ≤ 1 - θ/(hω) ≤ (hω)²/12` for `hω > 0`, the relative
  frequency error, and `θ < π`.
* `fderiv_isMidpointStep`: the derivative of the step map of a nonlinear field `f` at `z` is the
  step of the linear field `Df((z + Ψ(z))/2)`. At an equilibrium with `Df² = -ω²` it is the rotation
  by `θ` (`fderiv_step_elliptic`).
* `hamiltonianMatrix_sq`: `A² = -(a c - b²)` for the linearized canonical equations with the
  second derivatives `a = H_qq`, `b = H_qp`, `c = H_pp`.
* `exists_elliptic_step`: for a `C²` Hamiltonian of one degree of freedom, a critical point with
  `ω² = H_qq H_pp - H_qp² > 0` and every real `h` there is a local `C¹` step map, and its derivative is the
  rotation by `θ`.
-/

open Set Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `θ = 2 arctan(h ω/2)`. -/
noncomputable def midpointAngle (h ω : ℝ) : ℝ := 2 * Real.arctan (h * ω / 2)

theorem cos_midpointAngle (h ω : ℝ) :
    Real.cos (midpointAngle h ω) = (1 - (h * ω / 2) ^ 2) / (1 + (h * ω / 2) ^ 2) := by
  have : 0 < 1 + (h * ω / 2) ^ 2 := by positivity
  rw [midpointAngle, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp; ring

theorem sin_midpointAngle (h ω : ℝ) :
    Real.sin (midpointAngle h ω) = h * ω / (1 + (h * ω / 2) ^ 2) := by
  have h0 : 0 < 1 + (h * ω / 2) ^ 2 := by positivity
  have h1 : Real.sqrt (1 + (h * ω / 2) ^ 2) * Real.sqrt (1 + (h * ω / 2) ^ 2) =
    1 + (h * ω / 2) ^ 2 := Real.mul_self_sqrt h0.le
  rw [midpointAngle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
    h1]
  ring

/-- **The step is a rotation by `θ`, for every `h`.** -/
theorem midpointStep_rotation_iff {A : E →L[ℝ] E} {ω : ℝ} (hω : ω ≠ 0)
    (hA : ∀ v, A (A v) = -(ω ^ 2) • v) {h : ℝ} {z z' : E} :
    IsMidpointStep A h z z' ↔ z' = Real.cos (midpointAngle h ω) • z +
      (Real.sin (midpointAngle h ω) / ω) • A z := by
  have hD : 1 + (h * ω / 2) ^ 2 ≠ 0 := by positivity
  rw [cos_midpointAngle, sin_midpointAngle]
  have hs : h * ω / (1 + (h * ω / 2) ^ 2) / ω = h / (1 + (h * ω / 2) ^ 2) := by field_simp
  rw [hs, IsMidpointStep, map_smul, map_add]
  constructor
  · intro e
    have e1 := congrArg A e
    simp only [map_add, map_smul, hA] at e1
    refine smul_right_injective E hD ?_
    simp only [smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD]
    linear_combination (norm := module) e + (h / 2) • e1
  · intro e
    have e1 := congrArg A e
    simp only [map_add, map_smul, hA] at e1
    rw [e1]
    nth_rewrite 1 [e]
    match_scalars <;> field_simp <;> ring

/-- **All steps.** -/
theorem midpointStep_rotation_iterate {A : E →L[ℝ] E} {ω : ℝ} (hω : ω ≠ 0)
    (hA : ∀ v, A (A v) = -(ω ^ 2) • v) {h : ℝ} {z : ℕ → E}
    (hz : ∀ n, IsMidpointStep A h (z n) (z (n + 1))) (n : ℕ) :
    z n = Real.cos (n * midpointAngle h ω) • z 0 +
      (Real.sin (n * midpointAngle h ω) / ω) • A (z 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(midpointStep_rotation_iff hω hA).1 (hz n), ih]
    push_cast
    rw [add_mul, one_mul, Real.cos_add, Real.sin_add]
    simp only [map_add, map_smul, hA]
    match_scalars <;> field_simp
    ring

/-- **Stability for every `h`.** -/
theorem midpointStep_rotation_bound {A : E →L[ℝ] E} {ω : ℝ} (hω : 0 < ω)
    (hA : ∀ v, A (A v) = -(ω ^ 2) • v) {h : ℝ} {z : ℕ → E}
    (hz : ∀ n, IsMidpointStep A h (z n) (z (n + 1))) (n : ℕ) :
    ‖z n‖ ≤ (1 + ‖A‖ / ω) * ‖z 0‖ := by
  rw [midpointStep_rotation_iterate hω.ne' hA hz n]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hω]
  have h1 := Real.abs_cos_le_one (n * midpointAngle h ω)
  have h2 := Real.abs_sin_le_one (n * midpointAngle h ω)
  calc _ ≤ 1 * ‖z 0‖ + 1 / ω * (‖A‖ * ‖z 0‖) := by
        gcongr; exact A.le_opNorm _
    _ = _ := by ring

/-- `x - x³/3 ≤ arctan x ≤ x - x³/3 + x⁵/5` for `x ≥ 0`. -/
theorem arctan_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have mono : ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → (∀ t, 0 ≤ g' t) → g 0 = 0 →
      0 ≤ g x := fun g g' hg hg' h0 => by
    rw [← h0]
    exact monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt)
      (fun t => by rw [(hg t).deriv]; exact hg' t) hx
  constructor
  · have := mono (fun t => Real.arctan t - (t - t ^ 3 / 3)) (fun t => 1 / (1 + t ^ 2) - (1 - t ^ 2))
      (fun t => HasDerivAt.sub (Real.hasDerivAt_arctan t) (HasDerivAt.congr_deriv
        (HasDerivAt.sub (hasDerivAt_id t) (HasDerivAt.div_const (hasDerivAt_pow 3 t) 3))
        (by simp))) (fun t => by
          have : 0 < 1 + t ^ 2 := by positivity
          rw [show 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) by field_simp; ring]
          positivity) (by simp)
    linarith
  · have := mono (fun t => t - t ^ 3 / 3 + t ^ 5 / 5 - Real.arctan t)
      (fun t => 1 - t ^ 2 + t ^ 4 - 1 / (1 + t ^ 2))
      (fun t => HasDerivAt.sub (HasDerivAt.congr_deriv (HasDerivAt.add
        (HasDerivAt.sub (hasDerivAt_id t) (HasDerivAt.div_const (hasDerivAt_pow 3 t) 3))
        (HasDerivAt.div_const (hasDerivAt_pow 5 t) 5)) (by simp))
        (Real.hasDerivAt_arctan t)) (fun t => by
          have : 0 < 1 + t ^ 2 := by positivity
          rw [show 1 - t ^ 2 + t ^ 4 - 1 / (1 + t ^ 2) = t ^ 6 / (1 + t ^ 2) by field_simp; ring]
          positivity) (by simp)
    linarith

/-- **Relative frequency error.** -/
theorem rotationAngle_error {h ω : ℝ} (hx : 0 < h * ω) :
    (h * ω) ^ 2 / 12 - (h * ω) ^ 4 / 80 ≤ 1 - midpointAngle h ω / (h * ω) ∧
      1 - midpointAngle h ω / (h * ω) ≤ (h * ω) ^ 2 / 12 ∧
      0 < midpointAngle h ω ∧ midpointAngle h ω < min (h * ω) Real.pi := by
  obtain ⟨h1, h2⟩ := arctan_bounds (x := h * ω / 2) (by positivity)
  set x := h * ω
  have h3 : 0 < Real.arctan (x / 2) := Real.arctan_pos.2 (by positivity)
  have h4 := Real.arctan_lt_pi_div_two (x / 2)
  have h5 : Real.arctan (x / 2) < x / 2 := by
    have := Real.lt_tan h3 h4
    rwa [Real.tan_arctan] at this
  have e : midpointAngle h ω = 2 * Real.arctan (x / 2) := rfl
  rw [e]
  refine ⟨?_, ?_, by positivity, lt_min (by linarith) (by linarith)⟩
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hx]
    nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hx]
    nlinarith

/-- **Linearized step.** -/
theorem fderiv_isMidpointStep {f Ψ : E → E} {h : ℝ} {z : E} {A : E →L[ℝ] E}
    (hΨ : DifferentiableAt ℝ Ψ z) (hstep : ∀ᶠ y in 𝓝 z, IsMidpointStep f h y (Ψ y))
    (hf : HasFDerivAt f A ((1 / 2 : ℝ) • (z + Ψ z))) (v : E) :
    IsMidpointStep A h v (fderiv ℝ Ψ z v) := by
  have hmid : HasFDerivAt (fun y => (1 / 2 : ℝ) • (y + Ψ y))
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + fderiv ℝ Ψ z)) z :=
    HasFDerivAt.const_smul (HasFDerivAt.add (hasFDerivAt_id z) hΨ.hasFDerivAt) _
  have hr := HasFDerivAt.add (hasFDerivAt_id z)
    (HasFDerivAt.const_smul (HasFDerivAt.comp z (g := f) hf hmid) h)
  have hu := hΨ.hasFDerivAt.unique (hr.congr_of_eventuallyEq (hstep.mono fun y hy => hy))
  have := congrArg (fun B : E →L[ℝ] E => B v) hu
  exact this

/-- **Elliptic equilibrium.** The derivative of the step map is the rotation by `θ`. -/
theorem fderiv_step_elliptic {f Ψ : E → E} {h ω : ℝ} {z : E} {A : E →L[ℝ] E} (hω : ω ≠ 0)
    (hA : ∀ v, A (A v) = -(ω ^ 2) • v) (hz : Ψ z = z) (hf : HasFDerivAt f A z)
    (hΨ : DifferentiableAt ℝ Ψ z) (hstep : ∀ᶠ y in 𝓝 z, IsMidpointStep f h y (Ψ y)) (v : E) :
    fderiv ℝ Ψ z v = Real.cos (midpointAngle h ω) • v +
      (Real.sin (midpointAngle h ω) / ω) • A v := by
  refine (midpointStep_rotation_iff hω hA).1 (fderiv_isMidpointStep hΨ hstep ?_ v)
  have : (1 / 2 : ℝ) • (z + Ψ z) = z := by rw [hz]; module
  rwa [this]

/-- The linearized canonical equations `q' = b q + c p`, `p' = -a q - b p`. -/
noncomputable def hamiltonianMatrix (a b c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hamiltonianMatrix_sq {a b c ω : ℝ} (hω : ω ^ 2 = a * c - b ^ 2) (v : ℝ × ℝ) :
    hamiltonianMatrix a b c (hamiltonianMatrix a b c v) = -(ω ^ 2) • v := by
  rw [hω]
  ext <;> simp [hamiltonianMatrix] <;> ring

/-- `1 - (h/2) A` is invertible for `A² = -ω²` and every real `h`. -/
theorem isUnit_one_sub_of_sq {A : E →L[ℝ] E} {ω : ℝ} (hA : ∀ v, A (A v) = -(ω ^ 2) • v) (h : ℝ) :
    IsUnit (1 - (h / 2) • A) := by
  have hD : 1 + (h * ω / 2) ^ 2 ≠ 0 := by positivity
  refine ⟨⟨1 - (h / 2) • A, (1 + (h * ω / 2) ^ 2)⁻¹ • (1 + (h / 2) • A), ?_, ?_⟩, rfl⟩ <;>
  · ext v
    simp only [mul_apply_eq_comp, sub_apply, add_apply, smul_apply, one_apply_eq_self, map_smul, map_add, map_sub, hA]
    match_scalars <;> field_simp <;> ring

/-- The canonical field `(∂_p H, -∂_q H)` of one degree of freedom. -/
noncomputable def canonicalField (H : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H y (0, 1), -fderiv ℝ H y (1, 0))

/-- The second derivative `D²H(y)(u, v)`. -/
noncomputable def hess (H : ℝ × ℝ → ℝ) (y u v : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ H) y u v

theorem hasFDerivAt_canonicalField {H : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H y) :
    HasFDerivAt (canonicalField H) (hamiltonianMatrix (hess H y (1, 0) (1, 0))
      (hess H y (1, 0) (0, 1)) (hess H y (0, 1) (0, 1))) y := by
  have h1 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) y) y :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs : hess H y (0, 1) (1, 0) = hess H y (1, 0) (0, 1) :=
    (hH.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have h2 : ∀ v, HasFDerivAt (fun y => fderiv ℝ H y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ H) y)) y := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y h1
  refine HasFDerivAt.congr_fderiv (HasFDerivAt.prodMk (h2 (0, 1)) (HasFDerivAt.neg (h2 (1, 0)))) ?_
  have e : ∀ u v : ℝ × ℝ, fderiv ℝ (fderiv ℝ H) y u v =
      u.1 * hess H y (1, 0) v + u.2 * hess H y (0, 1) v := fun u v => by
    have : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    rfl
  refine ContinuousLinearMap.ext fun u => ?_
  ext
  · show fderiv ℝ (fderiv ℝ H) y u (0, 1) = _
    rw [e]; simp [hamiltonianMatrix]; ring
  · show -fderiv ℝ (fderiv ℝ H) y u (1, 0) = _
    rw [e, hs]; simp [hamiltonianMatrix]; ring

/-- **Linear stability at an elliptic point for every `h`.** -/
theorem exists_elliptic_step {H : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H y)
    (hy : canonicalField H y = 0) {ω : ℝ} (hω : 0 < ω) (hω2 : ω ^ 2 =
      hess H y (1, 0) (1, 0) * hess H y (0, 1) (0, 1) - hess H y (1, 0) (0, 1) ^ 2) (h : ℝ) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ, Ψ y = y ∧ ContDiffAt ℝ 1 Ψ y ∧
      (∀ᶠ x in 𝓝 y, IsMidpointStep (canonicalField H) h x (Ψ x)) ∧
      ∀ v, fderiv ℝ Ψ y v = Real.cos (midpointAngle h ω) • v + (Real.sin (midpointAngle h ω) / ω) •
        hamiltonianMatrix (hess H y (1, 0) (1, 0)) (hess H y (1, 0) (0, 1))
          (hess H y (0, 1) (0, 1)) v := by
  have hd := hasFDerivAt_canonicalField hH
  have hsq := hamiltonianMatrix_sq hω2
  have hf : ContDiffAt ℝ 1 (canonicalField H) y := by
    have h1 := hH.fderiv_right (m := 1) (by norm_num)
    exact (h1.clm_apply contDiffAt_const).prodMk (h1.clm_apply contDiffAt_const).neg
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_local_midpointStep_of_isUnit (z := y) (m := y) (h := h)
    one_ne_zero hf (by rw [hy]; simp) (by rw [hd.fderiv]; exact isUnit_one_sub_of_sq hsq h)
  have h0 : Ψ y = y := by rw [h1]; module
  exact ⟨Ψ, h0, h2, h3,
    fderiv_step_elliptic hω.ne' hsq h0 hd (h2.differentiableAt one_ne_zero) h3⟩

end Geomnum
