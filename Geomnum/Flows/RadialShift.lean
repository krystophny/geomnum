/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.RadialComponent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exact removal of the radial component by a shift of the angles

Notation of `Geomnum.Flows.RadialComponent`. The map

  `Φ(s, θ, φ, ρ) = (s, θ - R Q_ρ / D₀, φ + R P_ρ / D₀, ρ)`

satisfies `Φ^*(P dθ + Q dφ) = R ds + P dθ + Q dφ` up to an exact differential, without a
remainder. Its Jacobian determinant is `D / D₀`.

* `radialForm_eq_pullback`, `lagrangeEq_shift_iff`: `v` solves the equations of motion with `R`
  and `K ∘ Φ` iff `DΦ v` solves the equations without `R` for `K`.
* `shift_bijective`: for bounded `R` and `D / D₀ > 0` the map is a bijection of the angle plane on
  every surface `(s, ρ) = const`.
* `exists_shift_hamiltonian`: the Hamiltonian `K` with `K ∘ Φ = H` exists and is `C²`.
* `abs_shift_hamiltonian_le`: with `v₀ˢ` the velocity along `s` for `R = 0`, the Hamiltonian in
  the shifted angles differs from `H` by at most `|R| max |v₀ˢ|`, the maximum over the segment of
  the shift.
* `abs_shift_hamiltonian_add_le`: the difference is `-R v₀ˢ` up to `(M/2) |σ|²`, where `σ` is the
  shift and `M` a Lipschitz constant of the derivative of `H` on the segment.
-/

open Filter Topology Set

namespace Geomnum

variable {R H K : (Fin 4 → ℝ) → ℝ} {P Q : ℝ × ℝ → ℝ} {z v : Fin 4 → ℝ}

/-- Shift direction: `(-Q_ρ, P_ρ) / D₀`. -/
noncomputable def shiftA (P Q : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := -pdRho Q u / det₀ P Q u

/-- See `shiftA`. -/
noncomputable def shiftB (P Q : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := pdRho P u / det₀ P Q u

/-- The shift of the angles. -/
noncomputable def angleShift (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  z + R z • ![0, shiftA P Q (z 0, z 3), shiftB P Q (z 0, z 3), 0]

lemma shift_direction {u : ℝ × ℝ} (hD : det₀ P Q u ≠ 0) :
    shiftA P Q u * pdS P u + shiftB P Q u * pdS Q u = -1 ∧
      shiftA P Q u * pdRho P u + shiftB P Q u * pdRho Q u = 0 := by
  have h := hD
  unfold det₀ at h
  unfold shiftA shiftB
  constructor
  · field_simp; unfold det₀; ring
  · field_simp; ring

lemma contDiffAt_pd {n : ℕ} {u : ℝ × ℝ} (hP : ContDiffAt ℝ (n + 1 : ℕ) P u) :
    ContDiffAt ℝ n (pdS P) u ∧ ContDiffAt ℝ n (pdRho P) u := by
  have h : ContDiffAt ℝ n (fderiv ℝ P) u := hP.fderiv_right (by norm_cast)
  exact ⟨h.clm_apply contDiffAt_const, h.clm_apply contDiffAt_const⟩

lemma contDiffAt_shift {n : ℕ} {u : ℝ × ℝ} (hP : ContDiffAt ℝ (n + 1 : ℕ) P u)
    (hQ : ContDiffAt ℝ (n + 1 : ℕ) Q u) (hD : det₀ P Q u ≠ 0) :
    ContDiffAt ℝ n (shiftA P Q) u ∧ ContDiffAt ℝ n (shiftB P Q) u := by
  obtain ⟨p1, p2⟩ := contDiffAt_pd hP
  obtain ⟨q1, q2⟩ := contDiffAt_pd hQ
  have hd : ContDiffAt ℝ n (det₀ P Q) u := (p1.mul q2).sub (p2.mul q1)
  exact ⟨q2.neg.div hd hD, p2.div hd hD⟩

lemma contDiffAt_angleShift {n : ℕ} (hR : ContDiffAt ℝ n R z)
    (hP : ContDiffAt ℝ (n + 1 : ℕ) P (z 0, z 3)) (hQ : ContDiffAt ℝ (n + 1 : ℕ) Q (z 0, z 3))
    (hD : det₀ P Q (z 0, z 3) ≠ 0) : ContDiffAt ℝ n (angleShift R P Q) z := by
  obtain ⟨hA, hB⟩ := contDiffAt_shift hP hQ hD
  have hA' : ContDiffAt ℝ n (fun y : Fin 4 → ℝ => shiftA P Q (y 0, y 3)) z :=
    ContDiffAt.comp (g := shiftA P Q) z hA srL.contDiff.contDiffAt
  have hB' : ContDiffAt ℝ n (fun y : Fin 4 → ℝ => shiftB P Q (y 0, y 3)) z :=
    ContDiffAt.comp (g := shiftB P Q) z hB srL.contDiff.contDiffAt
  refine contDiffAt_id.add (hR.smul (contDiffAt_pi.2 fun i => ?_))
  fin_cases i
  · exact contDiffAt_const
  · exact hA'
  · exact hB'
  · exact contDiffAt_const

/-- The exact differential in the pullback is that of `-(P σ_θ + Q σ_φ)`. -/
noncomputable def shiftGauge (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  -((P (z 0, z 3) * shiftA P Q (z 0, z 3) + Q (z 0, z 3) * shiftB P Q (z 0, z 3)) * R z)

/-- Derivative of the shift. -/
lemma fderiv_angleShift (hR : DifferentiableAt ℝ R z)
    (hP : ContDiffAt ℝ 2 P (z 0, z 3)) (hQ : ContDiffAt ℝ 2 Q (z 0, z 3))
    (hD : det₀ P Q (z 0, z 3) ≠ 0) (w : Fin 4 → ℝ) :
    fderiv ℝ (angleShift R P Q) z w = w + fderiv ℝ R z w • ![0, shiftA P Q (z 0, z 3),
        shiftB P Q (z 0, z 3), 0] + R z • ![0, fderiv ℝ (shiftA P Q) (z 0, z 3) (w 0, w 3),
        fderiv ℝ (shiftB P Q) (z 0, z 3) (w 0, w 3), 0] := by
  obtain ⟨hA, hB⟩ := contDiffAt_shift (n := 1) hP hQ hD
  have hA' : HasFDerivAt (fun y : Fin 4 → ℝ => shiftA P Q (y 0, y 3)) _ z :=
    HasFDerivAt.comp (g := shiftA P Q) z (hA.differentiableAt (by norm_num)).hasFDerivAt
      srL.hasFDerivAt
  have hB' : HasFDerivAt (fun y : Fin 4 → ℝ => shiftB P Q (y 0, y 3)) _ z :=
    HasFDerivAt.comp (g := shiftB P Q) z (hB.differentiableAt (by norm_num)).hasFDerivAt
      srL.hasFDerivAt
  have hv : HasFDerivAt (fun y : Fin 4 → ℝ =>
      (![0, shiftA P Q (y 0, y 3), shiftB P Q (y 0, y 3), 0] : Fin 4 → ℝ))
      (ContinuousLinearMap.pi ![0, (fderiv ℝ (shiftA P Q) (z 0, z 3)).comp srL,
        (fderiv ℝ (shiftB P Q) (z 0, z 3)).comp srL, 0]) z := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasFDerivAt_const (0 : ℝ) z
    · exact hA'
    · exact hB'
    · exact hasFDerivAt_const (0 : ℝ) z
  have h : HasFDerivAt (angleShift R P Q) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)
      + (R z • ContinuousLinearMap.pi ![0, (fderiv ℝ (shiftA P Q) (z 0, z 3)).comp srL,
          (fderiv ℝ (shiftB P Q) (z 0, z 3)).comp srL, 0]
        + (fderiv ℝ R z).smulRight
          (![0, shiftA P Q (z 0, z 3), shiftB P Q (z 0, z 3), 0] : Fin 4 → ℝ))) z :=
    (hasFDerivAt_id z).add (hR.hasFDerivAt.smul hv)
  rw [h.fderiv]
  ext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **Exact removal of the radial component.** -/
theorem radialForm_eq_pullback (hR : DifferentiableAt ℝ R z)
    (hP : ContDiffAt ℝ 2 P (z 0, z 3)) (hQ : ContDiffAt ℝ 2 Q (z 0, z 3))
    (hD : det₀ P Q (z 0, z 3) ≠ 0) :
    radialForm R P Q z = (radialForm 0 P Q (angleShift R P Q z)).comp
      (fderiv ℝ (angleShift R P Q) z) + fderiv ℝ (shiftGauge R P Q) z := by
  obtain ⟨hA, hB⟩ := contDiffAt_shift (n := 1) hP hQ hD
  have cp : ∀ {G : ℝ × ℝ → ℝ}, DifferentiableAt ℝ G (z 0, z 3) →
      HasFDerivAt (fun y : Fin 4 → ℝ => G (y 0, y 3)) ((fderiv ℝ G (z 0, z 3)).comp srL) z :=
    fun {G} hG => HasFDerivAt.comp (g := G) z hG.hasFDerivAt srL.hasFDerivAt
  have hP' := cp (hP.differentiableAt (by norm_num))
  have hQ' := cp (hQ.differentiableAt (by norm_num))
  have hA' := cp (hA.differentiableAt (by norm_num))
  have hB' := cp (hB.differentiableAt (by norm_num))
  have hS : HasFDerivAt (shiftGauge R P Q)
      (-((P (z 0, z 3) * shiftA P Q (z 0, z 3) + Q (z 0, z 3) * shiftB P Q (z 0, z 3)) •
          fderiv ℝ R z
        + R z • ((P (z 0, z 3) • (fderiv ℝ (shiftA P Q) (z 0, z 3)).comp srL
            + shiftA P Q (z 0, z 3) • (fderiv ℝ P (z 0, z 3)).comp srL)
          + (Q (z 0, z 3) • (fderiv ℝ (shiftB P Q) (z 0, z 3)).comp srL
            + shiftB P Q (z 0, z 3) • (fderiv ℝ Q (z 0, z 3)).comp srL)))) z :=
    (((hP'.mul hA').add (hQ'.mul hB')).mul hR.hasFDerivAt).neg
  obtain ⟨e1, e2⟩ := shift_direction hD
  ext1 w
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, hS.fderiv,
    fderiv_angleShift hR hP hQ hD]
  have hsp : fderiv ℝ P (z 0, z 3) (w 0, w 3) * shiftA P Q (z 0, z 3)
      + fderiv ℝ Q (z 0, z 3) (w 0, w 3) * shiftB P Q (z 0, z 3) = -w 0 := by
    rw [fderiv_eq_pdS_pdRho, fderiv_eq_pdS_pdRho]
    linear_combination w 0 * e1 + w 3 * e2
  simp [radialForm_apply, angleShift, Matrix.vecHead, Matrix.vecTail]
  linear_combination R z * hsp

/-- `1 + R_θ σ_θ/R + R_φ σ_φ/R = D / D₀`. -/
lemma shift_jacobian (hD : det₀ P Q (z 0, z 3) ≠ 0) :
    1 + (pd R z 1 * shiftA P Q (z 0, z 3) + pd R z 2 * shiftB P Q (z 0, z 3))
      = radialDet R P Q z / det₀ P Q (z 0, z 3) := by
  unfold shiftA shiftB radialDet
  field_simp
  ring

lemma fderiv_angleShift_surjective (hR : DifferentiableAt ℝ R z)
    (hP : ContDiffAt ℝ 2 P (z 0, z 3)) (hQ : ContDiffAt ℝ 2 Q (z 0, z 3))
    (hD : det₀ P Q (z 0, z 3) ≠ 0) (hD' : radialDet R P Q z ≠ 0) :
    Function.Surjective (fderiv ℝ (angleShift R P Q) z) := by
  have hinj : Function.Injective (fderiv ℝ (angleShift R P Q) z).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : fderiv ℝ (angleShift R P Q) z w = 0 := hw
    rw [fderiv_angleShift hR hP hQ hD] at hw'
    have h0 := congrFun hw' 0
    have h1 := congrFun hw' 1
    have h2 := congrFun hw' 2
    have h3 := congrFun hw' 3
    simp [Matrix.vecHead, Matrix.vecTail] at h0 h1 h2 h3
    have hz : ((0, 0) : ℝ × ℝ) = 0 := rfl
    rw [h0, h3, hz, map_zero, mul_zero, add_zero] at h1 h2
    have hk := fderiv_eq_pd R z w
    rw [h0, h3] at hk
    have hj := shift_jacobian (R := R) hD
    have h4 : fderiv ℝ R z w * (radialDet R P Q z / det₀ P Q (z 0, z 3)) = 0 := by
      rw [← hj]
      linear_combination hk + pd R z 1 * h1 + pd R z 2 * h2
    have h5 : fderiv ℝ R z w = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h (div_ne_zero hD' hD)
    rw [h5, zero_mul, add_zero] at h1 h2
    ext i
    fin_cases i <;> assumption
  exact LinearMap.injective_iff_surjective.1 hinj

/-- **Conjugacy of the two systems.** -/
theorem lagrangeEq_shift_iff (hR : ContDiffAt ℝ 2 R z)
    (hP : ContDiffAt ℝ 3 P (z 0, z 3)) (hQ : ContDiffAt ℝ 3 Q (z 0, z 3))
    (hK : DifferentiableAt ℝ K (angleShift R P Q z))
    (hH : H =ᶠ[𝓝 z] fun y => K (angleShift R P Q y))
    (hD : det₀ P Q (z 0, z 3) ≠ 0) (hD' : radialDet R P Q z ≠ 0) :
    LagrangeEq (radialForm R P Q) H z v ↔
      LagrangeEq (radialForm 0 P Q) K (angleShift R P Q z)
        (fderiv ℝ (angleShift R P Q) z v) := by
  have hP2 : ContDiffAt ℝ 2 P (z 0, z 3) := hP.of_le (by norm_num)
  have hQ2 : ContDiffAt ℝ 2 Q (z 0, z 3) := hQ.of_le (by norm_num)
  have hR1 := hR.differentiableAt (by norm_num)
  have hΦ : ContDiffAt ℝ 2 (angleShift R P Q) z := contDiffAt_angleShift (n := 2) hR hP hQ hD
  obtain ⟨hA, hB⟩ := contDiffAt_shift (n := 2) hP hQ hD
  have cp : ∀ {G : ℝ × ℝ → ℝ}, ContDiffAt ℝ 2 G (z 0, z 3) →
      ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ => G (y 0, y 3)) z :=
    fun {G} hG => ContDiffAt.comp (g := G) z hG srL.contDiff.contDiffAt
  have hS : ContDiffAt ℝ 2 (shiftGauge R P Q) z :=
    ((((cp hP2).mul (cp hA)).add ((cp hQ2).mul (cp hB))).mul hR).neg
  have h03 : (angleShift R P Q z 0, angleShift R P Q z 3) = (z 0, z 3) := by
    simp [angleShift]
  refine lagrangeEq_pullback hΦ hS
    (hasFDerivAt_radialForm (differentiableAt_const (0 : ℝ))
      (by rw [h03]; exact hP2.differentiableAt (by norm_num))
      (by rw [h03]; exact hQ2.differentiableAt (by norm_num))).1 hK ?_ hH
    (fderiv_angleShift_surjective hR1 hP2 hQ2 hD hD')
  -- the pullback identity near `z`
  have c : Tendsto (fun y : Fin 4 → ℝ => (y 0, y 3)) (𝓝 z) (𝓝 (z 0, z 3)) :=
    srL.continuous.continuousAt
  have hd : ContinuousAt (det₀ P Q) (z 0, z 3) := by
    obtain ⟨p1, p2⟩ := contDiffAt_pd (n := 1) hP2
    obtain ⟨q1, q2⟩ := contDiffAt_pd (n := 1) hQ2
    exact ((p1.mul q2).sub (p2.mul q1)).continuousAt
  filter_upwards [hR.eventually (by norm_num), c.eventually (hP2.eventually (by norm_num)),
    c.eventually (hQ2.eventually (by norm_num)), c.eventually (hd.eventually_ne hD)]
    with y h1 h2 h3 h4
  exact radialForm_eq_pullback (h1.differentiableAt (by norm_num)) h2 h3 h4

/-! ### Global bijection -/

/-- `x ↦ x + r(x) e` is bijective for bounded `r` with `1 + ∂_e r > 0`. -/
theorem bijective_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    {e : E} {C : ℝ} (hr : Differentiable ℝ r) (hb : ∀ x, |r x| ≤ C)
    (hp : ∀ x, 0 < 1 + fderiv ℝ r x e) : Function.Bijective fun x => x + r x • e := by
  have hline : ∀ x : E, ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + r (x + t • e))
      (1 + fderiv ℝ r (x + t • e) e) t := fun x t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact (hasDerivAt_id t).add ((hr _).hasFDerivAt.comp_hasDerivAt t h1)
  constructor
  · intro x y hxy
    have hy : y = x + (r x - r y) • e := by
      have h : x + r x • e = y + r y • e := hxy
      rw [sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]
    have hm : StrictMono fun t : ℝ => t + r (x + t • e) :=
      strictMono_of_hasDerivAt_pos (hline x) fun t => hp _
    have h0 : r x - r y = 0 := hm.injective (by
      show r x - r y + r (x + (r x - r y) • e) = 0 + r (x + (0 : ℝ) • e)
      rw [← hy, zero_smul, add_zero]; ring)
    rw [hy, h0, zero_smul, add_zero]
  · intro y
    have hc : Continuous fun t : ℝ => t + r (y + t • e) :=
      continuous_iff_continuousAt.2 fun t => (hline y t).continuousAt
    have h1 : (-C) + r (y + (-C) • e) ≤ 0 := by linarith [(abs_le.1 (hb (y + (-C) • e))).2]
    have h2 : 0 ≤ C + r (y + C • e) := by linarith [(abs_le.1 (hb (y + C • e))).1]
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩
    refine ⟨y + t • e, ?_⟩
    have ht' : r (y + t • e) = -t := by
      have : t + r (y + t • e) = 0 := ht
      linarith
    show y + t • e + r (y + t • e) • e = y
    rw [ht', neg_smul, add_neg_cancel_right]

/-- The point `(s, x, y, ρ)`. -/
def surfacePoint (u x : ℝ × ℝ) : Fin 4 → ℝ := ![u.1, x.1, x.2, u.2]

lemma hasFDerivAt_surfacePoint (u x : ℝ × ℝ) : HasFDerivAt (surfacePoint u)
    (ContinuousLinearMap.pi ![0, ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ,
      0]) x := by
  refine hasFDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasFDerivAt_const u.1 x
  · exact hasFDerivAt_fst
  · exact hasFDerivAt_snd
  · exact hasFDerivAt_const u.2 x

/-- **Global change of angles.** On a surface `u = (s, ρ)` with `D₀ ≠ 0`, bounded `R` and
`D / D₀ > 0`, the shift maps the plane of the angles one-to-one onto itself. -/
theorem shift_bijective {u : ℝ × ℝ} {C : ℝ} (hR : Differentiable ℝ R)
    (hb : ∀ x, |R (surfacePoint u x)| ≤ C) (hD : det₀ P Q u ≠ 0)
    (hp : ∀ x, 0 < radialDet R P Q (surfacePoint u x) / det₀ P Q u) :
    ∃ T : ℝ × ℝ → ℝ × ℝ, Function.Bijective T ∧
      ∀ x, angleShift R P Q (surfacePoint u x) = surfacePoint u (T x) := by
  have hd : ∀ x, HasFDerivAt (fun x => R (surfacePoint u x)) _ x := fun x =>
    (hR _).hasFDerivAt.comp x (hasFDerivAt_surfacePoint u x)
  refine ⟨fun x => x + R (surfacePoint u x) • (shiftA P Q u, shiftB P Q u),
    bijective_add_smul (fun x => (hd x).differentiableAt) hb fun x => ?_, fun x => ?_⟩
  · have hj := shift_jacobian (R := R) (P := P) (Q := Q) (z := surfacePoint u x) hD
    have h := hp x
    have hu : (surfacePoint u x 0, surfacePoint u x 3) = u := rfl
    rw [hu] at hj
    rw [← hj] at h
    rw [(hd x).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_pd]
    convert h using 1
    simp
    ring
  · ext i
    fin_cases i <;> simp [angleShift, surfacePoint]

/-! ### Change of the Hamiltonian -/

/-- **The Hamiltonian in the shifted angles.** Let `O` be an open set of surfaces `(s, ρ)` with
`D₀ ≠ 0`, `R` bounded on each surface and `D / D₀ > 0`. There is `K` of class `C²` with
`K ∘ Φ = H` over `O`. -/
theorem exists_shift_hamiltonian {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hR : ContDiff ℝ 2 R)
    (hH : ContDiff ℝ 2 H) (hP : ContDiff ℝ 3 P) (hQ : ContDiff ℝ 3 Q)
    (hb : ∀ u ∈ O, ∃ C, ∀ x, |R (surfacePoint u x)| ≤ C) (hD : ∀ u ∈ O, det₀ P Q u ≠ 0)
    (hp : ∀ z : Fin 4 → ℝ, (z 0, z 3) ∈ O →
      0 < radialDet R P Q z / det₀ P Q (z 0, z 3)) :
    ∃ K : (Fin 4 → ℝ) → ℝ, ∀ z : Fin 4 → ℝ, (z 0, z 3) ∈ O →
      K (angleShift R P Q z) = H z ∧ ContDiffAt ℝ 2 K (angleShift R P Q z) := by
  classical
  set Φ := angleShift R P Q with hΦ
  set W : Set (Fin 4 → ℝ) := {z | (z 0, z 3) ∈ O} with hW
  have hWo : IsOpen W := hO.preimage srL.continuous
  have h03 : ∀ z, (Φ z 0, Φ z 3) = (z 0, z 3) := fun z => by simp [hΦ, angleShift]
  have hsp : ∀ z : Fin 4 → ℝ, surfacePoint (z 0, z 3) (z 1, z 2) = z := fun z => by
    ext i; fin_cases i <;> rfl
  have hinj : InjOn Φ W := by
    intro z hz w hw hzw
    have hu : (w 0, w 3) = (z 0, z 3) := by rw [← h03 z, ← h03 w, hzw]
    obtain ⟨C, hC⟩ := hb _ hz
    obtain ⟨T, hT, hT'⟩ := shift_bijective (hR.differentiable (by norm_num)) hC (hD _ hz)
      fun x => hp (surfacePoint (z 0, z 3) x) hz
    have h1 := hT' (z 1, z 2)
    have h2 := hT' (w 1, w 2)
    rw [hsp] at h1
    rw [← hu, hsp] at h2
    have h3 : surfacePoint (z 0, z 3) (T (z 1, z 2)) = surfacePoint (z 0, z 3) (T (w 1, w 2)) := by
      rw [← h1, ← hu, ← h2]; exact hzw
    have h4 : T (z 1, z 2) = T (w 1, w 2) := by
      have a1 := congrFun h3 1
      have a2 := congrFun h3 2
      exact Prod.ext a1 a2
    have h5 := hT.1 h4
    rw [← hsp z, ← hsp w, hu, h5]
  refine ⟨fun y => H (Function.invFunOn Φ W y), fun z hz => ?_⟩
  have hinv : ∀ w ∈ W, Function.invFunOn Φ W (Φ w) = w := fun w hw =>
    hinj.leftInvOn_invFunOn hw
  refine ⟨by simp only [hinv z hz], ?_⟩
  have hz0 := hD _ hz
  have hz1 : radialDet R P Q z ≠ 0 := fun h => by
    have := hp z hz; rw [h, zero_div] at this; exact lt_irrefl _ this
  have hsm : ContDiffAt ℝ 2 Φ z :=
    contDiffAt_angleShift (n := 2) hR.contDiffAt hP.contDiffAt hQ.contDiffAt hz0
  have hsurj := fderiv_angleShift_surjective (R := R) (hR.differentiable (by norm_num) z)
    (hP.contDiffAt.of_le (by norm_num)) (hQ.contDiffAt.of_le (by norm_num)) hz0 hz1
  have hbij : Function.Bijective (fderiv ℝ Φ z).toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let e : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) z := by
    have h1 := (hsm.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : (e : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = fderiv ℝ Φ z := by ext1 w; rfl
    rwa [h2]
  set G := hsm.toOpenPartialHomeomorph Φ he (by norm_num) with hG
  have hGs : ContDiffAt ℝ 2 G.symm (Φ z) := hsm.to_localInverse he (by norm_num)
  have hzs : z ∈ G.source := hsm.mem_toOpenPartialHomeomorph_source he (by norm_num)
  have hzt : Φ z ∈ G.target := hsm.image_mem_toOpenPartialHomeomorph_target he (by norm_num)
  have hGz : G.symm (Φ z) = z := G.left_inv hzs
  refine (ContDiffAt.comp (Φ z) (g := H) hH.contDiffAt hGs).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ y in 𝓝 (Φ z), G.symm y ∈ W :=
    hGs.continuousAt.eventually_mem (hWo.mem_nhds (by rw [hGz]; exact hz))
  filter_upwards [G.open_target.mem_nhds hzt, hnear] with y hy hyW
  have h1 : Φ (G.symm y) = y := G.right_inv hy
  show H (Function.invFunOn Φ W y) = H (G.symm y)
  rw [← h1, hinv _ hyW, h1]

lemma radialVelocity_zero_eq (H : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (y : Fin 4 → ℝ) :
    radialVelocity 0 P Q H y 0
      = shiftA P Q (y 0, y 3) * pd H y 1 + shiftB P Q (y 0, y 3) * pd H y 2 := by
  rw [radialVelocity, radialDet_zero]
  simp [radialNum, shiftA, shiftB]
  ring

lemma fderiv_shift_direction (H : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (y : Fin 4 → ℝ) (c : ℝ) :
    fderiv ℝ H y (c • ![0, shiftA P Q (y 0, y 3), shiftB P Q (y 0, y 3), 0])
      = c * radialVelocity 0 P Q H y 0 := by
  rw [radialVelocity_zero_eq, map_smul, fderiv_eq_pd]
  simp

/-- **Bound of the change of the Hamiltonian**, without remainder. -/
theorem abs_shift_hamiltonian_le {G : ℝ} (hH : Differentiable ℝ H)
    (hK : K (angleShift R P Q z) = H z)
    (hG : ∀ y ∈ segment ℝ z (angleShift R P Q z), |radialVelocity 0 P Q H y 0| ≤ G) :
    |K (angleShift R P Q z) - H (angleShift R P Q z)| ≤ |R z| * G := by
  set d : Fin 4 → ℝ := R z • ![0, shiftA P Q (z 0, z 3), shiftB P Q (z 0, z 3), 0] with hd
  have hz : angleShift R P Q z = z + d := rfl
  rw [hK, abs_sub_comm]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => H (z + t • d)) (fderiv ℝ H (z + t • d) d) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => z + t • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add z
      exact (hH _).hasFDerivAt.comp_hasDerivAt t h1
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (C := |R z| * G)
    (f := fun t : ℝ => H (z + t • d)) (a := 0) (b := 1)
    (fun t _ => (hl t).continuousAt.continuousWithinAt) (fun t _ => (hl t).hasDerivWithinAt)
    (fun t ht => by
      have h0 : (z + t • d) 0 = z 0 := by simp [hd]
      have h3 : (z + t • d) 3 = z 3 := by simp [hd]
      have e : d = R z • ![0, shiftA P Q ((z + t • d) 0, (z + t • d) 3),
          shiftB P Q ((z + t • d) 0, (z + t • d) 3), 0] := by rw [h0, h3]
      have h1 : fderiv ℝ H (z + t • d) d = R z * radialVelocity 0 P Q H (z + t • d) 0 := by
        exact (congrArg (fderiv ℝ H (z + t • d)) e).trans
          (fderiv_shift_direction H P Q (z + t • d) (R z))
      rw [h1, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left (hG _ ?_) (abs_nonneg _)
      rw [hz, segment_eq_image']
      exact ⟨t, ⟨ht.1, ht.2.le⟩, by simp⟩) 1 ⟨zero_le_one, le_rfl⟩
  simpa [hz] using h

/-- **Leading term of the change of the Hamiltonian.** -/
theorem abs_shift_hamiltonian_add_le {M : ℝ} (hH : Differentiable ℝ H)
    (hK : K (angleShift R P Q z) = H z)
    (hM : ∀ y ∈ segment ℝ z (angleShift R P Q z),
      ‖fderiv ℝ H y - fderiv ℝ H z‖ ≤ M * ‖y - z‖) :
    |K (angleShift R P Q z) - H (angleShift R P Q z) + R z * radialVelocity 0 P Q H z 0|
      ≤ M / 2 * ‖angleShift R P Q z - z‖ ^ 2 := by
  set d : Fin 4 → ℝ := R z • ![0, shiftA P Q (z 0, z 3), shiftB P Q (z 0, z 3), 0] with hd
  have hz : angleShift R P Q z = z + d := rfl
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => H (z + t • d) - H z - t * fderiv ℝ H z d)
      (fderiv ℝ H (z + t • d) d - fderiv ℝ H z d) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => z + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add z
    have h2 := (((hH _).hasFDerivAt.comp_hasDerivAt t h1).sub_const (H z)).sub
      ((hasDerivAt_id t).mul_const (fderiv ℝ H z d))
    rw [one_mul] at h2
    exact h2
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => M / 2 * ‖d‖ ^ 2 * t ^ 2) (M * ‖d‖ ^ 2 * t) t :=
    fun t => by
      convert ((hasDerivAt_id' t).pow 2).const_mul (M / 2 * ‖d‖ ^ 2) using 1
      push_cast; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun t : ℝ => H (z + t • d) - H z - t * fderiv ℝ H z d)
    (fun t _ => (hl t).continuousAt.continuousWithinAt) (fun t _ => (hl t).hasDerivWithinAt)
    (by simp) hB (fun t ht => by
      rw [← _root_.sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := hM (z + t • d) (by
        rw [hz, segment_eq_image']; exact ⟨t, ⟨ht.1, ht.2.le⟩, by simp⟩)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h1
      refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg d)).trans (le_of_eq ?_)
      ring) (x := 1) ⟨zero_le_one, le_rfl⟩
  have e : fderiv ℝ H z d = R z * radialVelocity 0 P Q H z 0 := fderiv_shift_direction H P Q z _
  rw [hK, hz, add_sub_cancel_left, ← e, ← abs_neg]
  rw [Real.norm_eq_abs, one_smul] at h
  convert h using 1
  · congr 1; ring
  · ring

end Geomnum
