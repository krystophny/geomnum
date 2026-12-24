/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.InitialData
import Geomnum.Flows.Reversible
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Flows with closed orbits, orbit integrals and correctors

`PeriodicFlow f W φ T`: on the open set `W` every orbit `φ x` of the `C¹` field `f` is closed with
period `T x > 0`, a `C¹` function that is constant along orbits.

* `PeriodicFlow.contDiffAt`: `(x, t) ↦ φ x t` is `C¹` for all `t ∈ ℝ`.
* `PeriodicFlow.orbitInt`: `I g x = ∫_0^{T x} g (φ x s) ds` is `C¹` for `C¹` functions `g` and constant
  along orbits.
* `PeriodicFlow.corrector`: `A g x = (T x)⁻¹ ∫_0^{T x} s g (φ x s) ds` is `C¹` and solves
  `d(A g)(f) = g - (T)⁻¹ I g`, the equation of the first averaging step.
-/

open Set Filter Topology intervalIntegral

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C¹` field whose orbits in `W` are closed with the `C¹` period `T`. -/
structure PeriodicFlow (f : E → E) (W : Set E) (φ : E → ℝ → E) (T : E → ℝ) : Prop where
  isOpen : IsOpen W
  field : ContDiffOn ℝ 1 f W
  zero : ∀ x ∈ W, φ x 0 = x
  mem : ∀ x ∈ W, ∀ t, φ x t ∈ W
  deriv : ∀ x ∈ W, ∀ t, HasDerivAt (φ x) (f (φ x t)) t
  period : ContDiffOn ℝ 1 T W
  pos : ∀ x ∈ W, 0 < T x
  closed : ∀ x ∈ W, φ x (T x) = x
  invariant : ∀ x ∈ W, ∀ t, T (φ x t) = T x

/-- `C¹` fields on open sets are locally Lipschitz. -/
theorem locallyLipschitzOn_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W) :
    LocallyLipschitzOn W f := fun x hx => by
  obtain ⟨C, t, ht, hC⟩ := (hf.contDiffAt (hW.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

namespace PeriodicFlow

variable {f : E → E} {W : Set E} {φ : E → ℝ → E} {T : E → ℝ} (P : PeriodicFlow f W φ T)
include P

theorem add {x : E} (hx : x ∈ W) (s t : ℝ) : φ (φ x s) t = φ x (s + t) := by
  have hL := locallyLipschitzOn_of_contDiffOn P.isOpen P.field
  refine eqOn_of_locallyLipschitz (y := φ (φ x s)) (z := fun t => φ x (s + t)) hL
    (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0) ⟨by linarith [abs_nonneg t], by positivity⟩
    (fun r _ => ⟨P.deriv _ (P.mem x hx s) r, P.mem _ (P.mem x hx s) r⟩)
    (fun r _ => ⟨(P.deriv x hx (s + r)).comp_const_add s r, P.mem x hx _⟩)
    (by simp [P.zero _ (P.mem x hx s)])
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem periodic {x : E} (hx : x ∈ W) : Function.Periodic (φ x) (T x) := fun t => by
  rw [add_comm, ← P.add hx, P.closed x hx]

theorem continuous {x : E} (hx : x ∈ W) : Continuous (φ x) :=
  continuous_iff_continuousAt.2 fun t => (P.deriv x hx t).continuousAt

section FiniteDim

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_field {y : E} (hy : y ∈ W) : HasFDerivAt f (fderiv ℝ f y) y :=
  ((P.field.contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem continuousOn_fderiv_field : ContinuousOn (fderiv ℝ f) W :=
  P.field.continuousOn_fderiv_of_isOpen P.isOpen le_rfl

/-- The derivative of the solution map solves the variational equation. -/
theorem exists_variational {x : E} (hx : x ∈ W) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ → E →L[ℝ] E, M 0 = 1 ∧
      (∀ t ∈ Icc 0 R, HasDerivWithinAt M ((fderiv ℝ f (φ x t)).comp (M t)) (Icc 0 R) t) ∧
      ∀ t ∈ Ioo 0 R, HasFDerivAt (fun p : ℝ × E => φ p.2 p.1)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (f (φ x t)) +
          (M t).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) := by
  have hU := fun t (_ : t ∈ Icc 0 R) => P.mem x hx t
  obtain ⟨M, h0, hM⟩ := Geomnum.exists_variational hR P.continuousOn_fderiv_field
    (P.continuous hx).continuousOn hU
  refine ⟨M, h0, hM, fun t ht => hasFDerivAt_uncurry_of_variational hR P.isOpen
    (fun y hy => P.hasFDerivAt_field hy) P.continuousOn_fderiv_field ?_ hU h0 hM ht⟩
  filter_upwards [P.isOpen.mem_nhds hx] with y hy
  exact ⟨P.zero y hy, fun t _ => (P.deriv y hy t).hasDerivWithinAt⟩

theorem contDiffAt {x : E} (hx : x ∈ W) (t : ℝ) :
    ContDiffAt ℝ 1 (fun p : E × ℝ => φ p.1 p.2) (x, t) := by
  have hpos : ∀ t, 0 < t → ContDiffAt ℝ 1 (fun p : E × ℝ => φ p.1 p.2) (x, t) := fun t ht => by
    have h := contDiffAt_uncurry_of_flow (φ := φ) (a := 0) (b := t + 1) (by linarith) P.isOpen
      (fun y hy => P.hasFDerivAt_field hy) P.continuousOn_fderiv_field (x₀ := x) (by
        filter_upwards [P.isOpen.mem_nhds hx] with y hy
        exact ⟨P.zero y hy, fun t _ => (P.deriv y hy t).hasDerivWithinAt⟩)
      (fun s _ => P.mem x hx s) (t := t) ⟨ht, by linarith⟩
    exact h.comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / T x)
  have ht : 0 < t + n * T x := by
    rw [div_lt_iff₀ (P.pos x hx)] at hn; linarith
  have hTx : ContDiffAt ℝ 1 (fun p : E × ℝ => T p.1) (x, t) :=
    (P.period.contDiffAt (P.isOpen.mem_nhds hx)).comp (x, t) contDiffAt_fst
  have h := ContDiffAt.comp (x, t) (g := fun p : E × ℝ => φ p.1 p.2)
    (f := fun p : E × ℝ => (p.1, p.2 + n * T p.1)) (hpos _ ht)
    (contDiffAt_fst.prodMk (contDiffAt_snd.add (contDiffAt_const.mul hTx)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (x, t))).eventually (P.isOpen.mem_nhds hx)] with p hp
  exact ((P.periodic (show p.1 ∈ W from hp)).nat_mul n p.2).symm

/-- The orbits as loops with parameter in `[0, 1]`. -/
theorem contDiffOn_loop : ContDiffOn ℝ 1 (fun p : E × ℝ => φ p.1 (p.2 * T p.1)) (W ×ˢ univ) := by
  rintro ⟨x, s⟩ ⟨hx, -⟩
  have hTx : ContDiffAt ℝ 1 (fun p : E × ℝ => T p.1) (x, s) :=
    (P.period.contDiffAt (P.isOpen.mem_nhds hx)).comp (x, s) contDiffAt_fst
  exact (ContDiffAt.comp (x, s) (g := fun p : E × ℝ => φ p.1 p.2)
    (f := fun p : E × ℝ => (p.1, p.2 * T p.1)) (P.contDiffAt hx _)
    (contDiffAt_fst.prodMk (contDiffAt_snd.mul hTx))).contDiffWithinAt

end FiniteDim

omit P in
/-- `I g x = ∫_0^{T x} g (φ x s) ds`. -/
noncomputable def orbitInt (φ : E → ℝ → E) (T : E → ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ s in (0 : ℝ)..T x, g (φ x s)

omit P in
/-- `A g x = (T x)⁻¹ ∫_0^{T x} s g (φ x s) ds`. -/
noncomputable def corrector (φ : E → ℝ → E) (T : E → ℝ) (g : E → ℝ) (x : E) : ℝ :=
  (T x)⁻¹ * ∫ s in (0 : ℝ)..T x, s * g (φ x s)

theorem continuous_comp {g : E → ℝ} (hg : ContinuousOn g W) {x : E} (hx : x ∈ W) :
    Continuous fun s => g (φ x s) :=
  hg.comp_continuous (P.continuous hx) (P.mem x hx)

theorem orbitInt_eq {g : E → ℝ} {x : E} (hx : x ∈ W) :
    orbitInt φ T g x = ∫ s in (0 : ℝ)..1, T x * g (φ x (s * T x)) := by
  rw [integral_const_mul, integral_comp_mul_right (fun s => g (φ x s)) (P.pos x hx).ne']
  simp only [zero_mul, one_mul, smul_eq_mul, orbitInt]
  rw [mul_inv_cancel_left₀ (P.pos x hx).ne']

theorem corrector_eq {g : E → ℝ} {x : E} (hx : x ∈ W) :
    corrector φ T g x = ∫ s in (0 : ℝ)..1, T x * (s * g (φ x (s * T x))) := by
  have hT := (P.pos x hx).ne'
  have h := integral_comp_mul_right (a := 0) (b := 1) (fun s => s * g (φ x s)) hT
  simp only [zero_mul, one_mul, smul_eq_mul] at h
  rw [corrector, ← h]
  exact integral_congr fun s _ => by ring

theorem orbitInt_const {g : E → ℝ} {x : E} (hx : x ∈ W) (t : ℝ) :
    orbitInt φ T g (φ x t) = orbitInt φ T g x := by
  have hper : Function.Periodic (fun s => g (φ x s)) (T x) := fun s => by
    simp only [P.periodic hx s]
  simp only [orbitInt, P.invariant x hx, P.add hx]
  rw [integral_comp_add_left (fun s => g (φ x s))]
  simpa using hper.intervalIntegral_add_eq t 0

/-- The corrector solves `d(A g)(f) = g - T⁻¹ I g` along the orbits. -/
theorem hasDerivAt_corrector {g : E → ℝ} (hg : ContinuousOn g W) {x : E} (hx : x ∈ W) :
    HasDerivAt (fun t => corrector φ T g (φ x t)) (g x - (T x)⁻¹ * orbitInt φ T g x) 0 := by
  have hc := P.continuous_comp hg hx
  have hT := P.pos x hx
  set G : ℝ → ℝ := fun s => g (φ x s) with hG
  have hper : Function.Periodic G (T x) := fun s => by simp only [hG, P.periodic hx s]
  have hsc : Continuous fun s => s * G s := continuous_id.mul hc
  have e : ∀ t, corrector φ T g (φ x t) =
      (T x)⁻¹ * ((∫ s in (0 : ℝ)..t + T x, s * G s) - (∫ s in (0 : ℝ)..t, s * G s) -
        t * ∫ s in (0 : ℝ)..T x, G s) := fun t => by
    have h1 : ∫ s in (0 : ℝ)..T x, s * g (φ (φ x t) s) =
        ∫ s in t..t + T x, (s - t) * G s := by
      have := integral_comp_add_left (a := 0) (b := T x) (fun s => (s - t) * G s) t
      simp only [add_sub_cancel_left, add_zero] at this
      rw [← this]
      exact integral_congr fun s _ => by simp only [hG, P.add hx]
    have h2 : ∫ s in t..t + T x, (s - t) * G s =
        (∫ s in t..t + T x, s * G s) - t * ∫ s in t..t + T x, G s := by
      rw [← integral_const_mul, ← integral_sub (hsc.intervalIntegrable _ _)
        ((hc.const_mul t).intervalIntegrable _ _)]
      exact integral_congr fun s _ => by ring
    have h3 : ∫ s in t..t + T x, G s = ∫ s in (0 : ℝ)..T x, G s := by
      simpa using hper.intervalIntegral_add_eq t 0
    rw [corrector, P.invariant x hx, h1, h2, h3,
      integral_interval_sub_left (hsc.intervalIntegrable _ _) (hsc.intervalIntegrable _ _)]
  have d1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t + T x, s * G s) (T x * G (T x)) 0 := by
    have := (hsc.integral_hasStrictDerivAt 0 (0 + T x)).hasDerivAt.comp_add_const 0 (T x)
    simpa using this
  have d2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, s * G s) 0 0 := by
    simpa using (hsc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have d3 : HasDerivAt (fun t : ℝ => t * ∫ s in (0 : ℝ)..T x, G s) (∫ s in (0 : ℝ)..T x, G s) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∫ s in (0 : ℝ)..T x, G s)
  have hGT : G (T x) = g x := by simp only [hG, P.closed x hx]
  rw [funext e]
  refine HasDerivAt.congr_deriv (HasDerivAt.const_mul (T x)⁻¹
    (HasDerivAt.sub (HasDerivAt.sub d1 d2) d3)) ?_
  rw [hGT, orbitInt]
  field_simp
  ring

section FiniteDim

variable [FiniteDimensional ℝ E]

theorem contDiffOn_comp_loop {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) :
    ContDiffOn ℝ 1 (fun p : E × ℝ => g (φ p.1 (p.2 * T p.1))) (W ×ˢ univ) :=
  hg.comp P.contDiffOn_loop fun p hp => P.mem p.1 hp.1 _

theorem contDiffOn_orbitInt {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) :
    ContDiffOn ℝ 1 (orbitInt φ T g) W := by
  have hT : ContDiffOn ℝ 1 (fun p : E × ℝ => T p.1) (W ×ˢ univ) :=
    P.period.comp contDiffOn_fst fun p hp => hp.1
  have h := ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
    (f := fun x s => T x * g (φ x (s * T x))) P.isOpen (a := 0) (b := 1) (n := 1)
    ((hT.mul (P.contDiffOn_comp_loop hg)).mono (prod_mono_right (subset_univ _)))
  exact h.congr fun x hx => P.orbitInt_eq hx

theorem contDiffOn_corrector {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) :
    ContDiffOn ℝ 1 (corrector φ T g) W := by
  have hT : ContDiffOn ℝ 1 (fun p : E × ℝ => T p.1) (W ×ˢ univ) :=
    P.period.comp contDiffOn_fst fun p hp => hp.1
  have h := ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
    (f := fun x s => T x * (s * g (φ x (s * T x)))) P.isOpen (a := 0) (b := 1) (n := 1)
    ((hT.mul (contDiffOn_snd.mul (P.contDiffOn_comp_loop hg))).mono
      (prod_mono_right (subset_univ _)))
  exact h.congr fun x hx => P.corrector_eq hx

omit [FiniteDimensional ℝ E] in
/-- Derivatives along the field from derivatives along the orbits. -/
theorem fderiv_field {F : E → ℝ} (hF : ContDiffOn ℝ 1 F W) {x : E} (hx : x ∈ W) {d : ℝ}
    (hd : HasDerivAt (fun t => F (φ x t)) d 0) : fderiv ℝ F x (f x) = d := by
  have h1 : HasFDerivAt F (fderiv ℝ F x) (φ x 0) := by
    rw [P.zero x hx]
    exact ((hF.contDiffAt (P.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (P.deriv x hx 0)
  rw [P.zero x hx] at h2
  exact h2.unique hd

theorem fderiv_orbitInt_field {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) {x : E} (hx : x ∈ W) :
    fderiv ℝ (orbitInt φ T g) x (f x) = 0 :=
  P.fderiv_field (P.contDiffOn_orbitInt hg) hx (by
    rw [funext fun t => P.orbitInt_const hx t]; exact hasDerivAt_const _ _)

theorem fderiv_corrector_field {g : E → ℝ} (hg : ContDiffOn ℝ 1 g W) {x : E} (hx : x ∈ W) :
    fderiv ℝ (corrector φ T g) x (f x) = g x - (T x)⁻¹ * orbitInt φ T g x :=
  P.fderiv_field (P.contDiffOn_corrector hg) hx (P.hasDerivAt_corrector hg.continuousOn hx)

end FiniteDim

end PeriodicFlow

end Geomnum
