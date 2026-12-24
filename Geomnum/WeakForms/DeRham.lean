/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Coercive

/-!
# The Sobolev–de Rham complexes in two and three dimensions

Coordinates `x : Fin d → ℝ`, vector fields with values in `EuclideanSpace ℝ (Fin d)`. The
symbols below define the weak operators through `Geomnum.IsWeak` and the spaces `H¹`,
`H(curl)`, `H(div)` through `Geomnum.graph`:

  `grad u = (∂ₖu)ₖ`, `div v = ∑ₖ ∂ₖvₖ`,
  `d = 2`: `curl v = ∂₁v₂ - ∂₂v₁` and the vector curl `rot u = (∂₂u, -∂₁u)`,
  `d = 3`: `(curl v)ᵢ = εᵢⱼₖ ∂ⱼvₖ`.

* `curl2_grad`, `div_rot`, `curl3_grad`, `div_curl3`: consecutive operators compose to zero,
  so `IsWeak.comp_zero` gives `H¹ → H(curl) → H(div) → L²` and its two planar versions.
* `neg_adjoint_*`: formal adjoints, `grad* = -div`, `curl2* = rot`, `curl3* = curl3`.
* `poincare`: `‖u‖ ≤ 2 L ‖grad u‖` for `u ∈ H¹₀(Ω)` if `|x₀| ≤ L` on `Ω`.
* `exists_unique_dirichlet`: `-div (N grad u) = f` has exactly one weak solution in `H¹₀(Ω)`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Geomnum

/-- The coordinate direction `eₖ`. -/
def dir {d : ℕ} (k : Fin d) : Fin d → ℝ := Pi.single k 1

/-- Vectors with `d` components and the Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Symbol of the gradient. -/
noncomputable def gradS (k : Fin d) : ℝ →L[ℝ] Vec d :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k 1)

/-- Symbol of the divergence. -/
noncomputable def divS (k : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj k

/-- Symbol of the planar scalar curl `∂₁v₂ - ∂₂v₁`. -/
noncomputable def curl2S : Fin 2 → Vec 2 →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 1, -EuclideanSpace.proj 0]

/-- Symbol of the planar vector curl `(∂₂u, -∂₁u)`. -/
noncomputable def rotS : Fin 2 → ℝ →L[ℝ] Vec 2 :=
  ![-ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1),
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)]

/-- Symbol of the curl in three dimensions, `v ↦ eₖ × v`. -/
noncomputable def curl3S : Fin 3 → Vec 3 →L[ℝ] Vec 3 :=
  ![(ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 2 1)).comp
        (EuclideanSpace.proj 1) -
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)).comp
        (EuclideanSpace.proj 2),
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)).comp
        (EuclideanSpace.proj 2) -
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 2 1)).comp
        (EuclideanSpace.proj 0),
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)).comp
        (EuclideanSpace.proj 0) -
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)).comp
        (EuclideanSpace.proj 1)]

/-- `curl grad = 0` in the plane. -/
theorem curl2_grad : CompZero curl2S (gradS (d := 2)) := by
  intro k l
  fin_cases k <;> fin_cases l <;> ext <;> simp [curl2S, gradS]

/-- `div rot = 0` in the plane. -/
theorem div_rot : CompZero (divS (d := 2)) rotS := by
  intro k l
  fin_cases k <;> fin_cases l <;> ext <;> simp [divS, rotS]

/-- `curl grad = 0` in space. -/
theorem curl3_grad : CompZero curl3S (gradS (d := 3)) := by
  intro k l
  fin_cases k <;> fin_cases l <;> ext i <;> fin_cases i <;> simp [curl3S, gradS]

/-- `div curl = 0` in space. -/
theorem div_curl3 : CompZero (divS (d := 3)) curl3S := by
  intro k l
  fin_cases k <;> fin_cases l <;> ext <;> simp [curl3S, divS]

/-- The formal adjoint of `grad` is `-div`. -/
theorem neg_adjoint_grad : (fun k : Fin d => -(gradS k).adjoint) = fun k => -divS k := by
  funext k
  congr 1
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [show gradS k w = w • EuclideanSpace.single k (1 : ℝ) from rfl, real_inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp [divS]

/-- The formal adjoint of the planar scalar curl is the vector curl. -/
theorem neg_adjoint_curl2 : (fun k => -(curl2S k).adjoint) = rotS := by
  funext k
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [_root_.neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  fin_cases k <;>
    simp [curl2S, rotS, EuclideanSpace.inner_single_left, inner_smul_left, mul_comm]

/-- The formal adjoint of the curl in space is the curl. -/
theorem neg_adjoint_curl3 : (fun k => -(curl3S k).adjoint) = curl3S := by
  funext k
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [_root_.neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  fin_cases k <;>
    simp [curl3S, PiLp.inner_apply, Fin.sum_univ_three]

section Poincare

variable {Ω : Set (Fin (d + 1) → ℝ)} {L : ℝ}

/-- **Poincaré inequality** on `H¹₀(Ω)` for `Ω` in the slab `|x₀| ≤ L`. -/
theorem poincare (hΩ : IsOpen Ω) (hL : ∀ x ∈ Ω, |x 0| ≤ L)
    {p : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp (Vec (d + 1)) 2 (volume.restrict Ω))}
    (hp : p ∈ graphZero volume dir gradS Ω) : ‖p.fst‖ ≤ 2 * L * ‖p.snd‖ := by
  have hcl : IsClosed {p : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) ×
      Lp (Vec (d + 1)) 2 (volume.restrict Ω)) | ‖p.fst‖ ≤ 2 * L * ‖p.snd‖} :=
    isClosed_le (WithLp.fstL 2 ℝ _ _).continuous.norm
      (continuous_const.mul (WithLp.sndL 2 ℝ _ _).continuous.norm)
  refine closure_minimal (fun q hq => ?_) hcl hp
  obtain ⟨w, hw1, hw2, hw3, hq1, hq2⟩ := mem_testFields_of_mem_span hq
  show ‖q.fst‖ ≤ 2 * L * ‖q.snd‖
  have hd : ∀ x, DifferentiableAt ℝ w x := fun x => hw1.differentiable (by simp) x
  have ht : IsTest Ω w := ⟨hw1, hw2, hw3⟩
  set D : (Fin (d + 1) → ℝ) → ℝ := fun x => fderiv ℝ w x (dir 0)
  -- integration by parts with the field `x₀ w`
  have hibp := integral_smul_fderiv (μ := volume) hΩ (u := fun x => x 0 * w x)
    (((contDiff_apply ℝ (fun _ : Fin (d + 1) => ℝ) 0).mul (hw1.of_le (by simp))).contDiffOn) ht (dir 0)
  have hder : ∀ x, fderiv ℝ (fun x => x 0 * w x) x (dir 0) = x 0 * D x + w x := fun x => by
    have h1 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt
    rw [show (fun x => x 0 * w x) = (fun x : Fin (d + 1) → ℝ => x 0) * w from rfl,
      (h1.mul (hd x).hasFDerivAt).fderiv]
    simp [D, dir]
  simp only [hder, smul_eq_mul] at hibp
  have mw : MemLp w 2 (volume.restrict Ω) := ht.memLp 2
  have mD : MemLp D 2 (volume.restrict Ω) := (ht.deriv (dir 0)).memLp 2
  have mxw : MemLp (fun x => x 0 * w x) 2 (volume.restrict Ω) := by
    have hc : Continuous fun x : Fin (d + 1) → ℝ => x 0 * w x :=
      (continuous_apply 0).mul hw1.continuous
    exact (hc.memLp_of_hasCompactSupport hw2.mul_left).restrict Ω
  have hi1 : Integrable (fun x => w x * (x 0 * D x)) (volume.restrict Ω) :=
    (mxw.integrable_mul mD).congr (Eventually.of_forall fun x => by
      simp only [Pi.mul_apply]; ring)
  have hi2 : Integrable (fun x => w x * w x) (volume.restrict Ω) := mw.integrable_mul mw
  have h1 : ∫ x in Ω, w x * w x = -(2 * ∫ x in Ω, D x * (x 0 * w x)) := by
    simp only [mul_add] at hibp
    rw [integral_add hi1 hi2] at hibp
    have : ∫ x in Ω, w x * (x 0 * D x) = ∫ x in Ω, D x * (x 0 * w x) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [this] at hibp
    linear_combination hibp
  have e1 : ‖q.fst‖ ^ 2 = ∫ x in Ω, w x * w x := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq1] with x hx
    rw [hx]; simp [sq]
  have e2 : ∫ x in Ω, D x * (x 0 * w x) = ⟪mxw.toLp _, mD.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mxw.coeFn_toLp, mD.coeFn_toLp] with x hx hx'
    rw [hx, hx']; simp
  have b1 : ‖mxw.toLp _‖ ≤ L * ‖q.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mxw.coeFn_toLp, hq1, ae_restrict_mem hΩ.measurableSet] with x hx hx' hxΩ
    rw [hx, hx', norm_mul]
    exact mul_le_mul_of_nonneg_right (hL x hxΩ) (norm_nonneg _)
  have b2 : ‖mD.toLp _‖ ≤ ‖q.snd‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [mD.coeFn_toLp, hq2] with x hx hx'
    rw [hx, hx']
    have : D x = (classical dir gradS w x) 0 := by
      simp only [classical, gradS, D]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [this]
    exact PiLp.norm_apply_le _ 0
  have h2 : ‖q.fst‖ ^ 2 ≤ 2 * L * ‖q.snd‖ * ‖q.fst‖ := by
    rw [e1, h1, e2]
    have h3 := abs_real_inner_le_norm (mxw.toLp _) (mD.toLp _)
    have h4 : ‖mxw.toLp _‖ * ‖mD.toLp _‖ ≤ L * ‖q.fst‖ * ‖q.snd‖ :=
      mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
    have h5 := neg_abs_le ⟪mxw.toLp _, mD.toLp _⟫_ℝ
    linarith
  rcases (norm_nonneg q.fst).eq_or_lt with h | h
  · rcases Ω.eq_empty_or_nonempty with hΩe | ⟨x, hx⟩
    · rw [← h]
      have : ‖q.snd‖ = 0 := by
        have hz : q.snd = 0 := Lp.ext (by
          filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
          exact absurd (hΩe ▸ hx : x ∈ (∅ : Set _)) (notMem_empty x))
        rw [hz, norm_zero]
      rw [this, mul_zero]
    · rw [← h]
      have : 0 ≤ L := (abs_nonneg _).trans (hL x hx)
      positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h

/-- **The Dirichlet problem.** On an open `Ω` in a slab, with a bounded uniformly positive
definite `N`, `∫ ⟨N grad u, grad w⟩ = ℓ(w)` for all `w ∈ H¹₀(Ω)` has exactly one solution. -/
theorem exists_unique_dirichlet (hΩ : IsOpen Ω) (hL : ∀ x ∈ Ω, |x 0| ≤ L)
    {N : (Fin (d + 1) → ℝ) → Vec (d + 1) →L[ℝ] Vec (d + 1)} {c : ℝ}
    (hN : IsElliptic volume Ω N c)
    (ℓ : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp (Vec (d + 1)) 2 (volume.restrict Ω)) →L[ℝ] ℝ) :
    ∃! p, p ∈ graphZero volume dir gradS Ω ∧ ∀ q ∈ graphZero volume dir gradS Ω,
      ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ = ℓ q :=
  exists_unique_weak_of_poincare hN _ (fun _ hp => poincare hΩ hL hp) ℓ

end Poincare

end Geomnum
