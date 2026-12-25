/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.StripCohomology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Vector-valued functions on a strip and the cohomological equation with symmetry

`Per ρ f`: `f : ℂ → V` is holomorphic and 1-periodic on `S_ρ = {|Im z| < ρ}`. `vmean f = ∫₀¹ f`.

* `Per.eq_of_real`: two such functions that agree on `ℝ` agree on `S_ρ`.
* `eq_const_of_shift`: a continuous function on `ℝ` with the periods `1` and an irrational `τ` is
  constant.
* `exists_vector_solution`: for finite-dimensional `V` the equation `g(z + τ) - g(z) = f(z)` with
  `⟨f⟩ = 0` has a solution with `⟨g⟩ = 0` and the bound of the scalar case.
* `solution_real`: a real-linear map `T` with `T ∘ f = 0` on `ℝ` gives `T ∘ g = 0` on `ℝ`.
* `solution_parity`: `f(-z - τ) = -s f(z)` gives `g(-z) = s g(z)`.
-/

open Set Filter Topology MeasureTheory Complex

namespace Geomnum

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Holomorphic 1-periodic functions on a strip with values in `V`. -/
structure Per (ρ : ℝ) (f : ℂ → V) : Prop where
  diff : DifferentiableOn ℂ f (strip ρ)
  per : ∀ z ∈ strip ρ, f (z + 1) = f z

/-- `⟨f⟩ = ∫₀¹ f`. -/
noncomputable def vmean (f : ℂ → V) : V := ∫ x in (0 : ℝ)..1, f x

theorem neg_mem_strip {ρ : ℝ} {z : ℂ} : -z ∈ strip ρ ↔ z ∈ strip ρ := by simp [strip]

theorem zero_mem_strip {ρ : ℝ} (hρ : 0 < ρ) : (0 : ℂ) ∈ strip ρ := by simpa [strip] using hρ

namespace Per

variable {ρ τ : ℝ} {f g : ℂ → V}

theorem mono (hf : Per ρ f) {ρ' : ℝ} (h : ρ' ≤ ρ) : Per ρ' f :=
  ⟨hf.diff.mono (strip_mono h), fun z hz => hf.per z (strip_mono h hz)⟩

theorem add (hf : Per ρ f) (hg : Per ρ g) : Per ρ fun z => f z + g z :=
  ⟨hf.diff.add hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

theorem sub (hf : Per ρ f) (hg : Per ρ g) : Per ρ fun z => f z - g z :=
  ⟨hf.diff.sub hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

theorem const (c : V) : Per ρ fun _ => c := ⟨differentiableOn_const c, fun _ _ => rfl⟩

theorem const_smul (hf : Per ρ f) (c : ℂ) : Per ρ fun z => c • f z :=
  ⟨hf.diff.const_smul c, fun z hz => by rw [hf.per z hz]⟩

theorem clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] (hf : Per ρ f)
    (L : V →L[ℂ] V') : Per ρ fun z => L (f z) :=
  ⟨L.differentiable.comp_differentiableOn hf.diff, fun z hz => by rw [hf.per z hz]⟩

theorem shift (hf : Per ρ f) (τ : ℝ) : Per ρ fun z => f (z + τ) :=
  ⟨hf.diff.comp (by fun_prop) fun _ hz => (add_ofReal_mem_strip τ).2 hz, fun z hz => by
    rw [show z + 1 + (τ : ℂ) = z + τ + 1 by ring, hf.per _ ((add_ofReal_mem_strip τ).2 hz)]⟩

/-- Reflection `z ↦ -z - τ`. -/
theorem reflect (hf : Per ρ f) (τ : ℝ) : Per ρ fun z => f (-z - τ) := by
  have hm : ∀ z ∈ strip ρ, -z - τ ∈ strip ρ := fun z hz => by
    have := (add_ofReal_mem_strip (-τ)).2 (neg_mem_strip.2 hz)
    simpa [sub_eq_add_neg] using this
  refine ⟨hf.diff.comp (by fun_prop) hm, fun z hz => ?_⟩
  have h1 : -(z + 1) - τ ∈ strip ρ := by
    have := (add_ofReal_mem_strip (-1)).2 (hm z hz)
    convert this using 1; push_cast; ring
  rw [← hf.per _ h1]; congr 1; ring

theorem hasDerivAt (hf : Per ρ f) {z : ℂ} (hz : z ∈ strip ρ) : HasDerivAt f (deriv f z) z :=
  (hf.diff.differentiableAt ((isOpen_strip ρ).mem_nhds hz)).hasDerivAt

theorem deriv [CompleteSpace V] (hf : Per ρ f) : Per ρ (deriv f) := by
  refine ⟨hf.diff.deriv (isOpen_strip ρ), fun z hz => ?_⟩
  have h1 : (fun w => f (w + 1)) =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_strip ρ).mem_nhds hz] with w hw using hf.per w hw
  rw [← deriv_comp_add_const, h1.deriv_eq]

theorem norm_deriv_le (hf : Per ρ f) {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) :
    ∀ z ∈ strip (ρ - δ), ‖_root_.deriv f z‖ ≤ A / δ := fun z hz => by
  have hsub := closedBall_subset_strip hz
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    ((hf.diff.mono hsub).diffContOnCl_ball subset_rfl) fun w hw => ?_
  exact hA w (hsub (Metric.sphere_subset_closedBall hw))

theorem continuous (hf : Per ρ f) (hρ : 0 < ρ) : Continuous fun x : ℝ => f x :=
  hf.diff.continuousOn.comp_continuous (by fun_prop) fun x => ofReal_mem_strip hρ x

theorem periodic (hf : Per ρ f) (hρ : 0 < ρ) : Function.Periodic (fun x : ℝ => f x) 1 := fun x => by
  simpa using hf.per x (ofReal_mem_strip hρ x)

theorem intervalIntegrable (hf : Per ρ f) (hρ : 0 < ρ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => f x) volume a b := (hf.continuous hρ).intervalIntegrable _ _

theorem mean_shift (hf : Per ρ f) (hρ : 0 < ρ) (τ : ℝ) :
    vmean (fun z => f (z + τ)) = vmean f := by
  have h1 := (hf.periodic hρ).intervalIntegral_add_eq τ 0
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun x : ℝ => f x) τ
  rw [vmean, vmean]
  simp only [ofReal_add, zero_add] at h1 h2 ⊢
  rw [h2, add_comm 1 τ, h1]

theorem mean_reflect (hf : Per ρ f) (hρ : 0 < ρ) (τ : ℝ) :
    vmean (fun z => f (-z - τ)) = vmean f := by
  have h1 := (hf.periodic hρ).intervalIntegral_add_eq (-τ - 1) 0
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x : ℝ => f x) (-τ)
  rw [vmean, vmean]
  have e : ∀ x : ℝ, f (-(x : ℂ) - τ) = f ((-τ - x : ℝ) : ℂ) := fun x => by
    congr 1; push_cast; ring
  simp only [e]
  rw [h2, show -τ - 0 = -τ - 1 + 1 by ring, h1, zero_add]

theorem mean_add (hf : Per ρ f) (hg : Per ρ g) (hρ : 0 < ρ) :
    vmean (fun z => f z + g z) = vmean f + vmean g :=
  intervalIntegral.integral_add (hf.intervalIntegrable hρ _ _) (hg.intervalIntegrable hρ _ _)

theorem mean_sub (hf : Per ρ f) (hg : Per ρ g) (hρ : 0 < ρ) :
    vmean (fun z => f z - g z) = vmean f - vmean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable hρ _ _) (hg.intervalIntegrable hρ _ _)

/-- The identity theorem on the strip. -/
theorem eq_of_real [CompleteSpace V] (hf : Per ρ f) (hg : Per ρ g) (h : ∀ x : ℝ, f x = g x) :
    ∀ z ∈ strip ρ, f z = g z := fun z hz => by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt hz
  have h1 := hf.diff.analyticOnNhd (isOpen_strip ρ)
  have h2 := hg.diff.analyticOnNhd (isOpen_strip ρ)
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 (convex_strip ρ).isPreconnected
    (zero_mem_strip hρ) ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact ht.frequently (Eventually.of_forall h).frequently

end Per

theorem norm_vmean_le {f : ℂ → V} {A : ℝ} (hA : ∀ x : ℝ, ‖f x‖ ≤ A) : ‖vmean f‖ ≤ A := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => f x) (C := A) fun x _ => hA x
  rw [vmean]; simpa using this

theorem vmean_const [CompleteSpace V] (c : V) : vmean (fun _ => c) = c := by simp [vmean]

theorem vmean_clm {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V]
    [CompleteSpace V'] {ρ : ℝ} {f : ℂ → V} (hf : Per ρ f) (hρ : 0 < ρ) (L : V →L[ℝ] V') :
    vmean (fun z => L (f z)) = L (vmean f) :=
  L.intervalIntegral_comp_comm (hf.intervalIntegrable hρ 0 1)

/-- A continuous function on `ℝ` with the periods `1` and `τ ∉ ℚ` is constant. -/
theorem eq_const_of_shift {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℝ → X} {τ : ℝ}
    (hg : Continuous g) (h1 : Function.Periodic g 1) (hτ : Function.Periodic g τ)
    (hi : Irrational τ) (x y : ℝ) : g x = g y := by
  have hd : Dense (AddSubgroup.closure {1, τ} : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 (by
    simpa using hi)
  have hp : ∀ c ∈ AddSubgroup.closure {1, τ}, Function.Periodic g c := fun c hc => by
    induction hc using AddSubgroup.closure_induction with
    | mem c hc => rcases hc with rfl | hc; exacts [h1, hc ▸ hτ]
    | zero => intro x; simp
    | add a b _ _ ha hb => exact ha.add_period hb
    | neg a _ ha => exact ha.neg
  have h : (fun c => g (y + c)) = fun _ => g y := by
    refine Continuous.ext_on hd (by fun_prop) continuous_const fun c hc => hp c hc y
  have := congrFun h (x - y)
  simpa using this

theorem irrational_of_harmonic {τ : ℝ} (h : ∀ k : ℤ, k ≠ 0 → harmonic k τ ≠ 1) : Irrational τ := by
  rintro ⟨q, hq⟩
  refine h q.den (by exact_mod_cast q.den_nz) ?_
  have h1 : 2 * Real.pi * I * ((q.den : ℤ) : ℂ) * (τ : ℂ) = q.num * (2 * Real.pi * I) := by
    have h2 : ((q.den : ℂ)) * (q : ℂ) = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    rw [← hq]; push_cast; linear_combination (2 * Real.pi * I) * h2
  rw [harmonic, h1]; exact exp_int_mul_two_pi_mul_I _

/-- **The cohomological equation in a finite-dimensional space.** -/
theorem exists_vector_solution (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ν : ℕ) : ∃ L ≥ 1, ∀ {ρ A σ τ : ℝ} {f : ℂ → V}, Per ρ f → 0 < ρ →
      (∀ z ∈ strip ρ, ‖f z‖ ≤ A) → vmean f = 0 → 0 < σ →
      (∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) →
      ∃ g, Per ρ g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = f z) ∧ vmean g = 0 ∧
        ∀ δ, 0 < δ → δ ≤ 1 → ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ L * A / (σ * δ ^ (ν + 1)) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set a := ‖(e : V →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ))‖
  set b := ‖(e.symm : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] V)‖
  have hν : (0 : ℝ) < ν.factorial := by exact_mod_cast ν.factorial_pos
  refine ⟨8 * b * ν.factorial * a + 1, by have : 0 ≤ 8 * b * ν.factorial * a := by positivity
                                          linarith, ?_⟩
  intro ρ A σ τ f hf hρ hA h0 hσ hτ
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (zero_mem_strip hρ))
  have hi : ∀ i, ∃ g, PeriodicOn ρ g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = e (f z) i) ∧
      ∀ δ, 0 < δ → δ ≤ 1 → ∀ z ∈ strip (ρ - δ),
        ‖g z‖ ≤ 4 * ν.factorial * (a * A) / (σ * δ ^ (ν + 1)) := fun i => by
    let l : V →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
      (e : V →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ))
    have hl := hf.clm_comp l
    have h1 := vmean_clm hf hρ (l.restrictScalars ℝ)
    rw [h0, map_zero] at h1
    obtain ⟨g, g1, g2, g3, -⟩ := exists_strip_solution (f := fun z => l (f z)) ⟨hl.diff, hl.per⟩ hρ
      (A := a * A) (fun z hz => (norm_le_pi_norm (e (f z)) i).trans
        ((ContinuousLinearMap.le_opNorm
          (e : V →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)) _).trans (by gcongr; exact hA z hz)))
      h1 hσ hτ
    exact ⟨g, g1, g2, g3⟩
  choose g g1 g2 g3 using hi
  let G : ℂ → V := fun z => e.symm fun i => g i z
  have hG : Per ρ G := by
    refine ⟨(e.symm : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] V).differentiable.comp_differentiableOn
      (differentiableOn_pi.2 fun i => (g1 i).diff), fun z hz => ?_⟩
    simp only [G, (g1 _).per z hz]
  have hGe : ∀ z ∈ strip ρ, G (z + τ) - G z = f z := fun z hz => by
    simp only [G]
    rw [← map_sub, ContinuousLinearEquiv.symm_apply_eq]
    funext i; exact g2 i z hz
  have hGb : ∀ δ, 0 < δ → δ ≤ 1 → ∀ z ∈ strip (ρ - δ),
      ‖G z‖ ≤ b * (4 * ν.factorial * (a * A) / (σ * δ ^ (ν + 1))) := fun δ h1 h2 z hz => by
    refine (ContinuousLinearMap.le_opNorm
      (e.symm : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] V) _).trans ?_
    gcongr
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => g3 i δ h1 h2 z hz
  refine ⟨fun z => G z - vmean G, hG.sub (.const _), fun z hz => ?_, ?_, fun δ h1 h2 z hz => ?_⟩
  · simpa using hGe z hz
  · rw [hG.mean_sub (.const _) hρ, vmean_const, sub_self]
  · have hz' : 0 < ρ - δ := (abs_nonneg _).trans_lt hz
    have h3 := norm_vmean_le fun x : ℝ => hGb δ h1 h2 x (ofReal_mem_strip hz' x)
    refine (norm_sub_le _ _).trans ((add_le_add (hGb δ h1 h2 z hz) h3).trans ?_)
    have h4 : 0 ≤ A / (σ * δ ^ (ν + 1)) := by positivity
    calc _ = (8 * b * ν.factorial * a) * (A / (σ * δ ^ (ν + 1))) := by ring
      _ ≤ (8 * b * ν.factorial * a + 1) * (A / (σ * δ ^ (ν + 1))) := by gcongr; linarith
      _ = _ := by ring

section Symmetry

variable [CompleteSpace V] {ρ τ : ℝ} {f g : ℂ → V}

/-- A real-linear relation of the right-hand side on `ℝ` holds for the solution. -/
theorem solution_real {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
    (hg : Per ρ g) (hρ : 0 < ρ) (hi : Irrational τ)
    (he : ∀ z ∈ strip ρ, g (z + τ) - g z = f z) (h0 : vmean g = 0) (T : V →L[ℝ] V')
    (hT : ∀ x : ℝ, T (f x) = 0) (x : ℝ) : T (g x) = 0 := by
  have hc := hg.continuous hρ
  have hcT : Continuous fun x : ℝ => T (g x) := T.continuous.comp hc
  have h1 : ∀ x : ℝ, g ((x + τ : ℝ) : ℂ) = g x + f x := fun x => by
    have := he x (ofReal_mem_strip hρ x)
    push_cast; rw [← this]; abel
  have hconst := eq_const_of_shift (g := fun x : ℝ => T (g x)) (τ := τ) hcT
    (fun x => by have := hg.periodic hρ x; simp only at this; simp only [this])
    (fun x => by simp only [h1, map_add, hT, add_zero]) hi
  have h2 : ∫ y in (0 : ℝ)..1, T (g y) = 0 := by
    have := vmean_clm hg hρ T
    rwa [h0, map_zero] at this
  have h4 : ∫ y in (0 : ℝ)..1, T (g y) = T (g x) := by
    rw [intervalIntegral.integral_congr (g := fun _ => T (g x)) fun y _ => hconst y x]
    simp
  exact h4.symm.trans h2

/-- Parity of the solution. -/
theorem solution_parity (hg : Per ρ g) (hρ : 0 < ρ) (hi : Irrational τ)
    (he : ∀ z ∈ strip ρ, g (z + τ) - g z = f z) (h0 : vmean g = 0) {s : ℂ}
    (hf : ∀ z ∈ strip ρ, f (-z - τ) = -(s • f z)) :
    ∀ z ∈ strip ρ, g (-z) = s • g z := by
  have hr : Per ρ fun z => g (-z) := by simpa using hg.reflect 0
  have hc := hg.continuous hρ
  have hcr : Continuous fun x : ℝ => g (-(x : ℂ)) := hr.continuous hρ
  have hcs : Continuous fun x : ℝ => s • g x := hc.const_smul s
  have h1 : ∀ x : ℝ, g ((x + τ : ℝ) : ℂ) = g x + f x := fun x => by
    have := he x (ofReal_mem_strip hρ x)
    push_cast; rw [← this]; abel
  have h2 : ∀ x : ℝ, g (-((x + τ : ℝ) : ℂ)) = g (-(x : ℂ)) + s • f x := fun x => by
    have hm := ofReal_mem_strip hρ x
    have hm' := ofReal_mem_strip hρ (-x - τ)
    have e1 := he _ hm'
    have e2 := hf x hm
    push_cast at e1 ⊢
    rw [e2, show -(x : ℂ) - τ + τ = -x by ring] at e1
    rw [show -((x : ℂ) + τ) = -x - τ by ring, ← sub_eq_iff_eq_add', ← neg_sub, e1, neg_neg]
  have hconst := eq_const_of_shift (g := fun x : ℝ => g (-(x : ℂ)) - s • g x) (τ := τ) (hcr.sub hcs)
    (fun x => by
      have a := hg.periodic hρ x; have b := hr.periodic hρ x
      simp only at a b; simp only [a, b])
    (fun x => by simp only [h1, h2, smul_add]; abel) hi
  have m1 : vmean (fun z => g (-z)) = 0 := by
    have := hg.mean_reflect hρ 0
    simpa [h0] using this
  refine hr.eq_of_real (hg.const_smul s) fun x => ?_
  have h3 : ∫ y in (0 : ℝ)..1, (g (-(y : ℂ)) - s • g y) = 0 := by
    rw [intervalIntegral.integral_sub (hcr.intervalIntegrable _ _)
      (hcs.intervalIntegrable _ _), intervalIntegral.integral_smul]
    have e0 : ∫ y in (0 : ℝ)..1, g y = 0 := h0
    have e1 : ∫ y in (0 : ℝ)..1, g (-(y : ℂ)) = 0 := m1
    rw [e0, e1, smul_zero, sub_zero]
  have h4 : ∫ y in (0 : ℝ)..1, (g (-(y : ℂ)) - s • g y) = g (-(x : ℂ)) - s • g x := by
    rw [intervalIntegral.integral_congr (g := fun _ => g (-(x : ℂ)) - s • g x) fun y _ => hconst y x]
    simp
  exact sub_eq_zero.1 (h4.symm.trans h3)

end Symmetry

end Geomnum
