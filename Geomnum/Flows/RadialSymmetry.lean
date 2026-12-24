/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.RadialComponent
import Geomnum.Flows.PeriodicFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial component in the presence of a symmetry

Notation of `Geomnum.Flows.RadialComponent`. Let `X = N ∂_θ + M ∂_φ` and `J = N P + M Q`.

* `radial_momentum_deriv`: `dJ/dt = sdot X R - X H`. If `X H = 0`, then `J` is constant exactly
  when `sdot X R` vanishes.
* `radialVelocity_symmetric`: if `X R = X H = 0`, the velocities of `(s, χ, ρ)`,
  `χ = M θ - N φ`, with and without `R` differ by the common factor `D₀ / D`.
* `eqOn_time_change`: solutions of `x' = g(t) f(x)` and `y' = f(y)` with the same start satisfy
  `x = y ∘ ∫ g`.
* `radial_same_orbit`: for `R` and `H` that depend on `(s, χ, ρ)` only, the motion with `R` runs
  through the same curve in `(s, χ, ρ)` as the motion without `R`, with the time
  `τ(t) = ∫₀ᵗ D₀/D`.
-/

open Filter Topology Set

namespace Geomnum

variable {R H : (Fin 4 → ℝ) → ℝ} {P Q : ℝ × ℝ → ℝ} {z v : Fin 4 → ℝ} {N M : ℝ}

/-- **Balance of the momentum of an angle direction.** -/
theorem radial_momentum_deriv (hR : DifferentiableAt ℝ R z)
    (hP : DifferentiableAt ℝ P (z 0, z 3)) (hQ : DifferentiableAt ℝ Q (z 0, z 3))
    (hv : LagrangeEq (radialForm R P Q) H z v) :
    N * fderiv ℝ P (z 0, z 3) (v 0, v 3) + M * fderiv ℝ Q (z 0, z 3) (v 0, v 3)
      = v 0 * (N * pd R z 1 + M * pd R z 2) - (N * pd H z 1 + M * pd H z 2) := by
  obtain ⟨-, h1, h2, -⟩ := (lagrangeEq_radial_iff hR hP hQ).1 hv
  rw [fderiv_eq_pdS_pdRho, fderiv_eq_pdS_pdRho]
  linear_combination N * h1 + M * h2

/-- The coordinates `(s, χ, ρ)` with `χ = M θ - N φ`. -/
def reduce (N M : ℝ) (z : Fin 4 → ℝ) : Fin 3 → ℝ := ![z 0, M * z 1 - N * z 2, z 3]

/-- **Common factor.** For a symmetric radial component and Hamiltonian the reduced velocities
are proportional. -/
theorem radialVelocity_symmetric (hR : N * pd R z 1 + M * pd R z 2 = 0)
    (hH : N * pd H z 1 + M * pd H z 2 = 0) (hNM : N ≠ 0 ∨ M ≠ 0)
    (hD : radialDet R P Q z ≠ 0) (hD0 : det₀ P Q (z 0, z 3) ≠ 0) :
    reduce N M (radialVelocity R P Q H z) = (det₀ P Q (z 0, z 3) / radialDet R P Q z) •
      reduce N M (radialVelocity 0 P Q H z) := by
  have h0 : pd R z 1 * pd H z 2 = pd R z 2 * pd H z 1 := by
    rcases hNM with h | h
    · have : N * (pd R z 1 * pd H z 2 - pd R z 2 * pd H z 1) = 0 := by
        linear_combination pd H z 2 * hR - pd R z 2 * hH
      linarith [(mul_eq_zero.1 this).resolve_left h]
    · have : M * (pd R z 1 * pd H z 2 - pd R z 2 * pd H z 1) = 0 := by
        linear_combination pd R z 1 * hH - pd H z 1 * hR
      linarith [(mul_eq_zero.1 this).resolve_left h]
  rw [radialVelocity_diff hD hD0]
  ext i
  fin_cases i
  · simp [reduce]
  · simp [reduce]
    linear_combination (radialDet R P Q z)⁻¹ * (pd H z 3 * hR - pd R z 3 * hH)
  · simp [reduce]
    right
    linarith

/-! ### Change of time -/

/-- `x' = g(t) f(x)` and `y' = f(y)` with `x(0) = y(0)` give `x(t) = y(∫₀ᵗ g)`. -/
theorem eqOn_time_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    {U : Set E} (hf : LocallyLipschitzOn U f) {x y : ℝ → E} {g : ℝ → ℝ} {T T' : ℝ}
    (hg : Continuous g)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (g t • f (x t)) t ∧ x t ∈ U)
    (hy : ∀ t ∈ Icc 0 T', HasDerivAt y (f (y t)) t ∧ y t ∈ U)
    (hτ : ∀ t ∈ Icc 0 T, (∫ u in (0 : ℝ)..t, g u) ∈ Icc 0 T') (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 T, x t = y (∫ u in (0 : ℝ)..t, g u) := by
  set τ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, g u with hτdef
  have hτ' : ∀ t, HasDerivAt τ (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hw : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => y (τ t)) (g t • f (y (τ t))) t := fun t ht =>
    HasDerivAt.scomp t (hy _ (hτ t ht)).1 (hτ' t)
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx t ht).1.continuousAt.continuousWithinAt
  have hwc : ContinuousOn (fun t => y (τ t)) (Icc 0 T) := fun t ht =>
    (hw t ht).continuousAt.continuousWithinAt
  set S : Set E := x '' Icc 0 T ∪ (fun t => y (τ t)) '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hwc)
  have hSU : S ⊆ U := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (hx t ht).2
    · exact (hy _ (hτ t ht)).2
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS (hf.mono hSU)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hg.continuousOn
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith (G.toNNReal * L) (fun e => g t • f e) S := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_smul₀, NNReal.coe_mul, mul_assoc]
    refine mul_le_mul ?_ (hL.dist_le_mul a ha b hb) dist_nonneg (NNReal.coe_nonneg _)
    exact (hG t ⟨ht.1, ht.2.le⟩).trans (Real.le_coe_toNNReal G)
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right hv hxc
    (fun t ht => (hx t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) hwc
    (fun t ht => (hw t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    (by simpa [hτdef] using h0) ht

/-! ### The common curve -/

/-- Partial derivative of a function of `(s, χ, ρ)`. -/
noncomputable def pdRed (k : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  fderiv ℝ k u (Pi.single i 1)

/-- Vector field of the reduced motion without radial component. -/
noncomputable def reducedField (N M : ℝ) (P Q : ℝ × ℝ → ℝ) (k : (Fin 3 → ℝ) → ℝ)
    (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (det₀ P Q (u 0, u 2))⁻¹ •
    ![-((N * pdRho P (u 0, u 2) + M * pdRho Q (u 0, u 2)) * pdRed k u 1),
      (N * pdRho P (u 0, u 2) + M * pdRho Q (u 0, u 2)) * pdRed k u 0
        - (N * pdS P (u 0, u 2) + M * pdS Q (u 0, u 2)) * pdRed k u 2,
      (N * pdS P (u 0, u 2) + M * pdS Q (u 0, u 2)) * pdRed k u 1]

lemma pd_reduce {k : (Fin 3 → ℝ) → ℝ} (hk : DifferentiableAt ℝ k (reduce N M z)) :
    pd (fun y => k (reduce N M y)) z 0 = pdRed k (reduce N M z) 0 ∧
    pd (fun y => k (reduce N M y)) z 1 = M * pdRed k (reduce N M z) 1 ∧
    pd (fun y => k (reduce N M y)) z 2 = -(N * pdRed k (reduce N M z) 1) ∧
    pd (fun y => k (reduce N M y)) z 3 = pdRed k (reduce N M z) 2 := by
  let p := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![p 0, M • p 1 - N • p 2, p 3]
  have hL : ∀ y, L y = reduce N M y := fun y => by
    ext i; fin_cases i <;> simp [L, p, reduce]
  have h : HasFDerivAt (fun y => k (reduce N M y)) ((fderiv ℝ k (reduce N M z)).comp L) z := by
    have h1 : HasFDerivAt k (fderiv ℝ k (reduce N M z)) (L z) := by
      rw [hL]; exact hk.hasFDerivAt
    exact (h1.comp z L.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [hL])
  have e0 : reduce N M (Pi.single 0 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [reduce]
  have e1 : reduce N M (Pi.single 1 1) = M • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [reduce]
  have e2 : reduce N M (Pi.single 2 1) = -N • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [reduce]
  have e3 : reduce N M (Pi.single 3 1) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [reduce]
  simp only [pd, h.fderiv, ContinuousLinearMap.comp_apply, hL, e0, e1, e2, e3, map_smul,
    smul_eq_mul, pdRed, neg_mul, and_self]

lemma reduce_radialVelocity {k : (Fin 3 → ℝ) → ℝ} (hk : DifferentiableAt ℝ k (reduce N M z)) :
    reduce N M (radialVelocity 0 P Q (fun y => k (reduce N M y)) z)
      = reducedField N M P Q k (reduce N M z) := by
  obtain ⟨h0, h1, h2, h3⟩ := pd_reduce hk
  have hz : ∀ i, pd (0 : (Fin 4 → ℝ) → ℝ) z i = 0 := fun i => by simp [pd]
  have e0 : reduce N M z 0 = z 0 := rfl
  have e2 : reduce N M z 2 = z 3 := rfl
  rw [reducedField, radialVelocity, radialDet_zero, e0, e2]
  generalize (fun y : Fin 4 → ℝ => k (reduce N M y)) = K at h0 h1 h2 h3 ⊢
  generalize pdRed k (reduce N M z) = w at h0 h1 h2 h3 ⊢
  ext i
  fin_cases i <;> simp [reduce, radialNum, h0, h1, h2, h3, hz] <;> first | ring1 | (ring_nf; simp)

lemma locallyLipschitzOn_reducedField {k : (Fin 3 → ℝ) → ℝ} (hP : ContDiff ℝ 2 P)
    (hQ : ContDiff ℝ 2 Q) (hk : ContDiff ℝ 2 k) :
    LocallyLipschitzOn {u : Fin 3 → ℝ | det₀ P Q (u 0, u 2) ≠ 0} (reducedField N M P Q k) := by
  have hp : ContDiff ℝ 1 fun u : Fin 3 → ℝ => (u 0, u 2) :=
    by fun_prop
  have c : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ 2 G →
      ContDiff ℝ 1 (fun u : Fin 3 → ℝ => pdS G (u 0, u 2)) ∧
      ContDiff ℝ 1 (fun u : Fin 3 → ℝ => pdRho G (u 0, u 2)) := fun {G} hG => by
    have h : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
    exact ⟨(h.comp hp).clm_apply contDiff_const, (h.comp hp).clm_apply contDiff_const⟩
  have ck : ∀ i, ContDiff ℝ 1 (fun u => pdRed k u i) := fun i =>
    (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨p1, p2⟩ := c hP
  obtain ⟨q1, q2⟩ := c hQ
  have hd : ContDiff ℝ 1 fun u : Fin 3 → ℝ => det₀ P Q (u 0, u 2) :=
    (p1.mul q2).sub (p2.mul q1)
  refine locallyLipschitzOn_of_contDiffOn (isOpen_ne_fun hd.continuous continuous_const) ?_
  refine (hd.contDiffOn.inv fun u hu => hu).smul (ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_))
  fin_cases i
  · exact (((contDiff_const.mul p2).add (contDiff_const.mul q2)).mul (ck 1)).neg
  · exact (((contDiff_const.mul p2).add (contDiff_const.mul q2)).mul (ck 0)).sub
      (((contDiff_const.mul p1).add (contDiff_const.mul q1)).mul (ck 2))
  · exact ((contDiff_const.mul p1).add (contDiff_const.mul q1)).mul (ck 1)

/-- **Same curve, different time.** `x` solves the equations of motion with the radial component
`r(s, χ, ρ)`, `y` without it, the Hamiltonian is `k(s, χ, ρ)`, and both start at the same
`(s, χ, ρ)`. Then `x(t)` and `y(τ(t))` agree in `(s, χ, ρ)` for `τ(t) = ∫₀ᵗ D₀/D`. -/
theorem radial_same_orbit {r k : (Fin 3 → ℝ) → ℝ} (hNM : N ≠ 0 ∨ M ≠ 0) (hP : ContDiff ℝ 2 P)
    (hQ : ContDiff ℝ 2 Q) (hr : Differentiable ℝ r) (hk : ContDiff ℝ 2 k) {T T' : ℝ}
    {x y x' y' : ℝ → Fin 4 → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (x' t) t ∧
      LagrangeEq (radialForm (fun z => r (reduce N M z)) P Q) (fun z => k (reduce N M z))
        (x t) (x' t))
    (hy : ∀ t ∈ Icc 0 T', HasDerivAt y (y' t) t ∧
      LagrangeEq (radialForm 0 P Q) (fun z => k (reduce N M z)) (y t) (y' t))
    (hDx : ∀ t ∈ Icc 0 T, det₀ P Q (x t 0, x t 3) ≠ 0 ∧
      radialDet (fun z => r (reduce N M z)) P Q (x t) ≠ 0 ∧
      g t = det₀ P Q (x t 0, x t 3) / radialDet (fun z => r (reduce N M z)) P Q (x t))
    (hDy : ∀ t ∈ Icc 0 T', det₀ P Q (y t 0, y t 3) ≠ 0)
    (hτ : ∀ t ∈ Icc 0 T, (∫ u in (0 : ℝ)..t, g u) ∈ Icc 0 T')
    (h0 : reduce N M (x 0) = reduce N M (y 0)) :
    ∀ t ∈ Icc 0 T, reduce N M (x t) = reduce N M (y (∫ u in (0 : ℝ)..t, g u)) := by
  have hred : ∀ {w : ℝ → Fin 4 → ℝ} {w' : Fin 4 → ℝ} {t : ℝ}, HasDerivAt w w' t →
      HasDerivAt (fun t => reduce N M (w t)) (reduce N M w') t := fun {w w' t} hw => by
    have hi := hasDerivAt_pi.1 hw
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hi 0
    · exact ((hi 1).const_mul M).sub ((hi 2).const_mul N)
    · exact hi 3
  have hrd : ∀ z : Fin 4 → ℝ, DifferentiableAt ℝ (fun z => r (reduce N M z)) z := fun z => by
    have : Differentiable ℝ (reduce N M) := differentiable_pi.2 fun i => by
      fin_cases i <;> simp [reduce] <;> fun_prop
    exact (hr _).comp z (this z)
  have hkd := hk.differentiable (by norm_num)
  refine eqOn_time_change (x := fun t => reduce N M (x t)) (y := fun t => reduce N M (y t))
    (locallyLipschitzOn_reducedField (N := N) (M := M) hP hQ hk) hg (fun t ht => ?_)
    (fun t ht => ?_) hτ h0
  · obtain ⟨h1, h2⟩ := hx t ht
    obtain ⟨d1, d2, d3⟩ := hDx t ht
    refine ⟨?_, d1⟩
    have hv := (radial_solve_iff (hrd _) (hP.differentiable (by norm_num) _)
      (hQ.differentiable (by norm_num) _) d2).1 h2
    obtain ⟨-, r1, r2, -⟩ := pd_reduce (N := N) (M := M) (z := x t) (hr _)
    obtain ⟨-, k1, k2, -⟩ := pd_reduce (N := N) (M := M) (z := x t) (hkd _)
    have hs := radialVelocity_symmetric (N := N) (M := M) (P := P) (Q := Q)
      (H := fun z => k (reduce N M z)) (by rw [r1, r2]; ring) (by rw [k1, k2]; ring) hNM d2 d1
    have := hred h1
    rwa [hv, hs, reduce_radialVelocity (hkd _), ← d3] at this
  · obtain ⟨h1, h2⟩ := hy t ht
    have d1 := hDy t ht
    refine ⟨?_, d1⟩
    have hv := (radial_solve_iff (differentiableAt_const (0 : ℝ))
      (hP.differentiable (by norm_num) _) (hQ.differentiable (by norm_num) _)
      (by rw [show (fun _ => (0 : ℝ)) = (0 : (Fin 4 → ℝ) → ℝ) from rfl, radialDet_zero]
          exact d1)).1 h2
    have := hred h1
    rw [hv] at this
    exact (reduce_radialVelocity (hkd _)) ▸ this

end Geomnum
