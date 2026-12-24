/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Every 2-form on a bounded planar open set is exact

`exists_curl_eq`: for a bounded open `V ⊆ ℝ²` and `f ∈ C¹(V)` there is `a ∈ C¹(V)` with
`∂₁a₂ - ∂₂a₁ = f` on `V`. `V` may have any number of holes and `f` may be unbounded near the
boundary.

For `g ∈ C¹` with compact support and a point `w`, the field

  `a(x) = ∫₁^∞ t g(w + t (x - w)) dt · (u₂, -u₁)`, `u = x - w`,

satisfies `curl a = g` on `ℝ² \ {w}` and vanishes outside every ball around `w` that contains the
support of `g` (`coneField_curl`, `coneField_eq_zero`). A partition of unity splits `f` into pieces
`f_k` with support in small balls around `y_k ∈ V`. With the boundary point `w_k ∉ V` closest to
`y_k` the fields `a_k` are smooth in `V` and only finitely many of them are nonzero near a given
point of `V`, so their sum is the solution.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace Geomnum

section Cone

variable {w : Fin 2 → ℝ} {g : (Fin 2 → ℝ) → ℝ} {ρ : ℝ}

/-- `∫₁ᵀ t g(w + t (x - w)) dt`. -/
noncomputable def coneInt (w : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) (T : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, t * g (w + t • (x - w))

/-- The field `a` of the module description. `ρ` is the radius of a ball around `w` that contains
the support of `g`, so the integral ends at `t = ρ / |x - w| + 1`. -/
noncomputable def coneField (w : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) (ρ : ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  coneInt w g (ρ / ‖x - w‖ + 1) x • ![(x - w) 1, -(x - w) 0]

theorem contDiff_coneInt (hg : ContDiff ℝ 1 g) (T : ℝ) : ContDiff ℝ 1 (coneInt w g T) :=
  ContDiff.parametric_intervalIntegral (n := 1)
    (f := fun z : (Fin 2 → ℝ) × ℝ => z.2 * g (w + z.2 • (z.1 - w)))
    (contDiff_snd.mul (hg.comp (by fun_prop)))

theorem apply_eq_zero (hs : ∀ x, ρ < ‖x - w‖ → g x = 0) {x : Fin 2 → ℝ} (hx : x ≠ w) {t : ℝ}
    (ht : ρ / ‖x - w‖ < t) (ht0 : 0 ≤ t) : g (w + t • (x - w)) = 0 := by
  have h1 : 0 < ‖x - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  refine hs _ ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
  exact (div_lt_iff₀ h1).1 ht

theorem coneInt_eq (hg : Continuous g) (hρ : 0 ≤ ρ) (hs : ∀ x, ρ < ‖x - w‖ → g x = 0)
    {x : Fin 2 → ℝ} (hx : x ≠ w) {T : ℝ} (hT : ρ / ‖x - w‖ + 1 ≤ T) :
    coneInt w g (ρ / ‖x - w‖ + 1) x = coneInt w g T x := by
  have hc : Continuous fun t : ℝ => t * g (w + t • (x - w)) := by fun_prop
  have h0 : 0 ≤ ρ / ‖x - w‖ := by positivity
  rw [coneInt, coneInt, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 1 (ρ / ‖x - w‖ + 1)) (hc.intervalIntegrable _ T)]
  have h1 : ∫ t in (ρ / ‖x - w‖ + 1)..T, t * g (w + t • (x - w)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
    rw [uIcc_of_le hT] at ht
    show t * g _ = 0
    rw [apply_eq_zero hs hx (by linarith [ht.1]) (by linarith [ht.1]), mul_zero]
  rw [h1, add_zero]

/-- The field vanishes outside the ball. -/
theorem coneField_eq_zero (hρ : 0 ≤ ρ) (hs : ∀ x, ρ < ‖x - w‖ → g x = 0) {x : Fin 2 → ℝ}
    (hx : ρ < ‖x - w‖) : coneField w g ρ x = 0 := by
  have h1 : 0 < ‖x - w‖ := hρ.trans_lt hx
  have hxw : x ≠ w := fun h => by simp [h] at h1
  have h2 : ρ / ‖x - w‖ < 1 := (div_lt_one h1).2 hx
  have h3 : coneInt w g (ρ / ‖x - w‖ + 1) x = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
    rw [uIcc_of_le (by linarith [div_nonneg hρ h1.le])] at ht
    show t * g _ = 0
    rw [apply_eq_zero hs hxw (h2.trans_le ht.1) (by linarith [ht.1]), mul_zero]
  rw [coneField, h3, zero_smul]

/-- Near a point `x₀ ≠ w` the upper limit of the integral can be fixed. -/
theorem coneField_eventuallyEq (hg : Continuous g) (hρ : 0 ≤ ρ)
    (hs : ∀ x, ρ < ‖x - w‖ → g x = 0) {x₀ : Fin 2 → ℝ} (hx : x₀ ≠ w) :
    ∃ T, 1 ≤ T ∧ ρ / ‖x₀ - w‖ < T ∧
      coneField w g ρ =ᶠ[𝓝 x₀] fun x => coneInt w g T x • ![(x - w) 1, -(x - w) 0] := by
  have h1 : 0 < ‖x₀ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖x₀ - w‖ / 2 < ‖x - w‖ :=
    (by fun_prop : Continuous fun x : Fin 2 → ℝ => ‖x - w‖).continuousAt.eventually
      (lt_mem_nhds (half_lt_self h1))
  have h3 : ∀ x : Fin 2 → ℝ, ‖x₀ - w‖ / 2 < ‖x - w‖ →
      ρ / ‖x - w‖ + 1 ≤ ρ / (‖x₀ - w‖ / 2) + 1 := fun x hx => by
    gcongr
  refine ⟨ρ / (‖x₀ - w‖ / 2) + 1, by
    have : 0 ≤ ρ / (‖x₀ - w‖ / 2) := by positivity
    linarith, by
    have := h3 x₀ (half_lt_self h1)
    linarith, ?_⟩
  filter_upwards [h2] with x hx'
  have hxw : x ≠ w := fun h => by
    rw [h, sub_self, norm_zero] at hx'
    linarith
  rw [coneField, coneInt_eq hg hρ hs hxw (h3 x hx')]

theorem contDiffAt_coneField (hg : ContDiff ℝ 1 g) (hρ : 0 ≤ ρ)
    (hs : ∀ x, ρ < ‖x - w‖ → g x = 0) {x₀ : Fin 2 → ℝ} (hx : x₀ ≠ w) :
    ContDiffAt ℝ 1 (coneField w g ρ) x₀ := by
  obtain ⟨T, -, -, h⟩ := coneField_eventuallyEq hg.continuous hρ hs hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  refine ((contDiff_coneInt hg T).smul (contDiff_pi.2 fun i => ?_)).contDiffAt
  fin_cases i
  · show ContDiff ℝ 1 fun x : Fin 2 → ℝ => (x - w) 1
    exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).comp (contDiff_id.sub contDiff_const)
  · show ContDiff ℝ 1 fun x : Fin 2 → ℝ => -(x - w) 0
    exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).comp (contDiff_id.sub contDiff_const)).neg

/-- The derivative of the integral along the ray from `w`. -/
theorem fderiv_coneInt (hg : ContDiff ℝ 1 g) {T : ℝ} {x : Fin 2 → ℝ}
    (hT : g (w + T • (x - w)) = 0) :
    fderiv ℝ (coneInt w g T) x (x - w) = -g x - 2 * coneInt w g T x := by
  set u := x - w with hu
  have hG : ContDiff ℝ 1 fun z : (Fin 2 → ℝ) × ℝ => z.2 * g (w + z.2 • (z.1 - w)) :=
    contDiff_snd.mul (hg.comp (by fun_prop))
  have h1 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun x t => t * g (w + t • (x - w))) (x₀ := x) (a := 1) (b := T) (u := univ) univ_mem
    hG.contDiffOn
  have hdg : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y =>
    (hg.differentiable one_ne_zero y).hasFDerivAt
  have h2 : ∀ t : ℝ, fderiv ℝ (fun x : Fin 2 → ℝ => t * g (w + t • (x - w))) x =
      (t * t) • fderiv ℝ g (w + t • u) := fun t => by
    have h3 : HasFDerivAt (fun x : Fin 2 → ℝ => w + t • (x - w))
        (t • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
      (((hasFDerivAt_id x).sub_const w).const_smul t).const_add w
    have h4 : HasFDerivAt (fun x : Fin 2 → ℝ => t * g (w + t • (x - w))) _ x :=
      (HasFDerivAt.comp x (hdg (w + t • (x - w))) h3).const_mul t
    rw [h4.fderiv]
    ext v
    simp [hu]
    ring
  have hcd : Continuous fun t : ℝ => (t * t) • fderiv ℝ g (w + t • u) :=
    (by fun_prop : Continuous fun t : ℝ => t * t).smul
      ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop))
  have h5 : fderiv ℝ (coneInt w g T) x u = ∫ t in (1 : ℝ)..T, t * t * fderiv ℝ g (w + t • u) u := by
    have h6 : HasFDerivAt (coneInt w g T) _ x := h1
    rw [h6.fderiv]
    simp only [h2]
    rw [ContinuousLinearMap.intervalIntegral_apply (hcd.intervalIntegrable _ _)]
    simp
  have h7 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * t * g (w + t • u))
      (2 * (t * g (w + t • u)) + t * t * fderiv ℝ g (w + t • u) u) t := fun t => by
    have h8 : HasDerivAt (fun t : ℝ => w + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add w
    have h9 : HasDerivAt (fun t : ℝ => g (w + t • u)) (fderiv ℝ g (w + t • u) u) t :=
      (hdg _).comp_hasDerivAt t h8
    have h10 : HasDerivAt (fun t : ℝ => t * t) (1 * t + t * 1) t :=
      (hasDerivAt_id' t).mul (hasDerivAt_id' t)
    refine HasDerivAt.congr_deriv (h10.mul h9) ?_
    ring
  have i1 : Continuous fun t : ℝ => t * g (w + t • u) :=
    continuous_id.mul (hg.continuous.comp (by fun_prop))
  have i2 : Continuous fun t : ℝ => t * t * fderiv ℝ g (w + t • u) u :=
    (by fun_prop : Continuous fun t : ℝ => t * t).mul
      (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const)
  have h11 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := T)
    (fun t _ => h7 t) (((continuous_const.mul i1).add i2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun t => 2 * (t * g (w + t • u)))
    (g := fun t => t * t * fderiv ℝ g (w + t • u) u)
    ((continuous_const.mul i1).intervalIntegrable _ _) (i2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hT] at h11
  have h12 : w + (1 : ℝ) • u = x := by rw [one_smul, hu]; abel
  rw [h12] at h11
  rw [h5, coneInt]
  linarith

/-- `curl a = g` away from `w`. -/
theorem coneField_curl (hg : ContDiff ℝ 1 g) (hρ : 0 ≤ ρ) (hs : ∀ x, ρ < ‖x - w‖ → g x = 0)
    {x : Fin 2 → ℝ} (hx : x ≠ w) :
    fderiv ℝ (fun y => coneField w g ρ y 1) x (Pi.single 0 1) -
      fderiv ℝ (fun y => coneField w g ρ y 0) x (Pi.single 1 1) = g x := by
  obtain ⟨T, hT1, hT, h⟩ := coneField_eventuallyEq hg.continuous hρ hs hx
  have hF : HasFDerivAt (coneInt w g T) (fderiv ℝ (coneInt w g T) x) x :=
    ((contDiff_coneInt hg T).differentiable one_ne_zero x).hasFDerivAt
  have hp : ∀ k, HasFDerivAt (fun y : Fin 2 → ℝ => (y - w) k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k) x := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).hasFDerivAt (x := x)).sub_const
      (w k)
  have h1 : HasFDerivAt (fun y => coneField w g ρ y 1) _ x :=
    (hF.mul (hp 0)).neg.congr_of_eventuallyEq (h.mono fun y hy => by
      simp only [hy]; simp; ring)
  have h0 : HasFDerivAt (fun y => coneField w g ρ y 0) _ x :=
    (hF.mul (hp 1)).congr_of_eventuallyEq (h.mono fun y hy => by simp [hy])
  have h2 := fderiv_coneInt (w := w) hg (T := T) (x := x)
    (apply_eq_zero hs hx hT (by linarith))
  have h3 : x - w = (x - w) 0 • Pi.single 0 1 + (x - w) 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [h3, map_add, map_smul, map_smul] at h2
  rw [h1.fderiv, h0.fderiv]
  simp at h2 ⊢
  linarith

end Cone

section Cover

variable {V : Set (Fin 2 → ℝ)}

/-- A locally finite cover of a bounded open set by balls that are small compared to their distance
from the complement. -/
theorem exists_ball_cover (hV : IsOpen V) (hb : Bornology.IsBounded V) :
    ∃ (A : Type) (y : A → Fin 2 → ℝ), (∀ k, y k ∈ V) ∧
      (∀ x ∈ V, ∃ k, x ∈ ball (y k) (infDist (y k) Vᶜ / 4)) ∧
      ∀ c > 0, {k | c ≤ infDist (y k) Vᶜ}.Finite := by
  have hne : (Vᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (Fin 2 → ℝ) hb
  have hcl : IsClosed Vᶜ := hV.isClosed_compl
  have hpos : ∀ x ∈ V, 0 < infDist x Vᶜ := fun x hx =>
    (hcl.notMem_iff_infDist_pos hne).1 fun h => h hx
  have hmem : ∀ x, 0 < infDist x Vᶜ → x ∈ V := fun x hx => by
    by_contra h
    exact hx.ne' (infDist_zero_of_mem h)
  let C : ℕ → Set (Fin 2 → ℝ) := fun n =>
    {x | 1 / ((n : ℝ) + 2) ≤ infDist x Vᶜ ∧ (n = 0 ∨ infDist x Vᶜ ≤ 1 / ((n : ℝ) + 1))}
  have hCV : ∀ n, C n ⊆ V := fun n x hx => hmem x (lt_of_lt_of_le (by positivity) hx.1)
  have hcont : Continuous fun x : Fin 2 → ℝ => infDist x Vᶜ := continuous_infDist_pt _
  have hC : ∀ n, IsCompact (C n) := fun n => by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (hb.subset (hCV n))
    refine IsClosed.inter (s₁ := {x | 1 / ((n : ℝ) + 2) ≤ infDist x Vᶜ})
      (s₂ := {x | n = 0 ∨ infDist x Vᶜ ≤ 1 / ((n : ℝ) + 1)})
      (isClosed_le continuous_const hcont) ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, false_or]
      exact isClosed_le hcont continuous_const
  have hfin : ∀ n, ∃ t : Finset (Fin 2 → ℝ), (∀ x ∈ t, x ∈ C n) ∧
      C n ⊆ ⋃ x ∈ t, ball x (infDist x Vᶜ / 4) := fun n => by
    obtain ⟨t, h1, h2⟩ := (hC n).elim_nhds_subcover (fun x => ball x (infDist x Vᶜ / 4))
      fun x hx => ball_mem_nhds _ (by have := hpos x (hCV n hx); positivity)
    exact ⟨t, h1, h2⟩
  choose t ht1 ht2 using hfin
  refine ⟨Σ n, {x // x ∈ t n}, fun k => k.2.1, fun k => hCV _ (ht1 _ _ k.2.2), ?_, ?_⟩
  · intro x hx
    have h1 : ∃ n, x ∈ C n := by
      have h2 : ∃ n : ℕ, 1 / ((n : ℝ) + 2) ≤ infDist x Vᶜ := by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos x hx)
        refine ⟨n, le_trans ?_ hn.le⟩
        gcongr
        norm_num
      classical
      refine ⟨Nat.find h2, Nat.find_spec h2, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find h2) with h3 | h3
      · exact Or.inl h3
      · right
        have h4 := Nat.find_min h2 (Nat.sub_lt h3 one_pos)
        rw [not_le] at h4
        refine h4.le.trans (le_of_eq ?_)
        have h5 : ((Nat.find h2 - 1 : ℕ) : ℝ) = (Nat.find h2 : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt h3)]; simp
        rw [h5]
        congr 1; ring
    obtain ⟨n, hn⟩ := h1
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht2 n hn)
    exact ⟨⟨n, z, hz⟩, hxz⟩
  · intro c hc
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
    refine Set.Finite.subset (Finset.finite_toSet
      ((Finset.range (N + 1)).sigma fun n => (t n).attach)) fun k hk => ?_
    simp only [Finset.coe_sigma, mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
      Finset.mem_attach, and_true]
    rcases (ht1 _ _ k.2.2).2 with h | h
    · omega
    · by_contra h1
      rw [not_lt] at h1
      have h2 : (N : ℝ) + 1 ≤ k.1 := by exact_mod_cast h1
      have h3 : 1 / ((k.1 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr; linarith
      have : c ≤ infDist k.2.1 Vᶜ := hk
      linarith

end Cover

/-- **Every 2-form on a bounded planar open set is exact.** -/
theorem exists_curl_eq {V : Set (Fin 2 → ℝ)} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f V) :
    ∃ a : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiffOn ℝ 1 a V ∧ ∀ x ∈ V,
      fderiv ℝ (fun y => a y 1) x (Pi.single 0 1) -
        fderiv ℝ (fun y => a y 0) x (Pi.single 1 1) = f x := by
  classical
  obtain ⟨A, y, hyV, hcov, hfin⟩ := exists_ball_cover hV hb
  have hne : (Vᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (Fin 2 → ℝ) hb
  have hcl : IsClosed Vᶜ := hV.isClosed_compl
  set d : (Fin 2 → ℝ) → ℝ := fun x => infDist x Vᶜ
  have hpos : ∀ x ∈ V, 0 < d x := fun x hx =>
    (hcl.notMem_iff_infDist_pos hne).1 fun h => h hx
  have hmem : ∀ x, 0 < d x → x ∈ V := fun x hx => by
    by_contra h
    exact hx.ne' (infDist_zero_of_mem h)
  have hlip : ∀ x z, d x ≤ d z + dist x z := fun x z => infDist_le_infDist_add_dist
  -- bump functions on the balls
  let φ : ∀ k, ContDiffBump (y k) := fun k =>
    ⟨d (y k) / 8, d (y k) / 4, by have := hpos _ (hyV k); positivity,
      by have := hpos _ (hyV k); linarith⟩
  have hφ0 : ∀ k x, φ k x ≠ 0 → dist x (y k) < d (y k) / 4 := fun k x hx => by
    have : x ∈ Function.support (φ k) := hx
    rwa [(φ k).support_eq] at this
  -- near a point of `V` only finitely many indices matter
  have hloc : ∀ x₀ ∈ V, ∃ F : Finset A, ∀ x ∈ ball x₀ (d x₀ / 2), ∀ k, k ∉ F →
      d (y k) < 2 / 5 * d x := fun x₀ hx₀ => by
    refine ⟨(hfin (d x₀ / 5) (by have := hpos _ hx₀; positivity)).toFinset, fun x hx k hk => ?_⟩
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_le] at hk
    have h1 := hlip x₀ x
    rw [dist_comm] at h1
    have h2 := mem_ball.1 hx
    linarith
  have hφF : ∀ {x k}, d (y k) < 2 / 5 * d x → φ k x = 0 := fun {x k} h => by
    by_contra h1
    have h2 := hφ0 k x h1
    have h3 := hlip x (y k)
    have h4 : 0 < d (y k) := hpos _ (hyV k)
    linarith
  set S : (Fin 2 → ℝ) → ℝ := fun x => ∑ᶠ k, φ k x
  have hSF : ∀ {F : Finset A} {x}, (∀ k ∉ F, d (y k) < 2 / 5 * d x) → S x = ∑ k ∈ F, φ k x :=
    fun {F x} h => finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra h1
      exact hk (hφF (h k h1))
  have hball : ∀ x₀ ∈ V, ball x₀ (d x₀ / 2) ∈ 𝓝 x₀ := fun x₀ hx₀ =>
    ball_mem_nhds _ (by have := hpos _ hx₀; positivity)
  have hSc : ∀ x₀ ∈ V, ContDiffAt ℝ 1 S x₀ := fun x₀ hx₀ => by
    obtain ⟨F, hF⟩ := hloc x₀ hx₀
    refine ContDiffAt.congr_of_eventuallyEq (f := fun x => ∑ k ∈ F, φ k x)
      (ContDiffAt.sum fun k _ => (φ k).contDiff.contDiffAt) ?_
    filter_upwards [hball x₀ hx₀] with x hx
    exact hSF (hF x hx)
  have hSpos : ∀ x ∈ V, 0 < S x := fun x hx => by
    obtain ⟨F, hF⟩ := hloc x hx
    have hx' := hF x (mem_ball_self (by have := hpos _ hx; positivity))
    rw [hSF hx']
    obtain ⟨k, hk⟩ := hcov x hx
    have h1 : 0 < φ k x := (φ k).pos_of_mem_ball hk
    refine Finset.sum_pos' (fun k _ => (φ k).nonneg) ⟨k, ?_, h1⟩
    by_contra h2
    exact h1.ne' (hφF (hx' k h2))
  -- the pieces of `f`
  let fk : A → (Fin 2 → ℝ) → ℝ := fun k x => φ k x * (f x / S x)
  have hfk : ∀ k, ContDiff ℝ 1 (fk k) := fun k => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · exact (φ k).contDiff.contDiffAt.mul ((hf.contDiffAt (hV.mem_nhds hx)).div (hSc x hx)
        (hSpos x hx).ne')
    · have h1 : x ∉ tsupport (φ k) := fun h => by
        rw [(φ k).tsupport_eq] at h
        have h2 : dist x (y k) ≤ d (y k) / 4 := h
        have h3 := hlip (y k) x
        have h4 : d x = 0 := infDist_zero_of_mem hx
        have h5 := hpos _ (hyV k)
        rw [dist_comm] at h3
        linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
      simp [fk, hz]
  -- the closest boundary points
  have hw : ∀ k, ∃ w ∈ Vᶜ, d (y k) = dist (y k) w := fun k => hcl.exists_infDist_eq_dist hne _
  choose w hwV hwd using hw
  let ρ : A → ℝ := fun k => 5 / 4 * d (y k)
  have hρ : ∀ k, 0 ≤ ρ k := fun k => by have := hpos _ (hyV k); positivity
  have hsupp : ∀ k x, ρ k < ‖x - w k‖ → fk k x = 0 := fun k x hx => by
    have : φ k x = 0 := by
      by_contra h1
      have h2 := hφ0 k x h1
      have h3 := dist_triangle x (y k) (w k)
      rw [← hwd k] at h3
      rw [← dist_eq_norm] at hx
      simp only [ρ] at hx
      linarith
    simp [fk, this]
  let ak : A → (Fin 2 → ℝ) → Fin 2 → ℝ := fun k => coneField (w k) (fk k) (ρ k)
  have hak0 : ∀ {x k}, x ∈ V → d (y k) < 2 / 5 * d x → ak k x = 0 := fun {x k} hx h => by
    refine coneField_eq_zero (hρ k) (hsupp k) ?_
    rw [← dist_eq_norm]
    have h1 : d x ≤ dist x (w k) := infDist_le_dist_of_mem (hwV k)
    have h2 := hpos x hx
    simp only [ρ]
    linarith
  have hwne : ∀ k, ∀ x ∈ V, x ≠ w k := fun k x hx h => hwV k (h ▸ hx)
  have hsum : ∀ x₀ ∈ V, ∃ F : Finset A,
      (fun x => ∑ᶠ k, ak k x) =ᶠ[𝓝 x₀] (fun x => ∑ k ∈ F, ak k x) ∧
      ∑ k ∈ F, fk k x₀ = f x₀ := fun x₀ hx₀ => by
    obtain ⟨F, hF⟩ := hloc x₀ hx₀
    refine ⟨F, ?_, ?_⟩
    · filter_upwards [hball x₀ hx₀, hV.mem_nhds hx₀] with x hx hxV
      refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
      by_contra h1
      exact hk (hak0 hxV (hF x hx k h1))
    · have h1 := hSF (hF x₀ (mem_ball_self (by have := hpos _ hx₀; positivity)))
      simp only [fk]
      rw [← Finset.sum_mul, ← h1, mul_div_cancel₀ _ (hSpos x₀ hx₀).ne']
  have hakc : ∀ k, ∀ x ∈ V, ContDiffAt ℝ 1 (ak k) x := fun k x hx =>
    contDiffAt_coneField (hfk k) (hρ k) (hsupp k) (hwne k x hx)
  refine ⟨fun x => ∑ᶠ k, ak k x, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨F, hF, -⟩ := hsum x hx
    exact ((ContDiffAt.sum fun k _ => hakc k x hx).congr_of_eventuallyEq hF).contDiffWithinAt
  · obtain ⟨F, hF, hFf⟩ := hsum x hx
    have h1 : ∀ i, HasFDerivAt (fun z => (∑ᶠ k, ak k z) i)
        (∑ k ∈ F, fderiv ℝ (fun z => ak k z i) x) x := fun i => by
      refine HasFDerivAt.congr_of_eventuallyEq (f := fun z => ∑ k ∈ F, ak k z i) ?_
        (hF.mono fun z hz => by
          show (∑ᶠ k, ak k z) i = _
          rw [show (∑ᶠ k, ak k z) = ∑ k ∈ F, ak k z from hz, Finset.sum_apply])
      exact HasFDerivAt.fun_sum fun k _ =>
        ((contDiffAt_pi.1 (hakc k x hx) i).differentiableAt one_ne_zero).hasFDerivAt
    rw [(h1 1).fderiv, (h1 0).fderiv, _root_.sum_apply, _root_.sum_apply,
      ← Finset.sum_sub_distrib, ← hFf]
    exact Finset.sum_congr rfl fun k _ =>
      coneField_curl (hfk k) (hρ k) (hsupp k) (hwne k x hx)

end Geomnum
