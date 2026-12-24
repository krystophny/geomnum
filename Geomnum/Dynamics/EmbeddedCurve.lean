/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.Reversible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Closed curves without self-intersection

A closed curve on the quotient of `E` by the translations `y ↦ y + k q`, `k ∈ ℤ`, is a map `x : ℝ → E` with
`x(θ + 1) = x(θ) + j q`. It has no self-intersection if `x(θ) = x(θ') + k q` holds only for
`θ - θ' ∈ ℤ` (`Simple`). The plane is the case `q = 0`, the cylinder the case `E = ℝ²`, `q = (2π, 0)`.

* `Simple.exists_perturbation`: a `C¹` curve without self-intersection and with `x' ≠ 0` keeps this property
  under perturbations that are small together with their first derivative.
* `simple_of_least_period`: a periodic orbit of an autonomous system has no self-intersection over its
  least period.
-/

open Set Metric Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No self-intersection modulo the translations by multiples of `q`. -/
def Simple (q : E) (x : ℝ → E) : Prop :=
  ∀ (θ θ' : ℝ) (k : ℤ), x θ = x θ' + (k : ℝ) • q → ∃ m : ℤ, θ - θ' = m

/-- The multiples of `q` form a closed set. -/
theorem isClosed_range_int_smul (q : E) : IsClosed (range fun k : ℤ => (k : ℝ) • q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [smul_zero, range_const]; exact isClosed_singleton
  · exact ((isClosedEmbedding_smul_left (𝕜 := ℝ) hq).comp Int.isClosedEmbedding_coe_real).isClosed_range

theorem add_int_of_add_one {x : ℝ → E} {p : E} (h : ∀ θ, x (θ + 1) = x θ + p) (θ : ℝ) (n : ℤ) :
    x (θ + n) = x θ + (n : ℝ) • p := by
  have hn : ∀ (θ : ℝ) (n : ℕ), x (θ + n) = x θ + (n : ℝ) • p := fun θ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, h, ih, add_smul, one_smul, add_assoc]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast hn θ n
  · have h1 := hn (θ + ((-(n : ℤ) : ℤ) : ℝ)) n
    push_cast at h1 ⊢
    rw [neg_add_cancel_right] at h1
    rw [h1, neg_smul, add_neg_cancel_right]

/-- **Curves near a curve without self-intersection.** -/
theorem Simple.exists_perturbation {q : E} {x v : ℝ → E} (hs : Simple q x)
    (hx : ∀ θ, HasDerivAt x (v θ) θ) (hv : Continuous v) (hv0 : ∀ θ, v θ ≠ 0) {j : ℤ}
    (hper : ∀ θ, x (θ + 1) = x θ + (j : ℝ) • q) :
    ∃ η > 0, ∀ K K' : ℝ → E, (∀ θ, HasDerivAt K (K' θ) θ) →
      (∀ θ, K (θ + 1) = K θ + (j : ℝ) • q) → (∀ θ, ‖K θ - x θ‖ ≤ η) → (∀ θ, ‖K' θ - v θ‖ ≤ η) →
      Simple q K := by
  have cx : Continuous x := continuous_iff_continuousAt.2 fun θ => (hx θ).continuousAt
  -- bounds of the velocity
  obtain ⟨c, hc, hcv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
    hv.norm.continuousOn (a := 0) fun θ _ => norm_pos_iff.2 (hv0 θ)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hv.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    hv.continuousOn
  obtain ⟨s₁, hs₁, hs₁v⟩ := Metric.uniformContinuousOn_iff.1 huc (c / 4) (by positivity)
  obtain ⟨s₂, hs₂, hs₂q⟩ : ∃ s₂ > 0, q ≠ 0 → (C + c) * s₂ < ‖q‖ := by
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨1, one_pos, fun h => absurd rfl h⟩
    · have := norm_pos_iff.2 hq
      refine ⟨‖q‖ / (2 * (C + c)), by positivity, fun _ => ?_⟩
      have h1 : (C + c) * (‖q‖ / (2 * (C + c))) = ‖q‖ / 2 := by field_simp
      linarith
  obtain ⟨s, hsd⟩ : ∃ s, s = min (s₁ / 2) (min s₂ (1 / 2)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsd]; positivity
  have hs1 : s < s₁ := by rw [hsd]; exact (min_le_left _ _).trans_lt (by linarith)
  have hs2 : s ≤ s₂ := by rw [hsd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 1 / 2 := by rw [hsd]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- distant parameters
  obtain ⟨S, hS⟩ : ∃ S : Set E, S = range fun k : ℤ => (k : ℝ) • q := ⟨_, rfl⟩
  have hSc : IsClosed S := hS ▸ isClosed_range_int_smul q
  have hSn : S.Nonempty := hS ▸ range_nonempty _
  have hQ : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩ {p : ℝ × ℝ | s ≤ |p.2|}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨d, hd, hdx⟩ := hQ.exists_forall_le'
    (f := fun p : ℝ × ℝ => infDist (x (p.1 + p.2) - x p.1) S) (a := 0)
    ((continuous_infDist_pt S).comp (by fun_prop)).continuousOn fun p hp => by
      refine (hSc.notMem_iff_infDist_pos hSn).1 fun hmem => ?_
      rw [hS] at hmem
      obtain ⟨k, hk⟩ := hmem
      obtain ⟨m, hm⟩ := hs (p.1 + p.2) p.1 k
        (sub_eq_iff_eq_add'.1 hk.symm)
      rw [add_sub_cancel_left] at hm
      have h1 : |p.2| ≤ 1 / 2 := abs_le.2 hp.1.2
      have h2 : s ≤ |p.2| := hp.2
      rw [hm, ← Int.cast_abs] at h1 h2
      have h3 : |m| < 1 := by
        have : ((|m| : ℤ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      rw [Int.abs_lt_one_iff.1 h3] at h2
      simp at h2
      linarith
  refine ⟨min (c / 4) (d / 3), by positivity, fun K K' hK hKper hKx hKv θ θ' k hk => ?_⟩
  have e1 : ∀ θ, ‖K' θ - v θ‖ ≤ c / 4 := fun θ => (hKv θ).trans (min_le_left _ _)
  have e2 : ∀ θ, ‖K θ - x θ‖ ≤ d / 3 := fun θ => (hKx θ).trans (min_le_right _ _)
  -- reduction to `θ' ∈ [0, 1]`, `|θ - θ'| ≤ 1/2`
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = round (θ - θ') := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ - θ' - r := ⟨_, rfl⟩
  have hδ2 : |δ| ≤ 1 / 2 := by rw [hδ, hr]; exact abs_sub_round _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Int.fract θ' := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ Int.fract_nonneg _
  have ht1 : t < 1 := ht ▸ Int.fract_lt_one _
  have hk2 : K (t + δ) - K t = ((k - r * j : ℤ) : ℝ) • q := by
    have h1 : θ' = t + (⌊θ'⌋ : ℤ) := by rw [ht]; exact (Int.fract_add_floor θ').symm
    have h2 : θ = t + δ + ((⌊θ'⌋ + r : ℤ) : ℝ) := by push_cast; linarith
    have h3 := add_int_of_add_one hKper (t + δ) (⌊θ'⌋ + r)
    have h4 := add_int_of_add_one hKper t ⌊θ'⌋
    rw [← h2, hk] at h3
    rw [← h1] at h4
    rw [h4] at h3
    push_cast at h3 ⊢
    have h5 : K (t + δ) = K t + (⌊θ'⌋ : ℝ) • (j : ℝ) • q + (k : ℝ) • q -
        ((⌊θ'⌋ : ℝ) + r) • (j : ℝ) • q := by rw [h3]; abel
    rw [h5]; module
  suffices hδ0 : δ = 0 from ⟨r, by linarith⟩
  rcases lt_or_ge |δ| s with hlt | hge
  · -- nearby parameters
    have hcl : ‖K (t + δ) - K t - δ • v t‖ ≤ c / 2 * |δ| := by
      have h1 := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => K (t + u) - u • v t) (f' := fun u => K' (t + u) - v t) (C := c / 2)
        (fun u _ => by
          have h2 := HasDerivAt.sub ((hK (t + u)).comp_const_add t u)
            ((hasDerivAt_id u).smul_const (v t))
          rw [one_smul] at h2
          exact h2.hasDerivWithinAt) (fun u hu => by
          have hu1 : |u| ≤ |δ| := by
            simpa using abs_sub_left_of_mem_uIcc hu
          have hu2 := abs_le.1 (hu1.trans hδ2)
          have h2 := hs₁v (t + u) ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩ (by
            rw [Real.dist_eq, add_sub_cancel_left]; linarith)
          rw [dist_eq_norm] at h2
          calc _ = ‖(K' (t + u) - v (t + u)) + (v (t + u) - v t)‖ := by congr 1; abel
            _ ≤ c / 4 + c / 4 := (norm_add_le _ _).trans (add_le_add (e1 _) h2.le)
            _ = c / 2 := by ring) left_mem_uIcc right_mem_uIcc
      simp only [add_zero, zero_smul, sub_zero, Real.norm_eq_abs] at h1
      rw [show K (t + δ) - K t - δ • v t = K (t + δ) - δ • v t - K t by abel]
      exact h1
    have hcv' := hcv t ⟨ht0, ht1.le⟩
    have hCv' := hC t ⟨ht0, ht1.le⟩
    have hzero : ((k - r * j : ℤ) : ℝ) • q = 0 := by
      by_contra hne
      have hq : q ≠ 0 := fun h => hne (by rw [h, smul_zero])
      have hi : (k - r * j : ℤ) ≠ 0 := fun h => hne (by rw [h]; simp)
      have h2 : ‖q‖ ≤ ‖((k - r * j : ℤ) : ℝ) • q‖ := by
        rw [norm_smul, Real.norm_eq_abs, ← Int.cast_abs]
        have : (1 : ℝ) ≤ ((|k - r * j| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hi
        nlinarith [norm_nonneg q]
      have h3 : ‖K (t + δ) - K t‖ ≤ (C + c) * |δ| := by
        calc _ = ‖(K (t + δ) - K t - δ • v t) + δ • v t‖ := by congr 1; abel
          _ ≤ c / 2 * |δ| + |δ| * C := (norm_add_le _ _).trans (add_le_add hcl (by
              rw [norm_smul, Real.norm_eq_abs]; gcongr))
          _ ≤ _ := by nlinarith [abs_nonneg δ]
      rw [hk2] at h3
      have h4 : (C + c) * |δ| ≤ (C + c) * s₂ := by gcongr; linarith
      linarith [hs₂q hq]
    rw [hk2, hzero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hcl
    have : |δ| * c ≤ |δ| * ‖v t‖ := by gcongr
    exact abs_eq_zero.1 (le_antisymm (by nlinarith) (abs_nonneg δ))
  · -- distant parameters
    exfalso
    have h1 := hdx (t, δ) ⟨⟨⟨ht0, ht1.le⟩, abs_le.1 hδ2⟩, hge⟩
    have h2 : infDist (x (t + δ) - x t) S ≤ dist (x (t + δ) - x t) (((k - r * j : ℤ) : ℝ) • q) :=
      infDist_le_dist_of_mem (hS ▸ ⟨_, rfl⟩)
    rw [← hk2, dist_eq_norm, show x (t + δ) - x t - (K (t + δ) - K t) =
      -(K (t + δ) - x (t + δ)) + (K t - x t) by abel] at h2
    have h3 := (norm_add_le (-(K (t + δ) - x (t + δ))) (K t - x t)).trans
      (add_le_add ((norm_neg _).trans_le (e2 _)) (e2 _))
    linarith

/-- **Orbits over their least period.** Let `f` and `U` be invariant under the translation by `q`, and let
`x` be an orbit with `x(θ + 1) = x(θ) + j q` that returns to `x(0)` modulo `q` at no time in `(0, 1)`. Then
it has no self-intersection. -/
theorem simple_of_least_period {f : E → E} {U : Set E} (hf : LocallyLipschitzOn U f) {q : E}
    (hU : ∀ y ∈ U, ∀ k : ℤ, y + (k : ℝ) • q ∈ U ∧ f (y + (k : ℝ) • q) = f y) {x : ℝ → E}
    (hx : ∀ θ, HasDerivAt x (f (x θ)) θ) (hxU : ∀ θ, x θ ∈ U) {j : ℤ}
    (hper : ∀ θ, x (θ + 1) = x θ + (j : ℝ) • q)
    (hleast : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, x θ ≠ x 0 + (k : ℝ) • q) : Simple q x := by
  intro θ θ' k hk
  -- the relation holds for all later and earlier times
  have h1 : x (θ - θ') = x 0 + (k : ℝ) • q := by
    have h2 := eqOn_of_locallyLipschitz hf (t₀ := θ') (a := -|θ'| - 1) (b := |θ'| + 1)
      (y := fun t => x (t + (θ - θ'))) (z := fun t => x t + (k : ℝ) • q)
      ⟨by linarith [neg_abs_le θ'], by linarith [le_abs_self θ']⟩
      (fun t _ => ⟨(hx _).comp_add_const t (θ - θ'), hxU _⟩)
      (fun t _ => ⟨by
        have := (hx t).add_const ((k : ℝ) • q)
        rwa [← (hU _ (hxU t) k).2] at this, (hU _ (hxU t) k).1⟩)
      (by simp only [add_sub_cancel]; exact hk)
      (show (0 : ℝ) ∈ Ioo (-|θ'| - 1) (|θ'| + 1) from
        ⟨by linarith [abs_nonneg θ'], by linarith [abs_nonneg θ']⟩)
    simpa using h2
  by_contra hne
  have hfr : Int.fract (θ - θ') ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(Int.fract_nonneg _).lt_of_ne fun h => hne ⟨⌊θ - θ'⌋, ?_⟩, Int.fract_lt_one _⟩
    have := Int.fract_add_floor (θ - θ')
    linarith
  refine hleast _ hfr (k - ⌊θ - θ'⌋ * j) ?_
  have h3 := add_int_of_add_one hper (Int.fract (θ - θ')) ⌊θ - θ'⌋
  rw [Int.fract_add_floor, h1] at h3
  have h4 : x (Int.fract (θ - θ')) = x 0 + (k : ℝ) • q - (⌊θ - θ'⌋ : ℝ) • (j : ℝ) • q := by
    rw [h3]; abel
  rw [h4]; push_cast; module

end Geomnum
