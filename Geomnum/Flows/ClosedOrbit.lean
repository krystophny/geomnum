/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.Reversible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Closed orbits of planar systems with a first integral

`exists_period`: let `f` be a locally Lipschitz vector field on an open subset of the plane with a
`C¹` first integral `H`. An orbit that stays in a compact set without zeros of `f` and `dH` for all
`t ≥ 0` is periodic. The plane may be a covering of a cylinder: `f` and `H` are invariant under
translations by multiples of `e`, the orbit stays in a compact set up to such translations, and
then `z (t + T) = z t + k e` with an integer `k`. The plane itself is the case `e = 0`.

Proof. The points `z n`, translated back to the compact set, accumulate at a point `x`. Near `x` the
map `y ↦ (H y, ⟨f x, y⟩)` is injective, and `⟨f x, y⟩` increases along orbits. So of two returns
to a small neighbourhood of `x`, one orbit segment reaches the other point within a short time.
-/

open Set Filter Topology

namespace Geomnum.ClosedOrbit

variable {f : ℝ × ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ} {U K : Set (ℝ × ℝ)} {e : ℝ × ℝ} {z : ℝ → ℝ × ℝ}

/-- The functional `⟨v, ·⟩`. -/
noncomputable def pairing (v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem pairing_apply (v y : ℝ × ℝ) : pairing v y = v.1 * y.1 + v.2 * y.2 := by
  simp [pairing]

theorem pairing_self_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < pairing v v := by
  rw [pairing_apply]
  rcases eq_or_ne v.1 0 with h | h
  · have : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    linarith [mul_self_nonneg v.1, mul_self_pos.2 this]
  · linarith [mul_self_nonneg v.2, mul_self_pos.2 h]

/-- A functional that annihilates `v ≠ 0` and is not zero separates points together with
`⟨v, ·⟩`. -/
theorem prod_injective {L : ℝ × ℝ →L[ℝ] ℝ} {v : ℝ × ℝ} (hL : L ≠ 0) (hv : v ≠ 0) (h : L v = 0) :
    Function.Injective (L.prod (pairing v)) := by
  have hLv : ∀ y : ℝ × ℝ, L y = L (1, 0) * y.1 + L (0, 1) * y.2 := fun y => by
    have : y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have hpos := pairing_self_pos hv
  rw [pairing_apply] at hpos
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 : L y = 0 := congrArg Prod.fst hy
  have h2 : pairing v y = 0 := congrArg Prod.snd hy
  rw [pairing_apply] at h2
  rw [hLv] at h h1
  set p := L (1, 0)
  set q := L (0, 1)
  have hpq : ¬(p = 0 ∧ q = 0) := fun ⟨hp, hq⟩ => hL (by
    ext <;> simp <;> assumption)
  have hw : (v.2 * y.1 - v.1 * y.2) * (p * v.2 - q * v.1) = 0 := by
    linear_combination (v.1 * v.1 + v.2 * v.2) * h1 - (p * v.1 + q * v.2) * h2
  have hne : p * v.2 - q * v.1 ≠ 0 := fun h0 => hpq ⟨by
    refine (mul_eq_zero.1 (?_ : p * (v.1 * v.1 + v.2 * v.2) = 0)).resolve_right hpos.ne'
    linear_combination v.1 * h + v.2 * h0, by
    refine (mul_eq_zero.1 (?_ : q * (v.1 * v.1 + v.2 * v.2) = 0)).resolve_right hpos.ne'
    linear_combination v.2 * h - v.1 * h0⟩
  have hw0 := (mul_eq_zero.1 hw).resolve_right hne
  ext
  · refine (mul_eq_zero.1 (?_ : y.1 * (v.1 * v.1 + v.2 * v.2) = 0)).resolve_right hpos.ne'
    linear_combination v.1 * h2 + v.2 * hw0
  · refine (mul_eq_zero.1 (?_ : y.2 * (v.1 * v.1 + v.2 * v.2) = 0)).resolve_right hpos.ne'
    linear_combination v.2 * h2 - v.1 * hw0

/-- `y ↦ (H y, ⟨v, y⟩)` is injective near a regular point. -/
theorem exists_injOn {x v : ℝ × ℝ} (hH : ContDiffAt ℝ 1 H x) (hd : fderiv ℝ H x ≠ 0) (hv : v ≠ 0)
    (h : fderiv ℝ H x v = 0) : ∃ V ∈ 𝓝 x, InjOn (fun y => (H y, pairing v y)) V := by
  set L := (fderiv ℝ H x).prod (pairing v)
  have hinj : Function.Injective L := prod_injective hd hv h
  set E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (fun y => (H y, pairing v y)) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) x :=
    (hH.hasStrictFDerivAt (hH.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero).prodMk
      (pairing v).hasStrictFDerivAt
  exact ⟨_, hs.toOpenPartialHomeomorph.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    hs.toOpenPartialHomeomorph.injOn⟩

/-- An orbit that returns to a translate of an earlier point is periodic up to translation. -/
theorem periodic_of_return (hf : LocallyLipschitzOn U f)
    (hUe : ∀ k : ℤ, ∀ y ∈ U, y + k • e ∈ U) (hfe : ∀ k : ℤ, ∀ y ∈ U, f (y + k • e) = f y)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (f (z t)) (Ici 0) t) (hzU : ∀ t, 0 ≤ t → z t ∈ U)
    {p q : ℝ} {k : ℤ} (hp : 0 < p) (hpq : p < q) (h : z q = z p + k • e) :
    ∀ t, 0 ≤ t → z (t + (q - p)) = z t + k • e := by
  have hd : ∀ t, 0 < t → HasDerivAt z (f (z t)) t := fun t ht =>
    (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hcont : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousWithinAt
  have hpos : EqOn (fun t => z (t + (q - p))) (fun t => z t + k • e) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    refine eqOn_of_locallyLipschitz (y := fun t => z (t + (q - p))) (z := fun t => z t + k • e)
      hf (a := 0) (b := max t p + 1) (t₀ := p)
      ⟨hp, by linarith [le_max_right t p]⟩ (fun s hs => ⟨?_, hzU _ (by linarith [hs.1])⟩)
      (fun s hs => ⟨?_, hUe k _ (hzU _ hs.1.le)⟩) (by
        show z (p + (q - p)) = z p + k • e
        rw [add_sub_cancel, h])
      ⟨ht', by linarith [le_max_left t p]⟩
    · exact (hd (s + (q - p)) (by linarith [hs.1])).comp_add_const s (q - p)
    · rw [hfe k _ (hzU _ hs.1.le)]
      exact (hd s hs.1).add_const _
  have hall := hpos.of_subset_closure (t := Ici 0)
    (hcont.comp (by fun_prop) fun t ht => by
      have : (0 : ℝ) ≤ t := ht
      show (0 : ℝ) ≤ t + (q - p)
      linarith) (hcont.add continuousOn_const) Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).ge
  exact fun t ht => hall ht

/-- **Closed orbits.** An orbit of a planar system with a first integral that stays, up to
translations by multiples of `e`, in a compact set of regular points is periodic up to such a
translation. -/
theorem exists_period (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hf : LocallyLipschitzOn U f) (hH : ContDiffOn ℝ 1 H U)
    (hfH : ∀ y ∈ U, fderiv ℝ H y (f y) = 0) (hreg : ∀ y ∈ K, f y ≠ 0 ∧ fderiv ℝ H y ≠ 0)
    (hUe : ∀ k : ℤ, ∀ y ∈ U, y + k • e ∈ U) (hfe : ∀ k : ℤ, ∀ y ∈ U, f (y + k • e) = f y)
    (hHe : ∀ k : ℤ, ∀ y ∈ U, H (y + k • e) = H y)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (f (z t)) (Ici 0) t) (hzU : ∀ t, 0 ≤ t → z t ∈ U)
    (hzK : ∀ t, 0 ≤ t → ∃ k : ℤ, z t + k • e ∈ K) :
    ∃ T > 0, ∃ k : ℤ, ∀ t, 0 ≤ t → z (t + T) = z t + k • e := by
  have hd : ∀ t, 0 < t → HasDerivAt z (f (z t)) t := fun t ht =>
    (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hfc : ContinuousOn f U := hf.continuousOn
  -- `H` is constant along the orbit
  have hconst : ∀ s, 0 < s → ∀ t, 0 < t → H (z s) = H (z t) := by
    intro s hs t ht
    have hd' : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r => H (z r)) 0 (Ioi 0) r := fun r hr => by
      have hdiff := ((hH.contDiffAt (hU.mem_nhds (hzU r (le_of_lt hr)))).differentiableAt
        one_ne_zero).hasFDerivAt
      have := hdiff.comp_hasDerivAt r (hd r hr)
      rw [hfH _ (hzU r (le_of_lt hr))] at this
      exact this.hasDerivWithinAt
    have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd'
      (fun _ _ => by simp) ht hs
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  -- the speed is bounded
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hfc.mono hKU)
  have hspeed : ∀ t, 0 ≤ t → ‖f (z t)‖ ≤ max M 1 := fun t ht => by
    obtain ⟨k, hk⟩ := hzK t ht
    rw [← hfe k _ (hzU t ht)]
    exact (hM _ hk).trans (le_max_left _ _)
  have hM0 : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hlip : ∀ s, 0 < s → ∀ t, 0 < t → ‖z t - z s‖ ≤ max M 1 * ‖t - s‖ := fun s hs t ht =>
    (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) (fun r hr => hspeed r (le_of_lt hr)) hs ht
  -- accumulation point of the translated points `z n`
  choose κ hκ using fun n : ℕ => hzK (n + 1) (by positivity)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hK.tendsto_subseq hκ
  obtain ⟨hfx, hdx⟩ := hreg x hx
  have hxU := hKU hx
  obtain ⟨V, hV, hinj⟩ := exists_injOn (hH.contDiffAt (hU.mem_nhds hxU)) hdx hfx (hfH x hxU)
  set l := pairing (f x) with hl
  set m := l (f x) / 2 with hm
  have hm0 : 0 < m := half_pos (pairing_self_pos hfx)
  have hW : ∀ᶠ y in 𝓝 x, m < l (f y) := by
    have : ContinuousAt (fun y => l (f y)) x :=
      l.continuous.continuousAt.comp (hfc.continuousAt (hU.mem_nhds hxU))
    exact this.eventually_const_lt (by rw [hm]; linarith [pairing_self_pos hfx])
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV hW) (hU.mem_nhds hxU))
  -- `σ` bounds the time and `δ` the distance of the returns
  set σ := min (1 / 2) (ρ / (2 * max M 1)) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσM : max M 1 * σ ≤ ρ / 2 := by
    calc max M 1 * σ ≤ max M 1 * (ρ / (2 * max M 1)) := by gcongr; exact min_le_right _ _
      _ = ρ / 2 := by field_simp
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (ρ / 2) ∧ |l y - l x| < m * σ / 2 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (ρ / 2) from Metric.ball_mem_nhds x (half_pos hρ)).and
      ((l.continuous.continuousAt (x := x)).eventually (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually hnear)
  -- from the point with the smaller value of `l` the orbit reaches the other one
  have key : ∀ i j : ℕ, i ≠ j → z (i + 1) + κ i • e ∈ Metric.ball x (ρ / 2) →
      |l (z (i + 1) + κ i • e) - l x| < m * σ / 2 → z (j + 1) + κ j • e ∈ Metric.ball x (ρ / 2) →
      |l (z (j + 1) + κ j • e) - l x| < m * σ / 2 →
      l (z (i + 1) + κ i • e) ≤ l (z (j + 1) + κ j • e) →
      ∃ p > 0, ∃ q > 0, p ≠ q ∧ ∃ k : ℤ, z q = z p + k • e := by
    intro i j hij hi1 hi2 hj1 hj2 hle
    set y : ℝ → ℝ × ℝ := fun s => z ((i + 1 : ℝ) + s) + κ i • e with hy
    have hi0 : (0 : ℝ) < i + 1 := by positivity
    have hyb : ∀ s ∈ Icc 0 σ, y s ∈ Metric.ball x ρ := fun s hs => by
      have h1 := hlip (i + 1) hi0 (i + 1 + s) (by linarith [hs.1])
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
      have h2 : dist (y s) (z (i + 1) + κ i • e) ≤ ρ / 2 := by
        rw [dist_eq_norm, hy]
        simp only [add_sub_add_right_eq_sub]
        exact h1.trans ((mul_le_mul_of_nonneg_left hs.2 hM0.le).trans hσM)
      have := dist_triangle (y s) (z (i + 1) + κ i • e) x
      rw [Metric.mem_ball] at hi1 ⊢
      linarith
    have hyd : ∀ s ∈ Icc 0 σ, HasDerivAt (fun s => l (y s)) (l (f (y s))) s := fun s hs => by
      have hpos : 0 < (i + 1 : ℝ) + s := by linarith [hs.1]
      have h1 := ((hd _ hpos).comp_const_add (i + 1 : ℝ) s).add_const (κ i • e)
      rw [← hfe (κ i) _ (hzU _ hpos.le)] at h1
      exact l.hasFDerivAt.comp_hasDerivAt s h1
    have hyc : ContinuousOn (fun s => l (y s)) (Icc 0 σ) := fun s hs =>
      (hyd s hs).continuousAt.continuousWithinAt
    have hy0 : y 0 = z (i + 1) + κ i • e := by simp [hy]
    have hgrow : m * (σ - 0) ≤ l (y σ) - l (y 0) :=
      (convex_Icc 0 σ).mul_sub_le_image_sub_of_le_deriv hyc
        (fun s hs => (hyd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hyd s (interior_subset hs)).deriv]
          exact (hball (hyb s (interior_subset hs))).1.2.le) 0 (left_mem_Icc.2 hσ0.le) σ
        (right_mem_Icc.2 hσ0.le) hσ0.le
    rw [abs_lt] at hi2 hj2
    obtain ⟨s, hs, hsl⟩ := intermediate_value_Icc hσ0.le hyc
      (show l (z (j + 1) + κ j • e) ∈ Icc (l (y 0)) (l (y σ)) from
        ⟨by rw [hy0]; exact hle, by rw [hy0] at hgrow; linarith⟩)
    have hj0 : (0 : ℝ) < j + 1 := by positivity
    have hpos : 0 < (i + 1 : ℝ) + s := by linarith [hs.1]
    have heq : y s = z (j + 1) + κ j • e := by
      refine hinj (hball (hyb s hs)).1.1
        (hball (Metric.ball_subset_ball (by linarith) hj1)).1.1 (Prod.ext ?_ hsl)
      show H (z ((i + 1 : ℝ) + s) + κ i • e) = H (z (j + 1) + κ j • e)
      rw [hHe _ _ (hzU _ hpos.le), hHe _ _ (hzU _ hj0.le)]
      exact hconst _ hpos _ hj0
    refine ⟨_, hpos, _, hj0, fun h => ?_, κ i - κ j, ?_⟩
    · have hs1 : s ≤ 1 / 2 := hs.2.trans (min_le_left _ _)
      have hij' : (i : ℝ) + s = j := by linarith
      rcases lt_or_gt_of_ne hij with h' | h'
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        linarith [hs.1]
    · rw [sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq]
      exact heq.symm
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  obtain ⟨a1, a2⟩ := hN N le_rfl
  obtain ⟨b1, b2⟩ := hN (N + 1) (Nat.le_succ N)
  obtain ⟨p, hp, q, hq, hpq, k, hk⟩ : ∃ p > 0, ∃ q > 0, p ≠ q ∧ ∃ k : ℤ, z q = z p + k • e := by
    rcases le_total (l (z (φ N + 1) + κ (φ N) • e))
      (l (z (φ (N + 1) + 1) + κ (φ (N + 1)) • e)) with h | h
    · exact key _ _ hne a1 a2 b1 b2 h
    · exact key _ _ hne.symm b1 b2 a1 a2 h
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ⟨q - p, sub_pos.2 h, k, periodic_of_return hf hUe hfe hz hzU hp h hk⟩
  · refine ⟨p - q, sub_pos.2 h, -k, periodic_of_return hf hUe hfe hz hzU hq h ?_⟩
    rw [hk, neg_smul, add_neg_cancel_right]

end Geomnum.ClosedOrbit
