/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Analysis.Complexify
import Geomnum.Numerics.MidpointExactMap
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Complexification of real-analytic Hamiltonian systems with one degree of freedom

- `exists_global_extension`: a real-analytic function on an open set `U ⊆ ℝ²` extends to a holomorphic
  function on an open set `W ⊆ ℂ²` that contains `U`. Periodicity is inherited.
- `exists_holomorphic_solution`: `K' = f(K)`, `K(t₀) = z₀` has a holomorphic solution on a disk whose
  radius depends only on bounds of `f`.
-/

open Set Metric Filter Topology

namespace Geomnum

/-! ### Identity theorem from real points -/

/-- Two analytic functions of one variable that agree on the real points of a convex open set
around the real point `t₀` agree. -/
theorem eqOn_of_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set ℂ}
    {g₁ g₂ : ℂ → E} (hD : IsOpen D) (hc : Convex ℝ D) (h1 : AnalyticOnNhd ℂ g₁ D)
    (h2 : AnalyticOnNhd ℂ g₂ D) {t₀ : ℝ} (ht : (t₀ : ℂ) ∈ D)
    (he : ∀ t : ℝ, (t : ℂ) ∈ D → g₁ t = g₂ t) : EqOn g₁ g₂ D := by
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hc.isPreconnected ht ?_
  have hm : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht h
          exact ht (Complex.ofReal_injective h))
  refine hm.frequently (Eventually.frequently ?_)
  have : ∀ᶠ t : ℝ in 𝓝 t₀, (t : ℂ) ∈ D :=
    Complex.continuous_ofReal.continuousAt.eventually (hD.mem_nhds ht)
  exact (this.filter_mono nhdsWithin_le_nhds).mono he

/-- The real part of a point of `ℂ²`. -/
def rePart (z : ℂ × ℂ) : ℝ × ℝ := (z.1.re, z.2.re)

theorem norm_rePart_sub_le (z : ℂ × ℂ) (x : ℝ × ℝ) : ‖rePart z - x‖ ≤ ‖z - ofReal₂ x‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine le_trans ?_ (norm_fst_le _)
    simpa [rePart, ofReal₂] using! Complex.abs_re_le_norm (z.1 - x.1)
  · refine le_trans ?_ (norm_snd_le _)
    simpa [rePart, ofReal₂] using! Complex.abs_re_le_norm (z.2 - x.2)

/-- Local holomorphic extension of `H` about `x`. -/
structure IsExt (H : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (R : ℝ) (G : ℂ × ℂ → ℂ) : Prop where
  pos : 0 < R
  an : AnalyticOnNhd ℂ G (ball (ofReal₂ x) R)
  eq : ∀ y ∈ ball x R, G (ofReal₂ y) = H y

variable {H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}

theorem IsExt.unique {x x' : ℝ × ℝ} {R R' : ℝ} {G G' : ℂ × ℂ → ℂ} (h : IsExt H x R G)
    (h' : IsExt H x' R' G') {z : ℂ × ℂ} (hz : z ∈ ball (ofReal₂ x) R) (hz' : z ∈ ball (ofReal₂ x') R') :
    G z = G' z := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, c = rePart z := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ × ℝ, b = (z.1.im, z.2.im) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ × ℂ, g = fun t => ofReal₂ c + t • ofReal₂ b := ⟨_, rfl⟩
  have hgI : g Complex.I = z := by
    rw [hg, hc, hb]
    ext <;> simp [ofReal₂, rePart, mul_comm Complex.I, Complex.re_add_im]
  have hgr : ∀ t : ℝ, g t = ofReal₂ (c + t • b) := fun t => by
    rw [hg, ofReal₂_add_smul, ← Complex.coe_smul]
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hga : AnalyticOnNhd ℂ g univ := by
    have : Differentiable ℂ g := by rw [hg]; fun_prop
    exact fun t _ => this.analyticAt t
  obtain ⟨D, hD⟩ : ∃ D, D = g ⁻¹' (ball (ofReal₂ x) R ∩ ball (ofReal₂ x') R') := ⟨_, rfl⟩
  have hDm : ∀ t, t ∈ D ↔ g t ∈ ball (ofReal₂ x) R ∩ ball (ofReal₂ x') R' := fun t => by
    rw [hD]; rfl
  have hDo : IsOpen D := by rw [hD]; exact (isOpen_ball.inter isOpen_ball).preimage hgc
  have hDc : Convex ℝ D := by
    intro s hs t ht p q hp hq hpq
    rw [hDm] at hs ht ⊢
    have hcv := ((convex_ball (ofReal₂ x) R).inter (convex_ball (ofReal₂ x') R')) hs ht hp hq hpq
    convert hcv using 1
    rw [hg]
    have : (p : ℂ) + q = 1 := by exact_mod_cast hpq
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Complex.real_smul]
      linear_combination -(ofReal₂ c).1 * this
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.real_smul]
      linear_combination -(ofReal₂ c).2 * this
  have hrb : ∀ (y w : ℝ × ℝ) (r : ℝ), ofReal₂ y ∈ ball (ofReal₂ w) r ↔ y ∈ ball w r := fun y w r => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← ofReal₂_sub, norm_ofReal₂]
  have h0 : ((0 : ℝ) : ℂ) ∈ D := by
    rw [hDm, hgr, zero_smul, add_zero]
    have e : ∀ w r, z ∈ ball (ofReal₂ w) r → c ∈ ball w r := fun w r hw => by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      exact hc ▸ (norm_rePart_sub_le z w).trans_lt hw
    exact ⟨(hrb _ _ _).2 (e _ _ hz), (hrb _ _ _).2 (e _ _ hz')⟩
  have a1 : AnalyticOnNhd ℂ (G ∘ g) D := h.an.comp (hga.mono (subset_univ _)) fun t ht => ((hDm t).1 ht).1
  have a2 : AnalyticOnNhd ℂ (G' ∘ g) D := h'.an.comp (hga.mono (subset_univ _)) fun t ht => ((hDm t).1 ht).2
  have key := eqOn_of_real hDo hDc a1 a2 h0 fun t ht => by
    rw [hDm, hgr] at ht
    simp only [Function.comp_apply, hgr]
    rw [h.eq _ ((hrb _ _ _).1 ht.1), h'.eq _ ((hrb _ _ _).1 ht.2)]
  have hI : Complex.I ∈ D := by
    rw [hDm, hgI]; exact ⟨hz, hz'⟩
  have := key hI
  simpa only [Function.comp_apply, hgI] using this

theorem exists_isExt (hH : AnalyticOnNhd ℝ H U) {x : ℝ × ℝ} (hx : x ∈ U) :
    ∃ R G, IsExt H x R G := by
  let φ : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hφ : ∀ y : ℝ × ℝ, φ ![y.1, y.2] = y := fun y => by simp [φ]
  have h1 : AnalyticAt ℝ (fun v : Fin 2 → ℝ => fun _ : Fin 1 => H (φ v)) ![x.1, x.2] := by
    refine analyticAt_pi_iff.2 fun _ => ?_
    exact AnalyticAt.comp (g := H) (by rw [hφ]; exact hH x hx) (φ.analyticAt _)
  obtain ⟨R, hR, G, hG, hGe⟩ := exists_complex_extension h1
  obtain ⟨ψ, hψ, hn⟩ : ∃ ψ : ℂ × ℂ →L[ℂ] Fin 2 → ℂ,
      (∀ y : ℝ × ℝ, ψ (ofReal₂ y) = toC ![y.1, y.2]) ∧ ∀ v, ‖ψ v‖ ≤ ‖v‖ := by
    refine ⟨ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ],
      fun y => ?_, fun v => ?_⟩
    · ext i; fin_cases i <;> simp [ofReal₂]
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
      fin_cases i
      · exact norm_fst_le v
      · exact norm_snd_le v
  have hm : MapsTo ψ (ball (ofReal₂ x) R) (ball (toC ![x.1, x.2]) R) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← hψ x, ← map_sub]
    exact (hn _).trans_lt hz
  refine ⟨R, fun z => G (ψ z) 0, hR, fun z hz => ?_, fun y hy => ?_⟩
  · have h3 : AnalyticAt ℂ (fun z => G (ψ z)) z :=
      AnalyticAt.comp (g := G) (hG _ (hm hz)) (ψ.analyticAt z)
    exact analyticAt_pi_iff.1 h3 0
  · have h4 : ofReal₂ y ∈ ball (ofReal₂ x) R := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rwa [← ofReal₂_sub, norm_ofReal₂]
    have h5 := hm h4
    rw [hψ y] at h5
    have h6 := congrFun (hGe _ (toC_mem_ball.1 h5)) 0
    rw [hφ, toC_apply] at h6
    show G (ψ (ofReal₂ y)) 0 = _
    rw [hψ y]; exact h6

/-- **Global holomorphic extension** of a real-analytic function of two variables. -/
theorem exists_global_extension (hU : IsOpen U) (hH : AnalyticOnNhd ℝ H U) {e : ℝ}
    (hUe : ∀ y, y + (e, 0) ∈ U ↔ y ∈ U) (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) :
    ∃ (W : Set (ℂ × ℂ)) (G : ℂ × ℂ → ℂ), IsOpen W ∧ AnalyticOnNhd ℂ G W ∧
      (∀ y ∈ U, ofReal₂ y ∈ W ∧ G ∘ ofReal₂ =ᶠ[𝓝 y] fun y => (H y : ℂ)) ∧
      (∀ z ∈ W, IsReal z → rePart z ∈ U) ∧
      ∀ z, (z + ((e : ℂ), 0) ∈ W ↔ z ∈ W) ∧ (z ∈ W → G (z + ((e : ℂ), 0)) = G z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℂ × ℂ → Prop, S = fun z =>
    ∃ p : (ℝ × ℝ) × ℝ × (ℂ × ℂ → ℂ), ball p.1 p.2.1 ⊆ U ∧ IsExt H p.1 p.2.1 p.2.2 ∧
      z ∈ ball (ofReal₂ p.1) p.2.1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, ∀ (x : ℝ × ℝ) (R : ℝ) (g : ℂ × ℂ → ℂ), ball x R ⊆ U →
      IsExt H x R g → ∀ z ∈ ball (ofReal₂ x) R, G z = g z := by
    refine ⟨fun z => if h : ∃ p : (ℝ × ℝ) × ℝ × (ℂ × ℂ → ℂ), ball p.1 p.2.1 ⊆ U ∧
      IsExt H p.1 p.2.1 p.2.2 ∧ z ∈ ball (ofReal₂ p.1) p.2.1 then h.choose.2.2 z else 0,
      fun x R g hx hg z hz => ?_⟩
    have h : ∃ p : (ℝ × ℝ) × ℝ × (ℂ × ℂ → ℂ), ball p.1 p.2.1 ⊆ U ∧ IsExt H p.1 p.2.1 p.2.2 ∧
      z ∈ ball (ofReal₂ p.1) p.2.1 := ⟨(x, R, g), hx, hg, hz⟩
    beta_reduce
    rw [dite_eq_left h]
    exact h.choose_spec.2.1.unique hg h.choose_spec.2.2 hz
  have shift : ∀ e' : ℝ, (∀ y ∈ U, y + (e', 0) ∈ U ∧ H (y + (e', 0)) = H y) → ∀ z, S z →
      S (z + ((e' : ℂ), 0)) ∧ G (z + ((e' : ℂ), 0)) = G z := by
    rw [hS]
    rintro e' he' z ⟨⟨x, R, g⟩, h1, h2, h3⟩
    simp only at h1 h2 h3
    have hs : ofReal₂ (x + (e', 0)) = ofReal₂ x + ((e' : ℂ), 0) := by simp [ofReal₂]
    have hmem : ∀ w, w ∈ ball (ofReal₂ (x + (e', 0))) R ↔ w - ((e' : ℂ), 0) ∈ ball (ofReal₂ x) R :=
      fun w => by
        rw [hs, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
        rw [show w - (ofReal₂ x + ((e' : ℂ), 0)) = w - ((e' : ℂ), 0) - ofReal₂ x by abel]
    have hsub : ∀ y ∈ ball (x + (e', 0)) R, y - (e', 0) ∈ ball x R := fun y hy => by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rwa [show y - (e', 0) - x = y - (x + (e', 0)) by abel]
    have h2' : IsExt H (x + (e', 0)) R fun w => g (w - ((e' : ℂ), 0)) := by
      refine ⟨h2.pos, fun w hw => ?_, fun y hy => ?_⟩
      · exact AnalyticAt.comp (g := g) (h2.an _ ((hmem w).1 hw)) (analyticAt_id.sub analyticAt_const)
      · have e1 : ofReal₂ y - ((e' : ℂ), 0) = ofReal₂ (y - (e', 0)) := by simp [ofReal₂]
        have hy' := hsub y hy
        simp only [e1]
        rw [h2.eq _ hy', ← (he' _ (h1 hy')).2, sub_add_cancel]
    have h3' : z + ((e' : ℂ), 0) ∈ ball (ofReal₂ (x + (e', 0))) R := by
      rw [hmem, add_sub_cancel_right]; exact h3
    have h1' : ball (x + (e', 0)) R ⊆ U := fun y hy => by
      have := (he' _ (h1 (hsub y hy))).1
      rwa [sub_add_cancel] at this
    refine ⟨⟨(x + (e', 0), R, _), h1', h2', h3'⟩, ?_⟩
    rw [hG _ _ _ h1' h2' _ h3', hG _ _ _ h1 h2 z h3, add_sub_cancel_right]
  have s1 := shift e fun y hy => ⟨(hUe y).2 hy, hHe y hy⟩
  have s2 := shift (-e) fun y hy => by
    have e1 : y + (-e, 0) + (e, 0) = y := by ext <;> simp
    have h1 : y + (-e, 0) ∈ U := by rw [← hUe, e1]; exact hy
    exact ⟨h1, by rw [← hHe _ h1, e1]⟩
  refine ⟨{z | S z}, G, ?_, ?_, fun y hy => ?_, ?_, fun z => ⟨⟨fun hz => ?_, fun hz => (s1 z hz).1⟩,
    fun hz => (s1 z hz).2⟩⟩
  · rw [Metric.isOpen_iff, hS]
    rintro z ⟨p, h1, h2, h3⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_ball z h3
    exact ⟨r, hr, fun w hw => ⟨p, h1, h2, hb hw⟩⟩
  · rw [hS]
    rintro z ⟨p, h1, h2, h3⟩
    refine (h2.an z h3).congr ?_
    filter_upwards [isOpen_ball.mem_nhds h3] with w hw using (hG _ _ _ h1 h2 w hw).symm
  · obtain ⟨R, g, hg⟩ := exists_isExt hH hy
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU y hy
    have hg' : IsExt H y (min R r) g := ⟨lt_min hg.pos hr,
      hg.an.mono (ball_subset_ball (min_le_left _ _)),
      fun w hw => hg.eq w (ball_subset_ball (min_le_left _ _) hw)⟩
    have hb' := (ball_subset_ball (x := y) (min_le_right R r)).trans hb
    rw [hS]
    refine ⟨⟨(y, _, g), hb', hg', mem_ball_self hg'.pos⟩, ?_⟩
    filter_upwards [ball_mem_nhds y hg'.pos] with w hw
    have hw' : ofReal₂ w ∈ ball (ofReal₂ y) (min R r) := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      rwa [← ofReal₂_sub, norm_ofReal₂]
    rw [Function.comp_apply, hG _ _ _ hb' hg' _ hw', hg'.eq w hw]
  · rw [hS]
    rintro z ⟨p, h1, h2, h3⟩ rz
    refine h1 ?_
    rw [mem_ball, dist_eq_norm] at h3 ⊢
    exact (norm_rePart_sub_le z _).trans_lt h3
  · have := (s2 _ hz).1
    have e1 : z + ((e : ℂ), 0) + (((-e : ℝ) : ℂ), 0) = z := by ext <;> simp
    rwa [e1] at this

/-! ### Holomorphic solutions of `K' = f(K)` -/

theorem norm_sub_le_of_deriv_ball {δ C : ℝ} {g g' : ℂ → ℂ × ℂ} {c : ℂ} (hδ : 0 < δ)
    (hg : ∀ t ∈ ball c δ, HasDerivAt g (g' t) t) (hb : ∀ t ∈ ball c δ, ‖g' t‖ ≤ C) :
    ∀ t ∈ ball c δ, ‖g t - g c‖ ≤ C * δ := fun t ht => by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hb c (mem_ball_self hδ))
  have := (convex_ball c δ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := g)
    (fun t ht => (hg t ht).hasDerivWithinAt) hb (mem_ball_self hδ) ht
  rw [← dist_eq_norm t c] at this
  exact this.trans (by gcongr; exact (mem_ball.1 ht).le)

theorem exists_holomorphic_solution {f : ℂ × ℂ → ℂ × ℂ} {z₀ : ℂ × ℂ} {R B δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) (hf : ∀ z ∈ closedBall z₀ R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ B)
    (hL : ∀ z ∈ closedBall z₀ R, ∀ w ∈ closedBall z₀ R, ‖f z - f w‖ ≤ B * ‖z - w‖)
    (hδR : B * δ ≤ R) (hδB : B * δ ≤ 1 / 2) (c : ℂ) :
    ∃ K : ℂ → ℂ × ℂ, K c = z₀ ∧
      ∀ t ∈ ball c δ, K t ∈ closedBall z₀ R ∧ HasDerivAt K (f (K t)) t := by
  have hc := mem_ball_self (x := c) hδ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb z₀ (mem_closedBall_self hR.le))
  let Q : (ℂ → ℂ × ℂ) → Prop := fun K =>
    K c = z₀ ∧ DifferentiableOn ℂ K (ball c δ) ∧ ∀ t ∈ ball c δ, K t ∈ closedBall z₀ R
  have step : ∀ K, Q K → ∃ K', Q K' ∧ ∀ t ∈ ball c δ, HasDerivAt K' (f (K t)) t := fun K hK => by
    have hd : DifferentiableOn ℂ (fun t => f (K t)) (ball c δ) := fun t ht =>
      ((hf _ (hK.2.2 t ht)).comp t (hK.2.1.differentiableAt
        (isOpen_ball.mem_nhds ht))).differentiableWithinAt
    obtain ⟨g, hg0, hg⟩ := hd.isExactOn_ball.with_val_at c z₀
    refine ⟨g, ⟨hg0, fun t ht => (hg t ht).differentiableAt.differentiableWithinAt, fun t ht => ?_⟩, hg⟩
    rw [mem_closedBall, dist_eq_norm, ← hg0]
    exact (norm_sub_le_of_deriv_ball hδ hg (fun t ht => hb _ (hK.2.2 t ht)) t ht).trans hδR
  let s : ℕ → {K // Q K} := fun n => Nat.rec
    ⟨fun _ => z₀, rfl, differentiableOn_const _, fun _ _ => mem_closedBall_self hR.le⟩
    (fun _ K => ⟨(step K.1 K.2).choose, (step K.1 K.2).choose_spec.1⟩) n
  have hs : ∀ n, ∀ t ∈ ball c δ, HasDerivAt (s (n + 1)).1 (f ((s n).1 t)) t :=
    fun n => (step (s n).1 (s n).2).choose_spec.2
  have hQ : ∀ n, Q (s n).1 := fun n => (s n).2
  generalize hk : (fun n => (s n).1) = k at *
  have ek : ∀ n, (s n).1 = k n := fun n => congrFun hk n
  simp only [ek] at hs hQ
  clear ek hk
  have hdist : ∀ n, ∀ t ∈ ball c δ, ‖k (n + 1) t - k n t‖ ≤ 2 * R * (1 / 2) ^ n := fun n => by
    induction n with
    | zero =>
      intro t ht
      have h1 := mem_closedBall.1 ((hQ 1).2.2 t ht)
      have h2 := mem_closedBall.1 ((hQ 0).2.2 t ht)
      rw [← dist_eq_norm, pow_zero, mul_one]
      exact (dist_triangle_right _ _ z₀).trans (by linarith)
    | succ n ih =>
      intro t ht
      have h1 := norm_sub_le_of_deriv_ball (g := fun t => k (n + 2) t - k (n + 1) t) (c := c)
        (C := B * (2 * R * (1 / 2) ^ n)) hδ
        (fun t ht => HasDerivAt.sub (hs (n + 1) t ht) (hs n t ht))
        (fun t ht => (hL _ ((hQ (n + 1)).2.2 t ht) _ ((hQ n).2.2 t ht)).trans
          (mul_le_mul_of_nonneg_left (ih t ht) hB0)) t ht
      simp only [(hQ (n + 2)).1, (hQ (n + 1)).1, sub_self, sub_zero] at h1
      refine h1.trans ?_
      calc _ = B * δ * (2 * R * (1 / 2) ^ n) := by ring
        _ ≤ 1 / 2 * (2 * R * (1 / 2) ^ n) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hdist' : ∀ n, ∀ t ∈ ball c δ, dist (k n t) (k (n + 1) t) ≤ 2 * R * (1 / 2) ^ n := fun n t ht => by
    rw [dist_comm, dist_eq_norm]; exact hdist n t ht
  have hlim : ∀ t, ∃ l : ℂ × ℂ, t ∈ ball c δ → Tendsto (fun n => k n t) atTop (𝓝 l) := fun t => by
    by_cases ht : t ∈ ball c δ
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1 / 2) (2 * R) (by norm_num) fun n => hdist' n t ht)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose l hl using hlim
  have hrate : ∀ n, ∀ t ∈ ball c δ, dist (k n t) (l t) ≤ 2 * R * (1 / 2) ^ n / (1 - 1 / 2) := fun n t ht =>
    dist_le_of_le_geometric_of_tendsto (1 / 2) (2 * R) (by norm_num)
      (fun n => hdist' n t ht) (hl t ht) n
  have hg : Tendsto (fun n : ℕ => 2 * R * (1 / 2) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * R)).div_const (1 - 1 / 2)
    simpa using this
  have hu : TendstoLocallyUniformlyOn k l atTop (ball c δ) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    filter_upwards [hg.eventually (gt_mem_nhds hη)] with n hn t ht
    rw [dist_comm]
    exact (hrate n t ht).trans_lt hn
  have hmem : ∀ t ∈ ball c δ, l t ∈ closedBall z₀ R := fun t ht =>
    isClosed_closedBall.mem_of_tendsto (hl t ht) (Eventually.of_forall fun n => (hQ n).2.2 t ht)
  have hdl := hu.differentiableOn (Eventually.of_forall fun n => (hQ n).2.1) isOpen_ball
  refine ⟨l, ?_, fun t ht => ⟨hmem t ht, ?_⟩⟩
  · exact tendsto_nhds_unique (hl c hc) (tendsto_const_nhds.congr fun n => ((hQ n).1).symm)
  · have h1 := (hu.deriv (Eventually.of_forall fun n => (hQ n).2.1) isOpen_ball).tendsto_at ht
    have h2 : Tendsto (fun n => deriv (k (n + 1)) t) atTop (𝓝 (deriv l t)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n => deriv (k (n + 1)) t) atTop (𝓝 (f (l t))) :=
      ((hf _ (hmem t ht)).continuousAt.tendsto.comp (hl t ht)).congr fun n => (hs n t ht).deriv.symm
    rw [← tendsto_nhds_unique h2 h3]
    exact (hdl.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt

end Geomnum
