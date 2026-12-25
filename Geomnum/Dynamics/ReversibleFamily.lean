/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.ReversibleCircle

/-!
# Invariant circles in a family of reversible maps

`Φ (a, ·)` is a family of holomorphic reversible maps, twice differentiable in `(a, z)`. For `a = 0` the
circle `K` is invariant with the rotation `τ`, and the frame `N` of its neighbours is carried along up to the
shift `ℓ`. If `τ` is Diophantine and `ℓ ≠ 0`, then `Φ (a, ·)` has an invariant symmetric circle within `C a` of
`K` for every small real `a ≥ 0` (`exists_reversible_circle_family`).
-/

open Set Filter Topology Metric

namespace Geomnum

section Compact

variable {X : Type*} {ρ ρ₁ : ℝ} {f : ℂ → X}

theorem add_int_eq (hp : ∀ z ∈ strip ρ, f (z + 1) = f z) {z : ℂ} (hz : z ∈ strip ρ) (n : ℤ) :
    f (z + n) = f z := by
  have mem : ∀ k : ℤ, z + k ∈ strip ρ := fun k => by simpa [strip] using hz
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← ih, ← hp _ (mem n)]; push_cast; ring_nf
  | pred n ih =>
    rw [← ih, show z + ((-(n : ℤ) : ℤ) : ℂ) = (z + ((-(n : ℤ) - 1 : ℤ) : ℂ)) + 1 by push_cast; ring, hp _ (mem _)]

/-- The values of a periodic continuous function on a smaller strip lie in a compact set of values. -/
theorem exists_compact_values [TopologicalSpace X] (hc : ContinuousOn f (strip ρ))
    (hp : ∀ z ∈ strip ρ, f (z + 1) = f z) (h : ρ₁ < ρ) :
    ∃ S, IsCompact S ∧ (∀ z ∈ strip ρ₁, f z ∈ S) ∧ S ⊆ f '' strip ρ := by
  let g : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I
  have hg : Continuous g := by fun_prop
  let Q := g '' (Icc 0 1 ×ˢ Icc (-ρ₁) ρ₁)
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image hg
  have hQs : Q ⊆ strip ρ := by
    rintro _ ⟨p, hp, rfl⟩
    have : |p.2| < ρ := (abs_le.2 hp.2).trans_lt h
    simpa [strip, g] using this
  refine ⟨f '' Q, hQ.image_of_continuousOn (hc.mono hQs), fun z hz => ?_, image_mono hQs⟩
  have hz1 : |z.im| < ρ₁ := hz
  have hm : z + ((-⌊z.re⌋ : ℤ) : ℂ) ∈ Q := by
    refine ⟨(Int.fract z.re, z.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hz1.le⟩, ?_⟩
    apply Complex.ext <;> simp [g, ← Int.self_sub_floor, sub_eq_add_neg]
  exact ⟨_, hm, add_int_eq hp (strip_mono h.le hz) _⟩

theorem exists_bound_strip {V : Type*} [NormedAddCommGroup V] {f : ℂ → V} (hc : ContinuousOn f (strip ρ))
    (hp : ∀ z ∈ strip ρ, f (z + 1) = f z) (h : ρ₁ < ρ) : ∃ B, ∀ z ∈ strip ρ₁, ‖f z‖ ≤ B := by
  obtain ⟨S, hS, h1, _⟩ := exists_compact_values hc hp h
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  exact ⟨B, fun z hz => hB _ (h1 z hz)⟩

end Compact

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- Derivative of a map that commutes with the conjugation. -/
theorem star_fderiv [StarAddMonoid E] [NormedStarGroup E] [StarModule ℂ E] {F : E → E} {L L' : E →L[ℂ] E}
    {z : E} (h : HasFDerivAt F L z) (h' : HasFDerivAt F L' (star z))
    (hs : ∀ᶠ y in 𝓝 z, F (star y) = star (F y)) (v : E) : star (L v) = L' (star v) := by
  have a := (conjR E).hasFDerivAt.comp z (h.restrictScalars ℝ)
  have b := (h'.restrictScalars ℝ).comp z (conjR E).hasFDerivAt
  have e : (F ∘ conjR E) =ᶠ[𝓝 z] (conjR E ∘ F) := hs
  have := (a.congr_of_eventuallyEq e).unique b
  simpa using DFunLike.congr_fun this v

/-- **Invariant circles in a family.** -/
theorem exists_reversible_circle_family [FiniteDimensional ℂ E] [StarAddMonoid E] [NormedStarGroup E]
    [StarModule ℂ E] [FiniteDimensional ℂ W] [StarAddMonoid W] [NormedStarGroup W] [StarModule ℂ W]
    {U : Set (ℂ × E)} {Φ : ℂ × E → E} {R : E →L[ℂ] E} {ν : ℕ} {σ ρ τ : ℝ} {K : ℂ → E}
    {N : ℂ → W →L[ℂ] E} {ℓ : W →L[ℂ] ℂ} {w₀ : W} (hU : IsOpen U) (hΦ : ContDiffOn ℂ 2 Φ U)
    (rev : ∀ (a : ℝ) (z : E), ((a : ℂ), z) ∈ U → ((a : ℂ), R (Φ (a, z))) ∈ U → Φ (a, R (Φ (a, z))) = R z)
    (conj : ∀ (a : ℝ) (z : E), ((a : ℂ), z) ∈ U → ((a : ℂ), star z) ∈ U ∧ Φ (a, star z) = star (Φ (a, z)))
    (invol : ∀ v, R (R v) = v) (norm_R : ‖R‖ ≤ 1) (real_R : ∀ v, star (R v) = R (star v))
    (hσ : 0 < σ) (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hρ : 0 < ρ)
    (circ : Circle ρ R K N) (inv : ∀ z ∈ strip ρ, (frame K N z).IsInvertible)
    (mem : ∀ z ∈ strip ρ, ((0 : ℂ), K z) ∈ U) (exact₀ : ∀ z ∈ strip ρ, Φ (0, K z) = K (z + τ))
    (lin : ∀ z ∈ strip ρ, ∀ w, fderiv ℂ Φ (0, K z) (0, N z w) = N (z + τ) w + ℓ w • deriv K (z + τ))
    (hw1 : ‖w₀‖ ≤ 1) (hws : star w₀ = w₀) (hℓ : ℓ w₀ ≠ 0) :
    ∃ ρ' > 0, ∃ A₀ > 0, ∃ C > 0, ∀ a : ℝ, 0 ≤ a → a < A₀ → ∃ K' : ℂ → E, Per ρ' K' ∧
      (∀ z ∈ strip ρ', ((a : ℂ), K' z) ∈ U ∧ Φ (a, K' z) = K' (z + τ)) ∧
      (∀ z ∈ strip ρ', R (K' z) = K' (-z)) ∧ (∀ x : ℝ, star (K' x) = K' x) ∧
      ∀ z ∈ strip ρ', ‖K' z - K z‖ ≤ C * a := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have : ProperSpace (ℂ × E) := FiniteDimensional.proper ℂ _
  obtain ⟨ρ₁, r0, r1, rρ⟩ : ∃ ρ₁, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ρ₁ < ρ :=
    ⟨min (ρ / 2) 1, by positivity, min_le_right _ _, (min_le_left _ _).trans_lt (by linarith)⟩
  have sh : ∀ z ∈ strip ρ₁, z + (τ : ℂ) ∈ strip ρ₁ := fun z hz => by simpa [strip] using hz
  -- a compact neighbourhood of the circle and bounds on it
  obtain ⟨S, hS, hKS, hSK⟩ := exists_compact_values (f := fun z => ((0 : ℂ), K z))
    (continuousOn_const.prodMk circ.perK.diff.continuousOn) (fun z hz => by simp [circ.perK.per z hz]) rρ
  have hSU : S ⊆ U := hSK.trans (image_subset_iff.2 mem)
  have hS0 : ∀ s ∈ S, s.1 = 0 := fun s hs => by obtain ⟨z, _, rfl⟩ := hSK hs; rfl
  obtain ⟨δ, d0, hδ⟩ := hS.exists_cthickening_subset_open hU hSU
  set G := fderiv ℂ Φ
  have hG : ContDiffOn ℂ 1 G U := hΦ.fderiv_of_isOpen hU (by norm_num)
  have hG' : ContDiffOn ℂ 0 (fderiv ℂ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have cS : IsCompact (cthickening δ S) := hS.cthickening
  obtain ⟨B₁, hB₁⟩ := (cS.image_of_continuousOn (hG.continuousOn.mono hδ)).isBounded.exists_norm_le
  obtain ⟨B₂, hB₂⟩ := (cS.image_of_continuousOn (hG'.continuousOn.mono hδ)).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ : ∃ B, B = max 1 (max B₁ B₂) := ⟨_, rfl⟩
  have B0 : 1 ≤ B := hB ▸ le_max_left _ _
  have b1 : ∀ p ∈ cthickening δ S, ‖G p‖ ≤ B := fun p hp =>
    (hB₁ _ (mem_image_of_mem _ hp)).trans (hB ▸ (le_max_left _ _).trans (le_max_right _ _))
  have b2 : ∀ p ∈ cthickening δ S, ‖fderiv ℂ G p‖ ≤ B := fun p hp =>
    (hB₂ _ (mem_image_of_mem _ hp)).trans (hB ▸ (le_max_right _ _).trans (le_max_right _ _))
  have near : ∀ p ∈ thickening (δ / 2) S, ball p (δ / 2) ⊆ cthickening δ S := fun p hp q hq => by
    obtain ⟨s, hs, h1⟩ := mem_thickening_iff.1 hp
    refine mem_cthickening_of_dist_le q s δ S hs ?_
    linarith [dist_triangle q p s, mem_ball.1 hq]
  have in1 : ∀ p ∈ thickening (δ / 2) S, p ∈ cthickening δ S := fun p hp =>
    near p hp (mem_ball_self (by positivity))
  have dΦ : ∀ p ∈ cthickening δ S, HasFDerivAt Φ (G p) p := fun p hp =>
    ((hΦ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hδ hp))).hasFDerivAt
  have dG : ∀ p ∈ cthickening δ S, HasFDerivAt G (fderiv ℂ G p) p := fun p hp =>
    ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hδ hp))).hasFDerivAt
  have lipΦ : ∀ p ∈ thickening (δ / 2) S, ∀ q ∈ ball p (δ / 2), ‖Φ q - Φ p‖ ≤ B * ‖q - p‖ := fun p hp q hq =>
    (convex_ball p (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (dΦ y (near p hp hy)).hasFDerivWithinAt) (fun y hy => b1 y (near p hp hy))
      (mem_ball_self (by positivity)) hq
  have lipG : ∀ p ∈ thickening (δ / 2) S, ∀ q ∈ ball p (δ / 2), ‖G q - G p‖ ≤ B * ‖q - p‖ := fun p hp q hq =>
    (convex_ball p (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (dG y (near p hp hy)).hasFDerivWithinAt) (fun y hy => b2 y (near p hp hy))
      (mem_ball_self (by positivity)) hq
  -- the frame
  have pF := per_frame circ.perK circ.perN
  have cf := pF.diff.continuousOn
  have pf := pF.per
  obtain ⟨T₁, hT₁⟩ := exists_bound_strip cf pf rρ
  obtain ⟨T₂, hT₂⟩ := exists_bound_strip (f := fun z => (frame K N z).inverse)
    (fun z hz => ((inv z hz).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (cf z hz))
    (fun z hz => by rw [pf z hz]) rρ
  have l0 : 0 < ‖ℓ w₀‖ := norm_pos_iff.2 hℓ
  obtain ⟨M, hM⟩ : ∃ M, M = max (max T₁ T₂) (max (B + 4 * B / δ) (2 / ‖ℓ w₀‖)) := ⟨_, rfl⟩
  have m1 : T₁ ≤ M := hM ▸ (le_max_left _ _).trans (le_max_left _ _)
  have m2 : T₂ ≤ M := hM ▸ (le_max_right _ _).trans (le_max_left _ _)
  have m3 : B + 4 * B / δ ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have m4 : 2 / ‖ℓ w₀‖ ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  have b0 : 0 ≤ 4 * B / δ := by positivity
  have mB : B ≤ M := by linarith
  have M1 : 1 ≤ M := B0.trans mB
  have fb : FrameBound ρ₁ M K N := ⟨fun z hz => inv z (strip_mono rρ.le hz), fun z hz => (hT₁ z hz).trans m1,
    fun z hz => (hT₂ z hz).trans m2⟩
  obtain ⟨ε₀, e0, C₀, c0, main⟩ := exists_reversible_circle E W ν M1 hσ r0 r1 (r := δ / 4) (by positivity)
  obtain ⟨H, hH⟩ : ∃ H, H = M ^ 2 * B := ⟨_, rfl⟩
  have H1 : B ≤ H := by rw [hH]; nlinarith [one_le_pow₀ M1 (n := 2)]
  have H0 : 0 < H := by linarith
  refine ⟨ρ₁ / 2, by positivity, min (min (δ / 2) (ε₀ / H)) (min (‖ℓ w₀‖ / 2 / H) (δ / (2 * (C₀ * H)))),
    by positivity, C₀ * H, by positivity, fun a a0 ha => ?_⟩
  have a1 : a < δ / 2 := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : H * a ≤ ε₀ := (le_div_iff₀' H0).1 (ha.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 : H * a ≤ ‖ℓ w₀‖ / 2 := (le_div_iff₀' H0).1 (ha.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 : C₀ * H * a ≤ δ / 2 := by
    have := (le_div_iff₀' (by positivity)).1 (ha.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have na : ‖(a : ℂ)‖ = a := by simp [abs_of_nonneg a0]
  let V : Set E := {z | ((0 : ℂ), z) ∈ thickening (δ / 2) S}
  have hV : ∀ z ∈ V, ((a : ℂ), z) ∈ thickening (δ / 2) S := fun z hz => by
    obtain ⟨s, hs, h1⟩ := mem_thickening_iff.1 hz
    refine mem_thickening_iff.2 ⟨s, hs, ?_⟩
    rw [Prod.dist_eq] at h1 ⊢
    refine max_lt ?_ ((le_max_right _ _).trans_lt h1)
    rw [hS0 s hs, dist_zero_right, na]; exact a1
  have hVU : ∀ z ∈ V, ((a : ℂ), z) ∈ U := fun z hz => hδ (in1 _ (hV z hz))
  have KV : ∀ z ∈ strip ρ₁, closedBall (K z) (δ / 4) ⊆ V := fun z hz y hy => by
    refine mem_thickening_iff.2 ⟨_, hKS z hz, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_lt (by positivity) ((mem_closedBall.1 hy).trans_lt (by linarith))
  have KV0 : ∀ z ∈ strip ρ₁, K z ∈ V := fun z hz => KV z hz (mem_closedBall_self (by positivity))
  let ι : E →L[ℂ] ℂ × E := ContinuousLinearMap.inr ℂ ℂ E
  have hι : ‖ι‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℂ ℂ E
  let F' : E → E →L[ℂ] E := fun z => (G (a, z)).comp ι
  have dF : ∀ z ∈ V, HasFDerivAt (fun z => Φ (a, z)) (F' z) z := fun z hz =>
    (dΦ _ (in1 _ (hV z hz))).comp z (hasFDerivAt_prodMk_right (a : ℂ) z)
  have map : RevMap V (fun z => Φ (a, z)) F' R M := by
    refine ⟨isOpen_thickening.preimage (by fun_prop), dF, fun z hz => ?_, fun z hz => ?_, fun z hz w hw => ?_,
      fun z hz h => rev a z (hVU z hz) (hVU _ h), invol, norm_R, fun z hz hs => ⟨?_, fun v => ?_⟩, real_R⟩
    · have h := (dG _ (in1 _ (hV z hz))).comp z (hasFDerivAt_prodMk_right (a : ℂ) z)
      exact (h.differentiableAt.clm_comp (differentiableAt_const ι)).differentiableWithinAt
    · calc _ ≤ ‖G (a, z)‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * 1 := by gcongr; exact b1 _ (in1 _ (hV z hz))
        _ ≤ M := by linarith
    · have e : F' z - F' w = (G (a, z) - G (a, w)).comp ι := by ext; simp [F']
      have n : ‖(((a : ℂ), z) : ℂ × E) - ((a : ℂ), w)‖ = ‖z - w‖ := by simp [Prod.norm_def]
      have g : ‖G (a, z) - G (a, w)‖ ≤ (B + 4 * B / δ) * ‖z - w‖ := by
        rcases lt_or_ge ‖z - w‖ (δ / 2) with h | h
        · have := lipG _ (hV w hw) (a, z) (by rw [mem_ball, dist_eq_norm, n]; exact h)
          rw [n] at this
          exact this.trans (by gcongr; linarith)
        · have h1 := (norm_sub_le _ _).trans (add_le_add (b1 _ (in1 _ (hV z hz))) (b1 _ (in1 _ (hV w hw))))
          have h2 : 4 * B / δ * (δ / 2) ≤ 4 * B / δ * ‖z - w‖ := by gcongr
          have h3 : 4 * B / δ * (δ / 2) = B + B := by field_simp; ring
          have h4 : 0 ≤ B * ‖z - w‖ := by positivity
          linarith
      rw [e]
      calc _ ≤ ‖G (a, z) - G (a, w)‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (B + 4 * B / δ) * ‖z - w‖ * 1 := by gcongr
        _ ≤ M * ‖z - w‖ := by rw [mul_one]; gcongr
    · have := (conj a z (hVU z hz)).2
      rw [hs] at this; exact this.symm
    · have o : ∀ᶠ y in 𝓝 z, ((a : ℂ), y) ∈ U :=
        (Continuous.prodMk_right (a : ℂ)).continuousAt.eventually (hU.mem_nhds (hVU z hz))
      refine star_fderiv (dF z hz) (by rw [hs]; exact dF z hz) (o.mono fun y hy => (conj a y hy).2) v
  have circ₁ : Circle ρ₁ R K N := ⟨circ.perK.mono rρ.le, circ.perN.mono rρ.le,
    fun z hz => circ.symK z (strip_mono rρ.le hz), fun z hz => circ.symN z (strip_mono rρ.le hz),
    circ.realK, circ.realN⟩
  have step : ∀ z ∈ strip ρ₁, ((a : ℂ), K z) ∈ ball ((0 : ℂ), K z) (δ / 2) ∧
      ‖(((a : ℂ), K z) : ℂ × E) - (0, K z)‖ = a := fun z _ => by
    have : ‖(((a : ℂ), K z) : ℂ × E) - (0, K z)‖ = a := by simp [Prod.norm_def, a0, abs_of_nonneg a0]
    exact ⟨by rw [mem_ball, dist_eq_norm, this]; exact a1, this⟩
  -- the transfer matrix differs from the one at `a = 0` by at most `H a`
  have tr : ∀ z ∈ strip ρ₁, ∀ w, ‖transfer F' τ K N z (0, w) - (ℓ w, w)‖ ≤ H * a * ‖w‖ := fun z hz w => by
    have hz' := strip_mono rρ.le hz
    have p1 := fb.inv _ (sh z hz)
    have e1 : (frame K N (z + τ)).inverse (G (0, K z) (0, N z w)) = (ℓ w, w) := by
      rw [lin z hz' w, show N (z + τ) w + ℓ w • deriv K (z + τ) = frame K N (z + τ) (ℓ w, w) by
        simp [add_comm]]
      exact p1.inverse_apply_self _
    have e2 : transfer F' τ K N z (0, w) - (ℓ w, w) =
        (frame K N (z + τ)).inverse ((G (a, K z) - G (0, K z)) (0, N z w)) := by
      rw [sub_apply, map_sub, e1]; simp [transfer, F', ι]
    obtain ⟨s1, s2⟩ := step z hz
    have g := lipG _ (KV0 z hz) _ s1
    rw [s2] at g
    have n1 : ‖((0 : ℂ), N z w)‖ ≤ M * ‖w‖ := by
      have : ‖((0 : ℂ), N z w)‖ = ‖N z w‖ := by simp [Prod.norm_def]
      rw [this]
      exact (N z).le_of_opNorm_le ((norm_normal_le K N z).trans (fb.le z hz)) w
    rw [e2]
    calc _ ≤ M * ‖(G (a, K z) - G (0, K z)) (0, N z w)‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ (fb.le_inv _ (sh z hz)) _
      _ ≤ M * (B * a * (M * ‖w‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_of_opNorm_le _ g _).trans (by gcongr)
      _ = _ := by rw [hH]; ring
  have err : ∀ z ∈ strip ρ₁, ‖circleError (fun z => Φ (a, z)) τ K z‖ ≤ H * a := fun z hz => by
    obtain ⟨s1, s2⟩ := step z hz
    have g := lipΦ _ (KV0 z hz) _ s1
    rw [s2, exact₀ z (strip_mono rρ.le hz)] at g
    exact g.trans (by gcongr)
  have def₁ : ∀ z ∈ strip ρ₁, ‖frameDefect F' τ K N z‖ ≤ H * a := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    refine le_trans ?_ (tr z hz w)
    have : frameDefect F' τ K N z w = (transfer F' τ K N z (0, w) - (ℓ w, w)).2 := by simp [frameDefect]
    rw [this]; exact norm_snd_le _
  have tw : ∀ z ∈ strip ρ₁, ‖twist F' τ K N z w₀ - ℓ w₀‖ ≤ H * a := fun z hz => by
    have : twist F' τ K N z w₀ - ℓ w₀ = (transfer F' τ K N z (0, w₀) - (ℓ w₀, w₀)).1 := by simp [twist]
    rw [this]
    refine (norm_fst_le _).trans ((tr z hz w₀).trans ?_)
    exact mul_le_of_le_one_right (by positivity) hw1
  have ptw : Per ρ₁ fun z => twist F' τ K N z w₀ := by
    have p1 : Per ρ₁ fun z => F' (K z) := ⟨map.diff.comp circ₁.perK.diff KV0, fun z hz => by
      rw [circ₁.perK.per z hz]⟩
    have p2 : Per ρ₁ (frame K N) := per_frame circ₁.perK circ₁.perN
    have p3 : Per ρ₁ fun z => (frame K N (z + τ)).inverse := (per_inverse p2 fb).shift τ
    exact ((Per.const (ContinuousLinearMap.fst ℂ ℂ W)).clm_clm
      ((p3.clm_clm (p1.clm_clm p2)).clm_clm (.const _))).clm_apply (.const w₀)
  have mean : 1 ≤ M * ‖vmean fun z => twist F' τ K N z w₀‖ := by
    have h1 := ptw.mean_sub (.const (ℓ w₀)) r0
    rw [vmean_const] at h1
    have h2 : ‖vmean fun z => twist F' τ K N z w₀ - ℓ w₀‖ ≤ H * a :=
      norm_vmean_le fun x => tw _ (ofReal_mem_strip r0 x)
    rw [h1] at h2
    have h3 := norm_sub_norm_le (ℓ w₀) (vmean fun z => twist F' τ K N z w₀)
    rw [norm_sub_rev] at h3
    have h4 : ‖ℓ w₀‖ / 2 ≤ ‖vmean fun z => twist F' τ K N z w₀‖ := by linarith
    have h5 : 1 = 2 / ‖ℓ w₀‖ * (‖ℓ w₀‖ / 2) := by field_simp
    rw [h5]; gcongr
  obtain ⟨K', k1, k2, k3, k4, k5⟩ := main V (fun z => Φ (a, z)) F' R τ (H * a) K N w₀ map hτ circ₁ fb KV hw1
    hws mean (by positivity) a2 err def₁
  refine ⟨K', k1, fun z hz => ⟨?_, k2 z hz⟩, k3, k4, fun z hz => (k5 z hz).trans_eq (by ring)⟩
  have hz' := strip_mono (by linarith : ρ₁ / 2 ≤ ρ₁) hz
  refine hδ (mem_cthickening_of_dist_le _ _ δ S (hKS z hz') ?_)
  rw [Prod.dist_eq]
  refine max_le (by rw [dist_zero_right, na]; linarith) ?_
  rw [dist_eq_norm]
  exact (k5 z hz).trans (by linarith)

end Geomnum
