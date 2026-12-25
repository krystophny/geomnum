/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.ReversibleNewton

/-!
# Invariant circles of reversible maps

`exists_reversible_circle`: an approximately invariant symmetric circle of a holomorphic reversible
map, with a Diophantine shift and nonzero twist, lies near an invariant symmetric circle. The map
need not preserve area or a symplectic form.
-/

open Set Filter Topology Complex

namespace Geomnum

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

theorem frame_sub_le {K₁ K₂ : ℂ → E} {N₁ N₂ : ℂ → W →L[ℂ] E} {z : ℂ} {a b : ℝ}
    (ha : ‖deriv K₂ z - deriv K₁ z‖ ≤ a) (hb : ‖N₂ z - N₁ z‖ ≤ b) :
    ‖frame K₂ N₂ z - frame K₁ N₁ z‖ ≤ a + b := by
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : (frame K₂ N₂ z - frame K₁ N₁ z) v = v.1 • (deriv K₂ z - deriv K₁ z) + (N₂ z - N₁ z) v.2 := by
    simp only [sub_apply, frame_apply, smul_sub]; abel
  rw [e]
  calc _ ≤ ‖v‖ * a + b * ‖v‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; gcongr; exact norm_fst_le v
        · exact ((N₂ z - N₁ z).le_of_opNorm_le hb _).trans (by gcongr; exact norm_snd_le v)
    _ = _ := by ring

theorem norm_normal_le (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) : ‖N z‖ ≤ ‖frame K N z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have h := (frame K N z).le_opNorm (0, w)
  have h2 : ‖((0, w) : ℂ × W)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2] at h
  simpa using h

/-- Two transfer matrices with bounds `m` of all factors and differences `e`. -/
theorem transfer_sub_le {F' : E → E →L[ℂ] E} {τ : ℝ} {K₁ K₂ : ℂ → E} {N₁ N₂ : ℂ → W →L[ℂ] E} {z : ℂ}
    {m e : ℝ} (hm : 1 ≤ m) (p2 : ‖frame K₂ N₂ z‖ ≤ m)
    (q1 : ‖(frame K₁ N₁ (z + τ)).inverse‖ ≤ m) (a1 : ‖F' (K₁ z)‖ ≤ m) (a2 : ‖F' (K₂ z)‖ ≤ m)
    (dp : ‖frame K₂ N₂ z - frame K₁ N₁ z‖ ≤ e) (da : ‖F' (K₂ z) - F' (K₁ z)‖ ≤ m * e)
    (dq : ‖(frame K₂ N₂ (z + τ)).inverse - (frame K₁ N₁ (z + τ)).inverse‖ ≤ 2 * m ^ 2 * e) :
    ‖transfer F' τ K₂ N₂ z - transfer F' τ K₁ N₁ z‖ ≤ 4 * m ^ 4 * e := by
  have he : 0 ≤ e := (norm_nonneg _).trans dp
  have hm0 : 0 ≤ m := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e0 : (transfer F' τ K₂ N₂ z - transfer F' τ K₁ N₁ z) v =
      ((frame K₂ N₂ (z + τ)).inverse - (frame K₁ N₁ (z + τ)).inverse) (F' (K₂ z) (frame K₂ N₂ z v)) +
        ((frame K₁ N₁ (z + τ)).inverse ((F' (K₂ z) - F' (K₁ z)) (frame K₂ N₂ z v)) +
          (frame K₁ N₁ (z + τ)).inverse (F' (K₁ z) ((frame K₂ N₂ z - frame K₁ N₁ z) v))) := by
    simp only [transfer, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  have hp : ‖frame K₂ N₂ z v‖ ≤ m * ‖v‖ := (frame K₂ N₂ z).le_of_opNorm_le p2 v
  have c1 : ‖((frame K₂ N₂ (z + τ)).inverse - (frame K₁ N₁ (z + τ)).inverse)
      (F' (K₂ z) (frame K₂ N₂ z v))‖ ≤ 2 * m ^ 2 * e * (m * (m * ‖v‖)) :=
    (ContinuousLinearMap.le_of_opNorm_le _ dq _).trans (by
      gcongr; exact ((F' (K₂ z)).le_of_opNorm_le a2 _).trans (by gcongr))
  have c2 : ‖(frame K₁ N₁ (z + τ)).inverse ((F' (K₂ z) - F' (K₁ z)) (frame K₂ N₂ z v))‖ ≤
      m * (m * e * (m * ‖v‖)) :=
    (ContinuousLinearMap.le_of_opNorm_le _ q1 _).trans (by
      gcongr; exact (ContinuousLinearMap.le_of_opNorm_le _ da _).trans (by gcongr))
  have c3 : ‖(frame K₁ N₁ (z + τ)).inverse (F' (K₁ z) ((frame K₂ N₂ z - frame K₁ N₁ z) v))‖ ≤
      m * (m * (e * ‖v‖)) :=
    (ContinuousLinearMap.le_of_opNorm_le _ q1 _).trans (by
      gcongr; exact ((F' (K₁ z)).le_of_opNorm_le a1 _).trans (by
        gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ dp _))
  have hm3 : m ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have hm2 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  rw [e0]
  calc _ ≤ 2 * m ^ 2 * e * (m * (m * ‖v‖)) + (m * (m * e * (m * ‖v‖)) + m * (m * (e * ‖v‖))) :=
        (norm_add_le _ _).trans (add_le_add c1 ((norm_add_le _ _).trans (add_le_add c2 c3)))
    _ = (2 * m ^ 4 + m ^ 3 + m ^ 2) * e * ‖v‖ := by ring
    _ ≤ (2 * m ^ 4 + m ^ 4 + m ^ 4) * e * ‖v‖ := by gcongr
    _ = _ := by ring

theorem norm_blocks_le {A : ℂ × W →L[ℂ] ℂ × W} {c : ℝ} (hA : ‖A‖ ≤ c) (w : W) :
    ‖(A (0, w)).1‖ ≤ c * ‖w‖ ∧ ‖(A (0, w)).2‖ ≤ c * ‖w‖ := by
  have h := A.le_of_opNorm_le hA (0, w)
  have h2 : ‖((0, w) : ℂ × W)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2] at h
  exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩

/-- The defect of the frame `(K', N(1 + η))`. -/
theorem defect_corrected_le {F' : E → E →L[ℂ] E} {τ : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}
    {η : ℂ → W →L[ℂ] W} {z : ℂ} {X : ℝ} (hP : (frame K N (z + τ)).IsInvertible)
    (hP' : (frame K (fun z => N z + (N z).comp (η z)) (z + τ)).IsInvertible) (hX : 0 ≤ X)
    (hη : ‖η (z + τ)‖ ≤ 1 / 2)
    (h : ∀ w, ‖w + η z w + frameDefect F' τ K N z (w + η z w) - w - η (z + τ) w‖ ≤ X * ‖w‖) :
    ‖frameDefect F' τ K (fun z => N z + (N z).comp (η z)) z‖ ≤ 2 * X := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  set N' := fun z => N z + (N z).comp (η z) with hN'
  set v := transfer F' τ K N' z (0, w) with hv
  have h1 : frame K N' (z + τ) v = F' (K z) (frame K N' z (0, w)) := hP'.self_apply_inverse _
  have h2 : frame K N (z + τ) (transfer F' τ K N z (0, w + η z w)) =
      F' (K z) (frame K N z (0, w + η z w)) := hP.self_apply_inverse _
  have h3 : frame K N' z (0, w) = frame K N z (0, w + η z w) := by simp [hN']
  have h4 : frame K N' (z + τ) v = frame K N (z + τ) (v.1, v.2 + η (z + τ) v.2) := by simp [hN']
  have h5 : (v.1, v.2 + η (z + τ) v.2) = transfer F' τ K N z (0, w + η z w) := by
    have := congrArg (frame K N (z + τ)).inverse (h4.symm.trans (h1.trans ((congrArg (F' (K z)) h3).trans h2.symm)))
    have a := hP.inverse_apply_self (v.1, v.2 + η (z + τ) v.2)
    have b := hP.inverse_apply_self (transfer F' τ K N z (0, w + η z w))
    exact a.symm.trans (this.trans b)
  set y := frameDefect F' τ K N' z w with hy
  have h6 : v.2 = w + y := by
    show v.2 = w + ((transfer F' τ K N' z (0, w)).2 - w)
    rw [← hv]; abel
  have h7 : y + η (z + τ) y = w + η z w + frameDefect F' τ K N z (w + η z w) - w - η (z + τ) w := by
    have := congrArg Prod.snd h5
    rw [transfer_blocks] at this
    simp only [zero_smul, add_zero, h6, map_add] at this
    rw [map_add, ← this]; abel
  have h8 : ‖y‖ ≤ X * ‖w‖ + 1 / 2 * ‖y‖ := by
    have e : y = (y + η (z + τ) y) - η (z + τ) y := by abel
    calc ‖y‖ = ‖(y + η (z + τ) y) - η (z + τ) y‖ := congrArg _ e
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (h7 ▸ h w) (ContinuousLinearMap.le_of_opNorm_le _ hη _))
  linarith

section

variable [StarAddMonoid E] [StarAddMonoid W] [NormedStarGroup E] [StarModule ℂ E] [NormedStarGroup W]
  [StarModule ℂ W] [CompleteSpace E] [CompleteSpace W] {V : Set E} {F : E → E} {F' : E → E →L[ℂ] E}
  {R : E →L[ℂ] E} {M ρ τ r T ε δ σ : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}

/-- **One Newton step.** -/
theorem newton_circle_step {ν : ℕ} {L : ℝ} {w₀ : W} (hLc : SolverBound ℂ ν L)
    (hLW : SolverBound W ν L) (hL : SolverBound (W →L[ℂ] W) ν L)
    (h : StepData V F F' R M ρ τ r T ε ε K N) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hi : Irrational τ)
    (hLT : L ≤ T) (hσT : 1 / σ ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : 1 / δ ≤ T) (hδρ : 4 * δ < ρ)
    (hw : ‖w₀‖ ≤ 1) (hws : star w₀ = w₀) (hlam : 1 ≤ T * ‖vmean (fun z => twist F' τ K N z w₀)‖)
    (s1 : T ^ (6 * ν + 71) * ε ≤ 1) (s2 : T ^ (6 * ν + 71) * ε ≤ r / 2) :
    ∃ (K' : ℂ → E) (N' : ℂ → W →L[ℂ] E), Circle (ρ - 4 * δ) R K' N' ∧
      ∀ z ∈ strip (ρ - 4 * δ), (frame K' N' z).IsInvertible ∧
        ‖K' z - K z‖ ≤ T ^ (6 * ν + 71) * ε ∧
        ‖frame K' N' z - frame K N z‖ ≤ T ^ (6 * ν + 71) * ε ∧
        ‖circleError F τ K' z‖ ≤ T ^ (6 * ν + 71) * ε ^ 2 ∧
        ‖frameDefect F' τ K' N' z‖ ≤ T ^ (6 * ν + 71) * ε ^ 2 := by
  have hT0 := h.T0
  have hT1 := h.T1
  have hT4 := h.T4
  have hε := h.ε0
  have mono : ∀ {a b : ℕ}, a ≤ b → T ^ a * ε ≤ T ^ b * ε := fun hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 hab) hε
  have quarter : ∀ {a : ℕ}, a < 6 * ν + 71 → T ^ a * ε ≤ 1 / 4 := fun {a} ha => by
    have h1 : T ^ (a + 1) * ε ≤ 1 := (mono (by omega)).trans s1
    have h3 : 0 ≤ T ^ a * ε := by positivity
    have h4 : 4 * (T ^ a * ε) ≤ T * (T ^ a * ε) := mul_le_mul_of_nonneg_right hT4 h3
    rw [pow_succ', mul_assoc] at h1
    linarith
  have hε1 : ε ≤ 1 := h.d1
  have hTT : T ≤ T ^ 2 := by nlinarith
  obtain ⟨ξ, x1, x2, x3, x4, x5⟩ := h.newton_curve hLc hLW hσ hτ hi hLT hσT hδ hδ1 hδT (by linarith)
    hw hws hlam
  -- the new curve
  have sub2 : strip (ρ - 2 * δ) ⊆ strip ρ := strip_mono (by linarith)
  have sub3 : strip (ρ - 3 * δ) ⊆ strip (ρ - 2 * δ) := strip_mono (by linarith)
  have sub4 : strip (ρ - 4 * δ) ⊆ strip (ρ - 3 * δ) := strip_mono (by linarith)
  have hc2 := h.circ.mono (show ρ - 2 * δ ≤ ρ by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℂ → E, u = fun z => frame K N z (ξ z) := ⟨_, rfl⟩
  have pu : Per (ρ - 2 * δ) u := hu ▸ (h.per_frame.mono (by linarith)).clm_apply x1
  have bu : ∀ z ∈ strip (ρ - 2 * δ), ‖u z‖ ≤ T ^ (2 * ν + 18) * ε := fun z hz => by
    rw [hu]
    calc _ ≤ T * (T ^ (2 * ν + 17) * ε) :=
          ((frame K N z).le_of_opNorm_le (h.fb.le z (sub2 hz)) _).trans (by gcongr; exact x4 z hz)
      _ = _ := by ring
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℂ → E, K₂ = fun z => K z + u z := ⟨_, rfl⟩
  have pK₂ : Per (ρ - 2 * δ) K₂ := hK₂ ▸ hc2.perK.add pu
  have dK : ∀ z ∈ strip (ρ - 2 * δ), K₂ z - K z = u z := fun z _ => by rw [hK₂]; simp
  have bK : ∀ z ∈ strip (ρ - 2 * δ), ‖K₂ z - K z‖ ≤ T ^ (2 * ν + 18) * ε := fun z hz => by
    rw [dK z hz]; exact bu z hz
  have hρ : 0 < ρ := by linarith
  have c₂ : Circle (ρ - 2 * δ) R K₂ N := by
    refine ⟨pK₂, hc2.perN, fun z hz => ?_, hc2.symN, fun x => ?_, h.circ.realN⟩
    · rw [hK₂, hu]
      simp only [map_add, h.circ.symK z (sub2 hz), h.circ.sym_frame (sub2 hz), x2 z hz]
    · rw [hK₂, hu]
      simp only [star_add, h.circ.realK, h.star_frame hρ, x3]
  have bK' : ∀ z ∈ strip (ρ - 3 * δ), ‖deriv K₂ z - deriv K z‖ ≤ T ^ (2 * ν + 19) * ε := fun z hz => by
    have hz2 := sub3 hz
    have e : deriv K₂ z = deriv K z + deriv u z := by
      rw [hK₂]; exact ((hc2.perK.hasDerivAt hz2).add (pu.hasDerivAt hz2)).deriv
    have h1 := pu.norm_deriv_le hδ bu z (by convert hz using 2; ring)
    rw [e, add_sub_cancel_left]
    calc _ ≤ T ^ (2 * ν + 18) * ε / δ := h1
      _ = T ^ (2 * ν + 18) * (1 / δ) * ε := by ring
      _ ≤ T ^ (2 * ν + 18) * T * ε := by gcongr
      _ = _ := by ring
  have hr0 := h.r0
  have bKr : ∀ z ∈ strip (ρ - 2 * δ), ‖u z‖ ≤ r / 2 := fun z hz =>
    (bu z hz).trans ((mono (by omega)).trans s2)
  have mem₂ : ∀ z ∈ strip (ρ - 2 * δ), K₂ z ∈ V := fun z hz => by
    refine h.ball z (sub2 hz) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, dK z hz]; linarith [bKr z hz]
  have er₂ : ∀ z ∈ strip (ρ - 2 * δ), ‖circleError F τ K₂ z‖ ≤ T ^ (4 * ν + 38) * ε ^ 2 := fun z hz => by
    have hz0 := sub2 hz
    have t := h.map.taylor h.M0 (h.ball z hz0) ((bKr z hz).trans (by linarith))
    have e : circleError F τ K₂ z = (F (K z + u z) - F (K z) - F' (K z) (u z)) +
        frame K N (z + τ) (frameError F τ K N z + transfer F' τ K N z (ξ z) - ξ (z + τ)) := by
      rw [map_sub, map_add, frame_frameError h.fb hz0, frame_transfer h.fb hz0]
      simp only [circleError, hK₂, hu]; abel
    have p := pow_add_pow_le hT4 (show 4 * ν + 37 < 4 * ν + 38 by omega)
      (show 2 * ν + 21 < 4 * ν + 38 by omega)
    rw [e]
    calc _ ≤ T * (T ^ (2 * ν + 18) * ε) ^ 2 + T * (T ^ (2 * ν + 20) * ε ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add (t.trans ?_) ?_)
          · have := h.MT
            have := bu z hz
            gcongr
          · exact (ContinuousLinearMap.le_of_opNorm_le _ (h.fb.le _ (shift_mem hz0 τ)) _).trans (by
              gcongr; exact x5 z hz)
      _ = (T ^ (4 * ν + 37) + T ^ (2 * ν + 21)) * ε ^ 2 := by ring
      _ ≤ _ := by gcongr
  have small2 : T ^ (4 * ν + 38) * ε ^ 2 ≤ r / 2 := by
    calc _ = T ^ (4 * ν + 38) * ε * ε := by ring
      _ ≤ T ^ (4 * ν + 38) * ε * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact (mono (by omega)).trans s2
  -- its frame
  have f₂ : ∀ z ∈ strip (ρ - 3 * δ), ‖frame K₂ N z - frame K N z‖ ≤ T ^ (2 * ν + 19) * ε := fun z hz => by
    have := frame_sub_le (N₁ := N) (N₂ := N) (bK' z hz) (b := 0) (by simp)
    rwa [add_zero] at this
  have near₂ := fun z (hz : z ∈ strip (ρ - 3 * δ)) =>
    isInvertible_of_near (h.fb.inv z (sub2 (sub3 hz))) (h.fb.le_inv z (sub2 (sub3 hz))) (f₂ z hz)
      (by
        have := quarter (show 2 * ν + 20 < 6 * ν + 71 by omega)
        calc _ = T ^ (2 * ν + 20) * ε := by ring
          _ ≤ _ := by linarith)
  have norm₂ : ∀ z ∈ strip (ρ - 3 * δ), ‖frame K₂ N z‖ ≤ 2 * T := fun z hz => by
    have h1 := f₂ z hz
    have h2 := h.fb.le z (sub2 (sub3 hz))
    have h3 := quarter (show 2 * ν + 19 < 6 * ν + 71 by omega)
    have h4 := norm_add_le (frame K₂ N z - frame K N z) (frame K N z)
    rw [sub_add_cancel] at h4
    linarith
  have fb₂ : FrameBound (ρ - 3 * δ) (T ^ 2) K₂ N :=
    ⟨fun z hz => (near₂ z hz).1, fun z hz => (norm₂ z hz).trans (by nlinarith),
      fun z hz => (near₂ z hz).2.1.trans (by nlinarith)⟩
  have d₂ : ∀ z ∈ strip (ρ - 3 * δ), ‖frameDefect F' τ K₂ N z‖ ≤ T ^ (2 * ν + 31) * ε := fun z hz => by
    have hz2 := sub3 hz
    have hz0 := sub2 hz2
    have hzs := shift_mem hz τ
    have t := transfer_sub_le (F' := F') (τ := τ) (K₁ := K) (K₂ := K₂) (N₁ := N) (N₂ := N) (z := z)
      (m := 2 * T) (e := T ^ (2 * ν + 19) * ε) (by linarith) (norm₂ z hz)
      ((h.fb.le_inv _ (shift_mem hz0 τ)).trans (by linarith))
      ((h.map.bound _ (h.mem hz0)).trans (by linarith [h.MT]))
      ((h.map.bound _ (mem₂ z hz2)).trans (by linarith [h.MT])) (f₂ z hz)
      ((h.map.lip _ (mem₂ z hz2) _ (h.mem hz0)).trans (by
        have h1 := h.MT
        have h2 := (bK z hz2).trans (mono (show 2 * ν + 18 ≤ 2 * ν + 19 by omega))
        calc _ ≤ T * (T ^ (2 * ν + 19) * ε) := by gcongr
          _ ≤ 2 * T * (T ^ (2 * ν + 19) * ε) := by gcongr; linarith))
      ((near₂ _ hzs).2.2.trans (by gcongr; linarith))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have t1 := (norm_blocks_le t w).2
    have e : frameDefect F' τ K₂ N z w = ((transfer F' τ K₂ N z - transfer F' τ K N z) (0, w)).2 +
        frameDefect F' τ K N z w := by
      show (transfer F' τ K₂ N z (0, w)).2 - w = _ + ((transfer F' τ K N z (0, w)).2 - w)
      rw [sub_apply, Prod.snd_sub]; abel
    have p := pow_add_pow_le hT4 (show 2 * ν + 27 < 2 * ν + 28 by omega) (show 0 < 2 * ν + 28 by omega)
    have h64 : 4 * (2 * T) ^ 4 * (T ^ (2 * ν + 19) * ε) ≤ T ^ (2 * ν + 27) * ε := by
      have h1 : (64 : ℝ) ≤ T ^ 4 := by
        calc (64 : ℝ) ≤ 4 ^ 4 := by norm_num
          _ ≤ T ^ 4 := by gcongr
      calc _ = 64 * (T ^ (2 * ν + 23) * ε) := by ring
        _ ≤ T ^ 4 * (T ^ (2 * ν + 23) * ε) := by gcongr
        _ = _ := by ring
    rw [e]
    calc _ ≤ T ^ (2 * ν + 27) * ε * ‖w‖ + ε * ‖w‖ :=
          (norm_add_le _ _).trans (add_le_add (t1.trans (by gcongr))
            ((frameDefect F' τ K N z).le_of_opNorm_le (h.dle z hz0) w))
      _ = (T ^ (2 * ν + 27) + T ^ 0) * ε * ‖w‖ := by ring
      _ ≤ T ^ (2 * ν + 28) * ε * ‖w‖ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (mono (by omega)) (norm_nonneg _)
  have hS₂ : StepData V F F' R M (ρ - 3 * δ) τ (r / 2) (T ^ 2) (T ^ (4 * ν + 38) * ε ^ 2)
      (T ^ (2 * ν + 31) * ε) K₂ N :=
    { map := h.map, M0 := h.M0, MT := h.MT.trans hTT, T4 := hT4.trans hTT, circ := c₂.mono (by linarith),
      fb := fb₂
      ball := fun z hz => (Metric.closedBall_subset_closedBall' (by
        rw [dist_eq_norm, dK z (sub3 hz)]; linarith [bKr z (sub3 hz)])).trans (h.ball z (sub2 (sub3 hz)))
      ε0 := by positivity
      εr := small2
      err := fun z hz => er₂ z (sub3 hz)
      d0 := by positivity
      d1 := (quarter (by omega)).trans (by norm_num)
      dle := d₂ }
  obtain ⟨η, y1, y2, y3, y4, y5⟩ := hS₂.newton_frame hL hσ hτ hi (hLT.trans hTT) (hσT.trans hTT) hδ hδ1
    (hδT.trans hTT) (by linarith)
  have e4 : ρ - 3 * δ - δ = ρ - 4 * δ := by ring
  rw [e4] at y4 y5
  have bη : ∀ z ∈ strip (ρ - 4 * δ), ‖η z‖ ≤ T ^ (4 * ν + 37) * ε := fun z hz =>
    (y4 z hz).trans (le_of_eq (by ring))
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℂ → W →L[ℂ] E, N₃ = fun z => N z + (N z).comp (η z) := ⟨_, rfl⟩
  have aN₃ : ∀ z w, N₃ z w = N z (w + η z w) := fun z w => by rw [hN₃]; simp
  have hc4 := c₂.mono (show ρ - 4 * δ ≤ ρ - 2 * δ by linarith)
  have c₃ : Circle (ρ - 4 * δ) R K₂ N₃ := by
    refine ⟨hc4.perK, hN₃ ▸ hc4.perN.add (hc4.perN.clm_clm (y1.mono (by linarith))), hc4.symK,
      fun z hz w => ?_, hc4.realK, fun x w => ?_⟩
    · rw [aN₃, aN₃, hc4.symN z hz, y2 z (sub4 hz)]
    · rw [aN₃, aN₃, hc4.realN, star_add, y3]
  have bN₃ : ∀ z ∈ strip (ρ - 4 * δ), ‖N₃ z - N z‖ ≤ T ^ (4 * ν + 38) * ε := fun z hz => by
    have e : N₃ z - N z = (N z).comp (η z) := by rw [hN₃]; simp
    rw [e]
    calc _ ≤ T * (T ^ (4 * ν + 37) * ε) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          gcongr
          · exact (norm_normal_le K N z).trans (h.fb.le z (sub2 (sub3 (sub4 hz))))
          · exact bη z hz)
      _ = _ := by ring
  have inv₃ : ∀ z ∈ strip (ρ - 4 * δ), (frame K₂ N₃ z).IsInvertible := fun z hz => by
    have h1 := frame_sub_le (K₁ := K₂) (K₂ := K₂) (a := 0) (by simp) (bN₃ z hz)
    rw [zero_add] at h1
    refine (isInvertible_of_near (fb₂.inv z (sub4 hz)) (fb₂.le_inv z (sub4 hz)) h1 ?_).1
    have := quarter (show 4 * ν + 40 < 6 * ν + 71 by omega)
    calc _ = T ^ (4 * ν + 40) * ε := by ring
      _ ≤ _ := by linarith
  refine ⟨K₂, N₃, c₃, fun z hz => ⟨inv₃ z hz, ?_, ?_, ?_, ?_⟩⟩
  · exact (bK z (sub3 (sub4 hz))).trans (mono (by omega))
  · have p := pow_add_pow_le hT4 (show 2 * ν + 19 < 4 * ν + 39 by omega)
      (show 4 * ν + 38 < 4 * ν + 39 by omega)
    calc _ ≤ T ^ (2 * ν + 19) * ε + T ^ (4 * ν + 38) * ε := frame_sub_le (bK' z (sub4 hz)) (bN₃ z hz)
      _ = (T ^ (2 * ν + 19) + T ^ (4 * ν + 38)) * ε := by ring
      _ ≤ T ^ (4 * ν + 39) * ε := by gcongr
      _ ≤ _ := mono (by omega)
  · refine (er₂ z (sub3 (sub4 hz))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 (by omega)) (sq_nonneg ε)
  · have hX : 0 ≤ (T ^ 2) ^ 6 * (T ^ (4 * ν + 38) * ε ^ 2) + (T ^ (2 * ν + 31) * ε) ^ 2 +
        (T ^ 2) ^ (ν + 3) * (T ^ (2 * ν + 31) * ε) ^ 2 := by positivity
    have hzs := shift_mem hz τ
    have t := defect_corrected_le (F' := F') (τ := τ) (η := η) (fb₂.inv _ (sub4 hzs))
      (hN₃ ▸ inv₃ _ hzs) hX ((bη _ hzs).trans (by
        have := quarter (show 4 * ν + 37 < 6 * ν + 71 by omega)
        linarith)) (y5 z hz)
    rw [← hN₃] at t
    have p1 := pow_add_pow_le hT4 (show 4 * ν + 50 < 4 * ν + 63 by omega)
      (show 4 * ν + 62 < 4 * ν + 63 by omega)
    have p2 := pow_add_pow_le hT4 (show 4 * ν + 63 < 6 * ν + 69 by omega)
      (show 6 * ν + 68 < 6 * ν + 69 by omega)
    refine t.trans ?_
    have hq : 0 ≤ T ^ (6 * ν + 69) := by positivity
    calc _ = 2 * ((T ^ (4 * ν + 50) + T ^ (4 * ν + 62) + T ^ (6 * ν + 68)) * ε ^ 2) := by ring
      _ ≤ 2 * ((T ^ (4 * ν + 63) + T ^ (6 * ν + 68)) * ε ^ 2) := by gcongr
      _ ≤ 2 * (T ^ (6 * ν + 69) * ε ^ 2) := by gcongr
      _ ≤ T ^ 2 * (T ^ (6 * ν + 69) * ε ^ 2) := by gcongr; nlinarith
      _ = _ := by ring

theorem stage_scales {t Λ C ε : ℝ} {q : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hΛ : 0 < Λ) (hε : 0 ≤ ε) (hC : C = (Λ * (16 / ρ)) ^ q) (c1 : C * ε ≤ (1 / 2) ^ (q + 1)) :
    ∃ δ T, 0 < δ ∧ δ ≤ 1 ∧ Λ ≤ T ∧ Λ / δ ≤ T ∧ 4 * δ < ρ / 2 + ρ / 2 * t ∧
      T ^ q * (ε * t ^ (q + 1)) = C * ε * t ∧
      T ^ q * (ε * t ^ (q + 1)) ^ 2 ≤ ε * (t / 2) ^ (q + 1) ∧
      ρ / 2 + ρ / 2 * t - 4 * δ = ρ / 2 + ρ / 2 * (t / 2) := by
  have hTt : Λ / (ρ / 16 * t) * t = Λ * (16 / ρ) := by field_simp
  have hTq : (Λ / (ρ / 16 * t)) ^ q * (ε * t ^ (q + 1)) = C * ε * t := by
    rw [hC, ← hTt, mul_pow]; ring
  have hδ0 : 0 < ρ / 16 * t := by positivity
  have hδ1 : ρ / 16 * t ≤ 1 := by nlinarith
  refine ⟨ρ / 16 * t, Λ / (ρ / 16 * t), hδ0, hδ1, ?_, le_rfl, by nlinarith, hTq, ?_, by ring⟩
  · rw [le_div_iff₀ hδ0]; nlinarith
  calc _ = ((Λ / (ρ / 16 * t)) ^ q * (ε * t ^ (q + 1))) * (ε * t ^ (q + 1)) := by ring
    _ = (C * ε * t) * (ε * t ^ (q + 1)) := by rw [hTq]
    _ ≤ ((1 / 2) ^ (q + 1) * 1) * (ε * t ^ (q + 1)) := by gcongr
    _ = _ := by simp only [div_pow, one_pow]; ring

omit [NormedStarGroup E] [StarModule ℂ E] [NormedStarGroup W] [StarModule ℂ W] in
theorem twist_near {T T' r r' d d' ε ε' ρ' x : ℝ} {w₀ : W} {K₀ K : ℂ → E} {N₀ N : ℂ → W →L[ℂ] E}
    (hS : StepData V F F' R M ρ' τ r T d d' K N) (hS0 : StepData V F F' R M ρ τ r' T' ε ε' K₀ N₀)
    (hρ : ρ' ≤ ρ) (hρ2 : 0 < ρ') (hM : 1 ≤ M) (hMT : 2 * M ≤ T) (hx0 : 0 ≤ x)
    (hP : ∀ z ∈ strip ρ', ‖frame K N z‖ ≤ 2 * M)
    (hD : ∀ z ∈ strip ρ', ‖(frame K N z).inverse - (frame K₀ N₀ z).inverse‖ ≤ 2 * M ^ 2 * (2 * x))
    (hP₀ : FrameBound ρ M K₀ N₀) (k0 : ∀ z ∈ strip ρ', ‖K z - K₀ z‖ ≤ 2 * x)
    (k1 : ∀ z ∈ strip ρ', ‖frame K N z - frame K₀ N₀ z‖ ≤ 2 * x) (hw : ‖w₀‖ ≤ 1)
    (hlam : 1 ≤ M * ‖vmean (fun z => twist F' τ K₀ N₀ z w₀)‖) (c3 : 256 * M ^ 5 * x ≤ 1) :
    1 ≤ T * ‖vmean (fun z => twist F' τ K N z w₀)‖ := by
  have hsub := strip_mono hρ
  have p1 := hS.per_twist.clm_apply (.const w₀)
  have p2 := (hS0.per_twist.mono hρ).clm_apply (.const w₀)
  have h1 : ‖vmean (fun z => twist F' τ K N z w₀ - twist F' τ K₀ N₀ z w₀)‖ ≤
      64 * M ^ 4 * (2 * x) := norm_vmean_le fun y => by
    have hy := ofReal_mem_strip hρ2 y
    have hys := shift_mem hy τ
    have t0 := transfer_sub_le (F' := F') (τ := τ) (K₁ := K₀) (K₂ := K) (N₁ := N₀) (N₂ := N)
      (z := y) (m := 2 * M) (e := 2 * x) (by linarith) (hP _ hy)
      ((hP₀.le_inv _ (hsub hys)).trans (by linarith))
      ((hS.map.bound _ (hS0.mem (hsub hy))).trans (by linarith))
      ((hS.map.bound _ (hS.mem hy)).trans (by linarith)) (k1 _ hy)
      ((hS.map.lip _ (hS.mem hy) _ (hS0.mem (hsub hy))).trans
        (mul_le_mul (by linarith) (k0 _ hy) (norm_nonneg _) (by linarith)))
      ((hD _ hys).trans (by nlinarith [sq_nonneg M]))
    have t1 := (norm_blocks_le t0 w₀).1
    calc _ ≤ 4 * (2 * M) ^ 4 * (2 * x) * ‖w₀‖ := t1
      _ ≤ 4 * (2 * M) ^ 4 * (2 * x) * 1 := by gcongr
      _ = _ := by ring
  rw [p1.mean_sub p2 hρ2] at h1
  have h2 := norm_sub_norm_le (vmean fun z => twist F' τ K₀ N₀ z w₀)
    (vmean fun z => twist F' τ K N z w₀)
  rw [norm_sub_rev] at h2
  set A := ‖vmean fun z => twist F' τ K₀ N₀ z w₀‖
  set B := ‖vmean fun z => twist F' τ K N z w₀‖
  have h3 : M * A ≤ M * (B + 64 * M ^ 4 * (2 * x)) := by gcongr; linarith
  have h4 : M * (64 * M ^ 4 * (2 * x)) ≤ 1 / 2 := by
    calc _ = 256 * M ^ 5 * x / 2 := by ring
      _ ≤ _ := by linarith
  have h5 : 1 / 2 ≤ M * B := by linarith
  have h6 : 2 * M * B ≤ T * B := mul_le_mul_of_nonneg_right hMT (norm_nonneg _)
  linarith

/-- The `n`-th iterate lives on `S_{ρ/2 + ρ 2^{-n}/2}`. -/
structure CircleStage (F : E → E) (F' : E → E →L[ℂ] E) (R : E →L[ℂ] E) (ρ τ η ε : ℝ) (q : ℕ)
    (K₀ : ℂ → E) (N₀ : ℂ → W →L[ℂ] E) (n : ℕ) (K : (ℂ → E) × (ℂ → W →L[ℂ] E)) : Prop where
  circ : Circle (ρ / 2 + ρ / 2 * (1 / 2) ^ n) R K.1 K.2
  inv : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n), (frame K.1 K.2 z).IsInvertible
  close : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n), ‖K.1 z - K₀ z‖ ≤ η * (1 - (1 / 2) ^ n)
  close' : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n),
    ‖frame K.1 K.2 z - frame K₀ N₀ z‖ ≤ η * (1 - (1 / 2) ^ n)
  error : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n),
    ‖circleError F τ K.1 z‖ ≤ ε * ((1 / 2) ^ n) ^ (q + 1)
  frameDefect : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n),
    ‖Geomnum.frameDefect F' τ K.1 K.2 z‖ ≤ ε * ((1 / 2) ^ n) ^ (q + 1)

omit [NormedStarGroup E] [StarModule ℂ E] [NormedStarGroup W] [StarModule ℂ W] [CompleteSpace E]
  [CompleteSpace W] in
theorem stage_data {ρ' T d : ℝ} {K₀ K : ℂ → E} {N : ℂ → W →L[ℂ] E} (hF : RevMap V F F' R M)
    (hM : 1 ≤ M) (hMT : 2 * M ≤ T) (hT : 4 ≤ T) (hK : Circle ρ' R K N) (hρ : strip ρ' ⊆ strip ρ)
    (hi : ∀ z ∈ strip ρ', (frame K N z).IsInvertible) (hP : ∀ z ∈ strip ρ', ‖frame K N z‖ ≤ 2 * M)
    (hI : ∀ z ∈ strip ρ', ‖(frame K N z).inverse‖ ≤ 2 * M)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K₀ z) r ⊆ V) (k0 : ∀ z ∈ strip ρ', ‖K z - K₀ z‖ ≤ r / 2)
    (hd : 0 ≤ d) (hdr : d ≤ r / 2) (hd1 : d ≤ 1)
    (kE : ∀ z ∈ strip ρ', ‖circleError F τ K z‖ ≤ d)
    (kD : ∀ z ∈ strip ρ', ‖Geomnum.frameDefect F' τ K N z‖ ≤ d) :
    StepData V F F' R M ρ' τ (r / 2) T d d K N where
  map := hF
  M0 := by linarith
  MT := by linarith
  T4 := hT
  circ := hK
  fb := ⟨hi, fun z hz => (hP z hz).trans hMT, fun z hz => (hI z hz).trans hMT⟩
  ball := fun z hz => (Metric.closedBall_subset_closedBall' (by
    rw [dist_eq_norm]; linarith [k0 z hz])).trans (hV z (hρ hz))
  ε0 := hd
  εr := hdr
  err := kE
  d0 := hd
  d1 := hd1
  dle := kD

set_option maxHeartbeats 1000000 in
-- 30 hypotheses and six bounds in one step
theorem circle_stage_step {ν : ℕ} {L Λ C : ℝ} {w₀ : W} {K₀ : ℂ → E} {N₀ : ℂ → W →L[ℂ] E}
    (hLc : SolverBound ℂ ν L) (hLW : SolverBound W ν L) (hL : SolverBound (W →L[ℂ] W) ν L)
    (hF : RevMap V F F' R M) (hM : 1 ≤ M) (hK₀ : Circle ρ R K₀ N₀) (hP₀ : FrameBound ρ M K₀ N₀)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K₀ z) r ⊆ V) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hi : Irrational τ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r) (hw : ‖w₀‖ ≤ 1) (hws : star w₀ = w₀)
    (hlam : 1 ≤ M * ‖vmean (fun z => twist F' τ K₀ N₀ z w₀)‖)
    (l1 : 4 ≤ Λ) (l2 : 2 * M ≤ Λ) (l3 : L ≤ Λ) (l4 : 1 / σ ≤ Λ) (hε : 0 ≤ ε)
    (hC : C = (Λ * (16 / ρ)) ^ (6 * ν + 71)) (e0 : ∀ z ∈ strip ρ, ‖circleError F τ K₀ z‖ ≤ ε)
    (e1 : ∀ z ∈ strip ρ, ‖Geomnum.frameDefect F' τ K₀ N₀ z‖ ≤ ε)
    (c1 : C * ε ≤ (1 / 2) ^ (6 * ν + 72)) (c2 : C * ε ≤ r / 8) (c3 : 256 * M ^ 5 * (C * ε) ≤ 1)
    (n : ℕ) (K : (ℂ → E) × (ℂ → W →L[ℂ] E))
    (hK : CircleStage F F' R ρ τ (2 * (C * ε)) ε (6 * ν + 71) K₀ N₀ n K) :
    ∃ K', CircleStage F F' R ρ τ (2 * (C * ε)) ε (6 * ν + 71) K₀ N₀ (n + 1) K' ∧
      ∀ z ∈ strip (ρ / 2), dist (K.1 z) (K'.1 z) ≤ C * ε * (1 / 2) ^ n := by
  obtain ⟨K, N⟩ := K
  obtain ⟨kc, kinv, k0, k1, kE, kD⟩ := hK
  simp only at kc kinv k0 k1 kE kD
  have hs : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
  have ht0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have ht1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  generalize (1 / 2 : ℝ) ^ n = t at *
  obtain ⟨q, hq⟩ : ∃ q, q = 6 * ν + 71 := ⟨_, rfl⟩
  rw [show 6 * ν + 72 = q + 1 by omega] at c1
  rw [← hq] at hC kE kD ⊢
  have hΛ0 : 0 < Λ := by linarith
  have b1 : 1 ≤ 16 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hB1 : 1 ≤ Λ * (16 / ρ) := by nlinarith
  have hC1 : 1 ≤ C := hC ▸ one_le_pow₀ hB1
  have hCε : 0 ≤ C * ε := by positivity
  have hεC : ε ≤ C * ε := le_mul_of_one_le_left hε hC1
  have hM5 : M ≤ M ^ 5 := le_self_pow₀ hM (by norm_num)
  have hM51 : 1 ≤ M ^ 5 := one_le_pow₀ hM
  have c4 : 256 * (C * ε) ≤ 1 := by nlinarith
  have c5 : 256 * (M * (C * ε)) ≤ 1 := by nlinarith
  obtain ⟨δ, T, hδ0, hδ1, hΛT, hδT, hδρ, hTq, hTq2, e4⟩ :=
    stage_scales hρ hρ1 ht0 ht1 hΛ0 hε hC c1
  have hsubρ : strip (ρ / 2 + ρ / 2 * t) ⊆ strip ρ := strip_mono (by nlinarith)
  have hη : 2 * (C * ε) * (1 - t) ≤ 2 * (C * ε) := by nlinarith
  have k0' := fun z hz => (k0 z hz).trans hη
  have k1' := fun z hz => (k1 z hz).trans hη
  have near := fun z (hz : z ∈ strip (ρ / 2 + ρ / 2 * t)) =>
    isInvertible_of_near (hP₀.inv z (hsubρ hz)) (hP₀.le_inv z (hsubρ hz)) (k1' z hz) (by nlinarith)
  have hP2 : ∀ z ∈ strip (ρ / 2 + ρ / 2 * t), ‖frame K N z‖ ≤ 2 * M := fun z hz => by
    have h1 := norm_add_le (frame K N z - frame K₀ N₀ z) (frame K₀ N₀ z)
    rw [sub_add_cancel] at h1
    linarith [k1' z hz, hP₀.le z (hsubρ hz)]
  have hV0 : ∀ z ∈ strip ρ, K₀ z ∈ V := fun z hz =>
    hV z hz (Metric.mem_closedBall_self hr.le)
  have hd1 : ε * t ^ (q + 1) ≤ ε := mul_le_of_le_one_right hε (pow_le_one₀ ht0.le ht1)
  have hMT := l2.trans hΛT
  have hT4 := l1.trans hΛT
  have hS : StepData V F F' R M (ρ / 2 + ρ / 2 * t) τ (r / 2) T (ε * t ^ (q + 1))
      (ε * t ^ (q + 1)) K N :=
    stage_data hF hM hMT hT4 kc hsubρ kinv hP2 (fun z hz => (near z hz).2.1) hV
      (fun z hz => (k0' z hz).trans (by linarith)) (by positivity)
      (by linarith) (by linarith) kE kD
  have hS0 : StepData V F F' R M ρ τ (r / 2) T ε ε K₀ N₀ :=
    stage_data hF hM hMT hT4 hK₀ subset_rfl hP₀.inv (fun z hz => (hP₀.le z hz).trans (by linarith))
      (fun z hz => (hP₀.le_inv z hz).trans (by linarith)) hV
      (fun z _ => by rw [sub_self, norm_zero]; positivity) hε (by linarith) (by linarith) e0 e1
  have hρ2 : 0 < ρ / 2 + ρ / 2 * t := by positivity
  have htw : 1 ≤ T * ‖vmean (fun z => twist F' τ K N z w₀)‖ :=
    twist_near hS hS0 (by nlinarith) hρ2 hM (l2.trans hΛT) hCε hP2 (fun z hz => (near z hz).2.2) hP₀ k0' k1' hw hlam c3
  have hct : C * ε * t ≤ C * ε := mul_le_of_le_one_right hCε ht1
  obtain ⟨K', N', j0, j⟩ := newton_circle_step hLc hLW hL hS hσ hτ hi (l3.trans hΛT) (l4.trans hΛT)
    hδ0 hδ1 ((div_le_div_of_nonneg_right (by linarith) hδ0.le).trans hδT) hδρ hw hws htw
    (by rw [← hq, hTq]; linarith) (by rw [← hq, hTq]; linarith)
  rw [← hq, hTq, e4] at j
  rw [e4] at j0
  have sub' : strip (ρ / 2 + ρ / 2 * (t / 2)) ⊆ strip (ρ / 2 + ρ / 2 * t) :=
    strip_mono (by nlinarith)
  refine ⟨(K', N'), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun z hz => ?_⟩
  · rw [hs]; exact j0
  · rw [hs]; exact fun z hz => (j z hz).1
  · rw [hs]; intro z hz
    have h1 := norm_add_le (K' z - K z) (K z - K₀ z)
    rw [sub_add_sub_cancel] at h1
    linarith [(j z hz).2.1, k0 z (sub' hz)]
  · rw [hs]; intro z hz
    have h1 := norm_add_le (frame K' N' z - frame K N z) (frame K N z - frame K₀ N₀ z)
    rw [sub_add_sub_cancel] at h1
    linarith [(j z hz).2.2.1, k1 z (sub' hz)]
  · rw [hs]; exact fun z hz => (j z hz).2.2.2.1.trans hTq2
  · rw [hs]; exact fun z hz => (j z hz).2.2.2.2.trans hTq2
  · rw [dist_comm, dist_eq_norm]
    exact (j z (strip_mono (by have : 0 < ρ / 2 * (t / 2) := by positivity
                               linarith) hz)).2.1

end

theorem SolverBound.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ν : ℕ} {L L' : ℝ}
    (h : SolverBound V ν L) (hl : L ≤ L') : SolverBound V ν L' := by
  intro ρ A σ τ f h1 h2 h3 h4 h5 h6
  obtain ⟨g, g1, g2, g3, g4⟩ := h h1 h2 h3 h4 h5 h6
  refine ⟨g, g1, g2, g3, fun δ d1 d2 z hz => (g4 δ d1 d2 z hz).trans ?_⟩
  have : 0 ≤ A := (norm_nonneg _).trans (h3 0 (zero_mem_strip h2))
  gcongr

/-- The limit of the iterates is an exactly invariant circle. -/
theorem circle_limit {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [StarAddMonoid E] [NormedStarGroup E] [NormedAddCommGroup W] [NormedSpace ℂ W] [StarAddMonoid W]
    {V : Set E} {F : E → E} {F' : E → E →L[ℂ] E} {R : E →L[ℂ] E} {M ρ r τ c ε : ℝ} {q : ℕ}
    {K₀ : ℂ → E} {N₀ : ℂ → W →L[ℂ] E} (hF : RevMap V F F' R M) (hρ : 0 < ρ) (hr : 0 < r)
    (hc : 0 ≤ c * ε) (hcr : c * ε ≤ r / 8)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K₀ z) r ⊆ V) (x : ℕ → ℂ → E) (N : ℕ → ℂ → W →L[ℂ] E)
    (hx : ∀ n, CircleStage F F' R ρ τ (2 * (c * ε)) ε q K₀ N₀ n (x n, N n))
    (hs : ∀ n, ∀ z ∈ strip (ρ / 2), dist (x n z) (x (n + 1) z) ≤ c * ε * (1 / 2) ^ n) :
    ∃ K : ℂ → E, Per (ρ / 2) K ∧ (∀ z ∈ strip (ρ / 2), F (K z) = K (z + τ)) ∧
      (∀ z ∈ strip (ρ / 2), R (K z) = K (-z)) ∧ (∀ x : ℝ, star (K x) = K x) ∧
      ∀ z ∈ strip (ρ / 2), ‖K z - K₀ z‖ ≤ 2 * c * ε := by
  have ρn : ∀ n : ℕ, ρ / 2 ≤ ρ / 2 + ρ / 2 * (1 / 2) ^ n := fun n => by
    have : 0 < ρ / 2 * (1 / 2) ^ n := by positivity
    linarith
  have sn := fun n => strip_mono (ρn n)
  have hlim : ∀ z, ∃ l : E, z ∈ strip (ρ / 2) → Tendsto (fun n => x n z) atTop (𝓝 l) := fun z => by
    by_cases hz : z ∈ strip (ρ / 2)
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1 / 2) (c * ε) (by norm_num) fun n => hs n z hz)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose l hl using hlim
  have hrate : ∀ n, ∀ z ∈ strip (ρ / 2), dist (x n z) (l z) ≤ c * ε * (1 / 2) ^ n / (1 - 1 / 2) :=
    fun n z hz => dist_le_of_le_geometric_of_tendsto (1 / 2) (c * ε) (by norm_num)
      (fun n => hs n z hz) (hl z hz) n
  have hg : Tendsto (fun n : ℕ => c * ε * (1 / 2) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (c * ε)).div_const (1 - 1 / 2)
    simpa using this
  have ux : TendstoLocallyUniformlyOn x l atTop (strip (ρ / 2)) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    filter_upwards [hg.eventually (gt_mem_nhds hδ)] with n hn z hz
    rw [dist_comm]
    exact (hrate n z hz).trans_lt hn
  have hρ2 : 0 < ρ / 2 := by positivity
  have h1mem : ∀ z ∈ strip (ρ / 2), z + 1 ∈ strip (ρ / 2) := fun z hz => by
    simpa using (add_ofReal_mem_strip (ρ := ρ / 2) (z := z) 1).2 hz
  have c0 : ∀ z ∈ strip (ρ / 2), ‖l z - K₀ z‖ ≤ 2 * c * ε := fun z hz =>
    le_of_tendsto ((hl z hz).sub_const _).norm (Eventually.of_forall fun n =>
      ((hx n).close z (sn n hz)).trans (by
        have : (0 : ℝ) < (1 / 2) ^ n := by positivity
        nlinarith))
  have hsub : strip (ρ / 2) ⊆ strip ρ := strip_mono (by linarith)
  refine ⟨l, ⟨ux.differentiableOn (Eventually.of_forall fun n => (hx n).circ.perK.diff.mono (sn n))
    (isOpen_strip _), fun z hz => ?_⟩, fun z hz => ?_, fun z hz => ?_, fun t => ?_, c0⟩
  · refine tendsto_nhds_unique (hl _ (h1mem z hz)) ((hl z hz).congr fun n => ?_)
    exact ((hx n).circ.perK.per z (sn n hz)).symm
  · have hzV : l z ∈ V := hV z (hsub hz) (by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [c0 z hz])
    have hzt := (add_ofReal_mem_strip τ).2 hz
    have a1 : Tendsto (fun n => circleError F τ (x n) z) atTop (𝓝 (F (l z) - l (z + τ))) :=
      ((hF.deriv _ hzV).continuousAt.tendsto.comp (hl z hz)).sub (hl _ hzt)
    have a2 : Tendsto (fun n => circleError F τ (x n) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (hx n).error z (sn n hz)) ?_
      have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).pow (q + 1)).const_mul ε)
      simpa using this
    exact sub_eq_zero.1 (tendsto_nhds_unique a1 a2)
  · refine tendsto_nhds_unique ((R.continuous.tendsto _).comp (hl z hz))
      ((hl _ (neg_mem_strip.2 hz)).congr fun n => ?_)
    exact ((hx n).circ.symK z (sn n hz)).symm
  · have ht := ofReal_mem_strip hρ2 t
    refine tendsto_nhds_unique ((continuous_star.tendsto _).comp (hl _ ht)) ((hl _ ht).congr
      fun n => ?_)
    exact ((hx n).circ.realK t).symm

/-- **Invariant circles of reversible maps.** `K₀` is a symmetric real circle with frame `(K₀', N₀)`,
error `ε`, defect `ε` and twist at least `1/M`. The shift `τ` satisfies a Diophantine condition.
Then an exactly invariant symmetric real circle lies within `C ε`. -/
theorem exists_reversible_circle (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [StarAddMonoid E] [NormedStarGroup E] [StarModule ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] [StarAddMonoid W] [NormedStarGroup W] [StarModule ℂ W]
    (ν : ℕ) {M σ ρ r : ℝ} (hM : 1 ≤ M) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ (V : Set E) (F : E → E) (F' : E → E →L[ℂ] E) (R : E →L[ℂ] E) (τ ε : ℝ)
      (K₀ : ℂ → E) (N₀ : ℂ → W →L[ℂ] E) (w₀ : W),
      RevMap V F F' R M → (∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) →
      Circle ρ R K₀ N₀ → FrameBound ρ M K₀ N₀ → (∀ z ∈ strip ρ, Metric.closedBall (K₀ z) r ⊆ V) →
      ‖w₀‖ ≤ 1 → star w₀ = w₀ → 1 ≤ M * ‖vmean (fun z => twist F' τ K₀ N₀ z w₀)‖ → 0 ≤ ε → ε ≤ ε₀ →
      (∀ z ∈ strip ρ, ‖circleError F τ K₀ z‖ ≤ ε) → (∀ z ∈ strip ρ, ‖frameDefect F' τ K₀ N₀ z‖ ≤ ε) →
      ∃ K : ℂ → E, Per (ρ / 2) K ∧ (∀ z ∈ strip (ρ / 2), F (K z) = K (z + τ)) ∧
        (∀ z ∈ strip (ρ / 2), R (K z) = K (-z)) ∧ (∀ x : ℝ, star (K x) = K x) ∧
        ∀ z ∈ strip (ρ / 2), ‖K z - K₀ z‖ ≤ C * ε := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  obtain ⟨L₁, a1, b1⟩ := SolverBound.exists ℂ ν
  obtain ⟨L₂, a2, b2⟩ := SolverBound.exists W ν
  obtain ⟨L₃, a3, b3⟩ := SolverBound.exists (W →L[ℂ] W) ν
  obtain ⟨L, hL⟩ : ∃ L, L = max L₁ (max L₂ L₃) := ⟨_, rfl⟩
  have b1' : SolverBound ℂ ν L := b1.mono (hL ▸ le_max_left _ _)
  have b2' : SolverBound W ν L := b2.mono (hL ▸ (le_max_left _ _).trans (le_max_right _ _))
  have b3' : SolverBound (W →L[ℂ] W) ν L := b3.mono (hL ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max 4 (max (2 * M) (max L (1 / σ))) := ⟨_, rfl⟩
  have l1 : 4 ≤ Λ := hΛ ▸ le_max_left _ _
  have l2 : 2 * M ≤ Λ := hΛ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have l3 : L ≤ Λ := hΛ ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have l4 : 1 / σ ≤ Λ := hΛ ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (Λ * (16 / ρ)) ^ (6 * ν + 71) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨min ((1 / 2) ^ (6 * ν + 72) / C) (min (r / 8 / C) (1 / (256 * M ^ 5) / C)), by positivity,
    2 * C, by positivity, ?_⟩
  intro V F F' R τ ε K₀ N₀ w₀ hF hτ hK₀ hP₀ hV hw hws hlam hε hε0 e0 e1
  have c1 := (le_div_iff₀' hC0).1 (hε0.trans (min_le_left _ _))
  have c2 := (le_div_iff₀' hC0).1 (hε0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c3 := (le_div_iff₀' hC0).1 (hε0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀' (by positivity)] at c3
  have hi : Irrational τ := irrational_of_harmonic fun k hk h1 => by
    have h2 := hτ k hk
    have h3 : 0 < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk)
    have h4 : 0 < σ / |(k : ℝ)| ^ ν := by positivity
    rw [h1, sub_self, norm_zero] at h2
    linarith
  have step := circle_stage_step b1' b2' b3' hF hM hK₀ hP₀ hV hσ hτ hi hρ hρ1 hr hw hws hlam l1 l2 l3
    l4 hε hC e0 e1 c1 c2 c3
  have base : CircleStage F F' R ρ τ (2 * (C * ε)) ε (6 * ν + 71) K₀ N₀ 0 (K₀, N₀) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [pow_zero, mul_one, add_halves]
    · exact hK₀
    · exact hP₀.inv
    · intro z _; simp
    · intro z _; simp
    · intro z hz; simpa using e0 z hz
    · intro z hz; simpa using e1 z hz
  let s : ∀ n, {K : (ℂ → E) × (ℂ → W →L[ℂ] E) //
      CircleStage F F' R ρ τ (2 * (C * ε)) ε (6 * ν + 71) K₀ N₀ n K} := fun n =>
    Nat.rec ⟨(K₀, N₀), base⟩ (fun n K => ⟨(step n K.1 K.2).choose, (step n K.1 K.2).choose_spec.1⟩) n
  have hs : ∀ n, ∀ z ∈ strip (ρ / 2), dist ((s n).1.1 z) ((s (n + 1)).1.1 z) ≤ C * ε * (1 / 2) ^ n :=
    fun n => (step n (s n).1 (s n).2).choose_spec.2
  exact circle_limit hF hρ hr (by positivity) (by linarith) hV (fun n => (s n).1.1)
    (fun n => (s n).1.2) (fun n => (s n).2) hs

end Geomnum
