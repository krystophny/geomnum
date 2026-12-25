/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.ReversibleFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Newton step for invariant circles of reversible maps

In the notation of `ReversibleFrame` write `G = [[1 + e₁, λ], [e₂, 1 + D]]` in the blocks of `ℂ × W`
and `u'(θ) = u(-θ - τ)`. With `(a, w)` the error in the frame, `|(a, w)| = O(ε)` and `|D| ≤ d`:

  `w' = -w + O(ε² + ε d)`,  `a' = a - λ' w + O(ε²)`,  `λ' = λ + O(ε + d)`,  `D' = -D + O(ε + d²)`.

So the normal error `w` and the defect `D` have zero mean up to second order, and the cohomological
equations for a correction of the curve (`newton_curve`) and of the frame (`newton_frame`) can be
solved. All bounds are powers of one number `T ≥ 1/δ`, `δ` the loss in the width of the strip.
-/

open Set Filter Topology Complex

namespace Geomnum

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- `λ`. -/
noncomputable def twist (F' : E → E →L[ℂ] E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) :
    W →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ W).comp ((transfer F' τ K N z).comp (ContinuousLinearMap.inr ℂ ℂ W))

/-- `D`. -/
noncomputable def frameDefect (F' : E → E →L[ℂ] E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) :
    W →L[ℂ] W :=
  (ContinuousLinearMap.snd ℂ ℂ W).comp ((transfer F' τ K N z).comp (ContinuousLinearMap.inr ℂ ℂ W)) -
    ContinuousLinearMap.id ℂ W

/-- `(e₁, e₂)`. -/
noncomputable def tangentError (F' : E → E →L[ℂ] E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) :
    ℂ × W := transfer F' τ K N z (1, 0) - (1, 0)

/-- Block form of the transfer matrix. -/
theorem transfer_blocks (F' : E → E →L[ℂ] E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ)
    (v : ℂ × W) : transfer F' τ K N z v =
      (v.1 + v.1 * (tangentError F' τ K N z).1 + twist F' τ K N z v.2,
        v.2 + v.1 • (tangentError F' τ K N z).2 + frameDefect F' τ K N z v.2) := by
  have h : v = v.1 • ((1, 0) : ℂ × W) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul]
  ext
  · simp only [tangentError, twist, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply]
    ring
  · simp only [tangentError, frameDefect, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_zero, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.id_apply]
    abel

/-- Hypotheses of one step. -/
structure StepData [StarAddMonoid E] [StarAddMonoid W] (V : Set E) (F : E → E) (F' : E → E →L[ℂ] E)
    (R : E →L[ℂ] E) (M ρ τ r T ε d : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) : Prop where
  map : RevMap V F F' R M
  M0 : 0 ≤ M
  MT : M ≤ T
  T4 : 4 ≤ T
  circ : Circle ρ R K N
  fb : FrameBound ρ T K N
  ball : ∀ z ∈ strip ρ, Metric.closedBall (K z) r ⊆ V
  ε0 : 0 ≤ ε
  εr : ε ≤ r
  err : ∀ z ∈ strip ρ, ‖circleError F τ K z‖ ≤ ε
  d0 : 0 ≤ d
  d1 : d ≤ 1
  dle : ∀ z ∈ strip ρ, ‖frameDefect F' τ K N z‖ ≤ d

/-- Sums of two powers. -/
theorem pow_add_pow_le {T : ℝ} (hT : 4 ≤ T) {a b n : ℕ} (ha : a < n) (hb : b < n) :
    T ^ a + T ^ b ≤ T ^ n := by
  have h1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha' : T ^ a ≤ T ^ m := pow_le_pow_right₀ h1 (by omega)
  have hb' : T ^ b ≤ T ^ m := pow_le_pow_right₀ h1 (by omega)
  rw [pow_succ]
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ T) m]

namespace StepData

variable [StarAddMonoid E] [StarAddMonoid W] {V : Set E} {F : E → E} {F' : E → E →L[ℂ] E}
  {R : E →L[ℂ] E} {M ρ τ r T ε d δ : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}

section Basic

variable (h : StepData V F F' R M ρ τ r T ε d K N)

include h

theorem T1 : 1 ≤ T := by linarith [h.T4]
theorem T0 : 0 ≤ T := by linarith [h.T4]
theorem r0 : 0 ≤ r := h.ε0.trans h.εr
theorem mem {z : ℂ} (hz : z ∈ strip ρ) : K z ∈ V := h.ball z hz (Metric.mem_closedBall_self h.r0)

theorem frameError_le {z : ℂ} (hz : z ∈ strip ρ) : ‖frameError F τ K N z‖ ≤ T * ε :=
  (ContinuousLinearMap.le_of_opNorm_le _ (h.fb.le_inv _ (shift_mem hz τ)) _).trans
    (mul_le_mul_of_nonneg_left (h.err z hz) h.T0)

theorem transfer_le {z : ℂ} (hz : z ∈ strip ρ) : ‖transfer F' τ K N z‖ ≤ T ^ 3 := by
  have := h.T0
  calc _ ≤ T * (T * T) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        gcongr
        · exact h.fb.le_inv _ (shift_mem hz τ)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            gcongr
            · exact (h.map.bound _ (h.mem hz)).trans h.MT
            · exact h.fb.le _ hz))
    _ = _ := by ring

theorem twist_le {z : ℂ} (hz : z ∈ strip ρ) : ‖twist F' τ K N z‖ ≤ T ^ 3 := by
  have := h.T0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := (transfer F' τ K N z).le_of_opNorm_le (h.transfer_le hz) (0, w)
  have h2 : ‖((0, w) : ℂ × W)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2] at h1
  exact (norm_fst_le _).trans h1

theorem frameError_blocks_le {z : ℂ} (hz : z ∈ strip ρ) :
    ‖(frameError F τ K N z).1‖ ≤ T * ε ∧ ‖(frameError F τ K N z).2‖ ≤ T * ε :=
  ⟨(norm_fst_le _).trans (h.frameError_le hz), (norm_snd_le _).trans (h.frameError_le hz)⟩

end Basic

section Holomorphic

variable [CompleteSpace E] (h : StepData V F F' R M ρ τ r T ε d K N)

include h

omit [CompleteSpace E] in
theorem per_error : Per ρ (circleError F τ K) := by
  have hd : DifferentiableOn ℂ (fun z => F (K z)) (strip ρ) := fun z hz =>
    ((h.map.deriv _ (h.mem hz)).comp_hasDerivAt z
      (h.circ.perK.hasDerivAt hz)).differentiableAt.differentiableWithinAt
  exact (Per.mk hd fun z hz => by rw [h.circ.perK.per z hz]).sub (h.circ.perK.shift τ)

omit [CompleteSpace E] in
/-- `DF(K) K' = K'⁺ + E'`. -/
theorem push_tangent {z : ℂ} (hz : z ∈ strip ρ) :
    F' (K z) (deriv K z) = deriv K (z + τ) + deriv (circleError F τ K) z := by
  have h1 := (h.map.deriv _ (h.mem hz)).comp_hasDerivAt z (h.circ.perK.hasDerivAt hz)
  have h2 := (h.circ.perK.hasDerivAt (shift_mem hz τ)).comp_add_const z (τ : ℂ)
  have h3 := h1.sub h2
  have h4 : deriv (circleError F τ K) z = _ := h3.deriv
  rw [h4]; abel

theorem tangentError_eq {z : ℂ} (hz : z ∈ strip ρ) :
    tangentError F' τ K N z = (frame K N (z + τ)).inverse (deriv (circleError F τ K) z) := by
  have h1 : frame K N z (1, 0) = deriv K z := by simp
  have h2 : (frame K N (z + τ)).inverse (deriv K (z + τ)) = (1, 0) := by
    have := (h.fb.inv _ (shift_mem hz τ)).inverse_apply_self ((1, 0) : ℂ × W)
    simpa using this
  show (frame K N (z + τ)).inverse (F' (K z) (frame K N z (1, 0))) - (1, 0) = _
  rw [h1, h.push_tangent hz, map_add, h2, add_sub_cancel_left]

theorem tangentError_le (hδ : 0 < δ) (hT : 1 / δ ≤ T) {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    ‖tangentError F' τ K N z‖ ≤ T ^ 2 * ε := by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have h1 := h.per_error.norm_deriv_le hδ h.err z hz
  rw [h.tangentError_eq hz1]
  have := h.T0
  have := h.ε0
  calc _ ≤ T * (ε / δ) := (ContinuousLinearMap.le_of_opNorm_le _
        (h.fb.le_inv _ (shift_mem hz1 τ)) _).trans (by gcongr)
    _ = T * (1 / δ) * ε := by ring
    _ ≤ T * T * ε := by gcongr
    _ = _ := by ring

/-- `w' = -w + O(ε² + ε d)`. -/
theorem reflect_normal (hδ : 0 < δ) (hT : 1 / δ ≤ T) {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    ‖(frameError F τ K N (-z - τ)).2 + (frameError F τ K N z).2‖ ≤ T ^ 4 * ε ^ 2 + T * ε * d := by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have hz' := reflect_mem hz τ
  have hz1' := reflect_mem hz1 τ
  have h1 := (norm_snd_le _).trans (frame_error_reflect h.map h.MT h.M0 h.circ h.fb h.ball h.εr h.err hz1)
  rw [transfer_blocks] at h1
  obtain ⟨a1, a2⟩ := h.frameError_blocks_le hz1
  have b1 := (norm_snd_le _).trans (h.tangentError_le hδ hT hz')
  have b2 := (frameDefect F' τ K N (-z - τ)).le_of_opNorm_le (h.dle _ hz1') (frameError F τ K N z).2
  simp only [Prod.snd_add, flip_fst, flip_snd] at h1
  set A := (frameError F τ K N (-z - τ)).2
  set a := (frameError F τ K N z).1
  set w := (frameError F τ K N z).2
  set e := (tangentError F' τ K N (-z - τ)).2
  set Dw := frameDefect F' τ K N (-z - τ) w
  have hT0 := h.T0
  have hε := h.ε0
  have hd := h.d0
  have e1 : A + w = (A + (w + -a • e + Dw)) + (a • e - Dw) := by
    rw [neg_smul]; abel
  have c1 : ‖a • e‖ ≤ T * ε * (T ^ 2 * ε) := by rw [norm_smul]; gcongr
  have c2 : ‖Dw‖ ≤ d * (T * ε) := b2.trans (by gcongr)
  have p := pow_add_pow_le h.T4 (show 2 < 4 by norm_num) (show 3 < 4 by norm_num)
  rw [e1]
  calc _ ≤ T ^ 2 * ε ^ 2 + (T * ε * (T ^ 2 * ε) + d * (T * ε)) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans (add_le_add c1 c2)))
    _ = (T ^ 2 + T ^ 3) * ε ^ 2 + T * ε * d := by ring
    _ ≤ _ := by gcongr

/-- `a' = a - λ' w + O(ε²)`. -/
theorem reflect_tangent (hδ : 0 < δ) (hT : 1 / δ ≤ T) {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    ‖(frameError F τ K N (-z - τ)).1 - ((frameError F τ K N z).1 -
      twist F' τ K N (-z - τ) (frameError F τ K N z).2)‖ ≤ T ^ 4 * ε ^ 2 := by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have hz' := reflect_mem hz τ
  have h1 := (norm_fst_le _).trans (frame_error_reflect h.map h.MT h.M0 h.circ h.fb h.ball h.εr h.err hz1)
  rw [transfer_blocks] at h1
  obtain ⟨a1, a2⟩ := h.frameError_blocks_le hz1
  have b1 := (norm_fst_le _).trans (h.tangentError_le hδ hT hz')
  simp only [Prod.fst_add, flip_fst, flip_snd] at h1
  set A := (frameError F τ K N (-z - τ)).1
  set a := (frameError F τ K N z).1
  set l := twist F' τ K N (-z - τ) (frameError F τ K N z).2
  set e := (tangentError F' τ K N (-z - τ)).1
  have hT0 := h.T0
  have hε := h.ε0
  have e1 : A - (a - l) = (A + (-a + -a * e + l)) + a * e := by ring
  have c1 : ‖a * e‖ ≤ T * ε * (T ^ 2 * ε) := by rw [norm_mul]; gcongr
  have p := pow_add_pow_le h.T4 (show 2 < 4 by norm_num) (show 3 < 4 by norm_num)
  rw [e1]
  calc _ ≤ T ^ 2 * ε ^ 2 + T * ε * (T ^ 2 * ε) := (norm_add_le _ _).trans (add_le_add h1 c1)
    _ = (T ^ 2 + T ^ 3) * ε ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- `λ' = λ + O(ε + d)`. -/
theorem reflect_twist (hδ : 0 < δ) (hT : 1 / δ ≤ T) {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    ‖twist F' τ K N (-z - τ) - twist F' τ K N z‖ ≤ T ^ 6 * ε + T ^ 3 * d := by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have hz' := reflect_mem hz τ
  have hz1' := reflect_mem hz1 τ
  have hT0 := h.T0
  have hε := h.ε0
  have hd := h.d0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := (norm_fst_le _).trans
    (transfer_reflect h.map h.MT h.M0 h.circ h.fb h.ball h.εr h.err hz1 ((0, w) : ℂ × W))
  have h2 : ‖((0, w) : ℂ × W)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2, transfer_blocks, transfer_blocks F' τ K N z] at h1
  have b1 := (norm_fst_le _).trans (h.tangentError_le hδ hT hz')
  have b2 := (frameDefect F' τ K N z).le_of_opNorm_le (h.dle _ hz1) w
  have b3 := (twist F' τ K N z).le_of_opNorm_le (h.twist_le hz1) w
  have b4 := (twist F' τ K N (-z - τ)).le_of_opNorm_le (h.twist_le hz1') (frameDefect F' τ K N z w)
  simp only [Prod.fst_sub, flip_fst, flip_snd, zero_mul, zero_add, zero_smul, add_zero, neg_zero,
    sub_zero, map_add] at h1
  rw [sub_apply]
  set l := twist F' τ K N z w
  set l' := twist F' τ K N (-z - τ) w
  set lD := twist F' τ K N (-z - τ) (frameDefect F' τ K N z w)
  set e := (tangentError F' τ K N (-z - τ)).1
  have e1 : l' - l = (-l + -l * e + (l' + lD)) + (l * e - lD) := by ring
  have c1 : ‖l * e‖ ≤ T ^ 3 * ‖w‖ * (T ^ 2 * ε) := by rw [norm_mul]; gcongr
  have c2 : ‖lD‖ ≤ T ^ 3 * (d * ‖w‖) := b4.trans (by gcongr)
  have p := pow_add_pow_le h.T4 (show 4 < 6 by norm_num) (show 5 < 6 by norm_num)
  rw [e1]
  calc _ ≤ T ^ 4 * ε * ‖w‖ + (T ^ 3 * ‖w‖ * (T ^ 2 * ε) + T ^ 3 * (d * ‖w‖)) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans (add_le_add c1 c2)))
    _ = ((T ^ 4 + T ^ 5) * ε + T ^ 3 * d) * ‖w‖ := by ring
    _ ≤ _ := by gcongr

/-- `D' = -D + O(ε + d²)`. -/
theorem reflect_defect (hδ : 0 < δ) (hT : 1 / δ ≤ T) {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    ‖frameDefect F' τ K N (-z - τ) + frameDefect F' τ K N z‖ ≤ T ^ 6 * ε + d ^ 2 := by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have hz' := reflect_mem hz τ
  have hz1' := reflect_mem hz1 τ
  have hT0 := h.T0
  have hε := h.ε0
  have hd := h.d0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := (norm_snd_le _).trans
    (transfer_reflect h.map h.MT h.M0 h.circ h.fb h.ball h.εr h.err hz1 ((0, w) : ℂ × W))
  have h2 : ‖((0, w) : ℂ × W)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2, transfer_blocks, transfer_blocks F' τ K N z] at h1
  have b1 := (norm_snd_le _).trans (h.tangentError_le hδ hT hz')
  have b2 := (frameDefect F' τ K N z).le_of_opNorm_le (h.dle _ hz1) w
  have b3 := (twist F' τ K N z).le_of_opNorm_le (h.twist_le hz1) w
  have b4 := (frameDefect F' τ K N (-z - τ)).le_of_opNorm_le (h.dle _ hz1') (frameDefect F' τ K N z w)
  simp only [Prod.snd_sub, flip_fst, flip_snd, zero_mul, zero_add, zero_smul, add_zero,
    map_add] at h1
  rw [add_apply]
  set l := twist F' τ K N z w
  set D := frameDefect F' τ K N z w
  set D' := frameDefect F' τ K N (-z - τ) w
  set DD := frameDefect F' τ K N (-z - τ) (frameDefect F' τ K N z w)
  set e := (tangentError F' τ K N (-z - τ)).2
  have e1 : D' + D = (w + D + -l • e + (D' + DD) - w) + (l • e - DD) := by rw [neg_smul]; abel
  have c1 : ‖l • e‖ ≤ T ^ 3 * ‖w‖ * (T ^ 2 * ε) := by rw [norm_smul]; gcongr
  have c2 : ‖DD‖ ≤ d * (d * ‖w‖) := b4.trans (by gcongr)
  have p := pow_add_pow_le h.T4 (show 4 < 6 by norm_num) (show 5 < 6 by norm_num)
  rw [e1]
  calc _ ≤ T ^ 4 * ε * ‖w‖ + (T ^ 3 * ‖w‖ * (T ^ 2 * ε) + d * (d * ‖w‖)) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans (add_le_add c1 c2)))
    _ = ((T ^ 4 + T ^ 5) * ε + d ^ 2) * ‖w‖ := by ring
    _ ≤ _ := by gcongr

end Holomorphic

end StepData

end Geomnum
