/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.StripVector
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Frames along a circle of a reversible map

`F` is a holomorphic map with `F ∘ R ∘ F = R` for a linear involution `R` (`RevMap`). A circle
`K : S_ρ → E` with `R K(θ) = K(-θ)` carries the frame `P(θ)(a, w) = a K'(θ) + N(θ) w`,
`R P(θ) = P(-θ) J`, `J(a, w) = (-a, w)`. With `E(θ) = F(K(θ)) - K(θ + τ)` and
`G(θ) = P(θ + τ)⁻¹ DF(K(θ)) P(θ)`:

* `frame_error_reflect`: `P(-θ)⁻¹ E(-θ - τ) = -G(-θ - τ) J P(θ + τ)⁻¹ E(θ) + O(|E|²)`,
* `transfer_reflect`: `G(-θ - τ) J G(θ) = J + O(|E|)`.

They replace the conservation of area in the Newton iteration for invariant circles.
The proof is written out in `docs/reversible-circles.md`.
-/

open Set Filter Topology Complex

namespace Geomnum

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-! ### Perturbation of an inverse -/

theorem isInvertible_of_near {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A B : X →L[ℂ] Y} (hA : A.IsInvertible) {m d : ℝ}
    (hm : ‖A.inverse‖ ≤ m) (hd : ‖B - A‖ ≤ d) (hmd : m * d ≤ 1 / 2) :
    B.IsInvertible ∧ ‖B.inverse‖ ≤ 2 * m ∧ ‖B.inverse - A.inverse‖ ≤ 2 * m ^ 2 * d := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  obtain ⟨u, hu⟩ : ∃ u : X →L[ℂ] X, u = A.inverse.comp (B - A) := ⟨_, rfl⟩
  have hua : ∀ x, u x = A.inverse (B x - A x) := fun x => by rw [hu]; rfl
  have hun : ‖u‖ ≤ 1 / 2 := by
    rw [hu]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hm hd (norm_nonneg _) hm0).trans hmd)
  have hBu : ∀ x, B x = A (x + u x) := fun x => by
    have : A (A.inverse (B x - A x)) = B x - A x := hA.self_apply_inverse _
    rw [map_add, hua, this]; abel
  have hU : IsUnit (1 + u) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -u) (by rw [norm_neg]; linarith)
    simpa using this
  obtain ⟨U, hUe⟩ := hU
  obtain ⟨a, ha⟩ := hA
  have hBi : B.IsInvertible := by
    refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ X U).trans a, ?_⟩
    ext x
    rw [hBu, ← ha]
    show a ((U : X →L[ℂ] X) x) = a (x + u x)
    rw [hUe]; rfl
  have hA : A.IsInvertible := ⟨a, ha⟩
  have key : ∀ y, B.inverse y + u (B.inverse y) = A.inverse y := fun y => by
    have h1 : B (B.inverse y) = y := hBi.self_apply_inverse y
    rw [hBu] at h1
    have h2 := congrArg A.inverse h1
    have h3 : A.inverse (A (B.inverse y + u (B.inverse y))) = _ := hA.inverse_apply_self _
    exact h3.symm.trans h2
  have hn : ‖B.inverse‖ ≤ 2 * m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h1 : ‖B.inverse y‖ ≤ m * ‖y‖ + 1 / 2 * ‖B.inverse y‖ := by
      have e : B.inverse y = A.inverse y - u (B.inverse y) := by rw [← key y]; abel
      calc ‖B.inverse y‖ = ‖A.inverse y - u (B.inverse y)‖ := congrArg _ e
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (A.inverse.le_of_opNorm_le hm y)
          (u.le_of_opNorm_le hun _))
    linarith
  refine ⟨hBi, hn, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  have h1 : (B.inverse - A.inverse) y = -(A.inverse ((B - A) (B.inverse y))) := by
    have h2 : A.inverse ((B - A) (B.inverse y)) = u (B.inverse y) := (hua _).symm
    rw [h2, sub_apply, ← key y]; abel
  rw [h1, norm_neg]
  calc _ ≤ m * (d * (2 * m * ‖y‖)) :=
        (A.inverse.le_of_opNorm_le hm _).trans (by
          gcongr
          exact ((B - A).le_of_opNorm_le hd _).trans (by gcongr; exact B.inverse.le_of_opNorm_le hn y))
    _ = _ := by ring

/-! ### Reversible maps and symmetric circles -/

section Flip

omit [NormedSpace ℂ W]

/-- `J(a, w) = (-a, w)`. -/
def flip {W : Type*} (v : ℂ × W) : ℂ × W := (-v.1, v.2)

@[simp] theorem flip_fst {W : Type*} (v : ℂ × W) : (flip v).1 = -v.1 := rfl
@[simp] theorem flip_snd {W : Type*} (v : ℂ × W) : (flip v).2 = v.2 := rfl

theorem norm_flip (v : ℂ × W) : ‖flip v‖ = ‖v‖ := by simp [flip, Prod.norm_def]

end Flip

/-- Holomorphic reversible maps on an open set `V`. -/
structure RevMap [StarAddMonoid E] (V : Set E) (F : E → E) (F' : E → E →L[ℂ] E) (R : E →L[ℂ] E)
    (M : ℝ) : Prop where
  isOpen : IsOpen V
  deriv : ∀ z ∈ V, HasFDerivAt F (F' z) z
  diff : DifferentiableOn ℂ F' V
  bound : ∀ z ∈ V, ‖F' z‖ ≤ M
  lip : ∀ z ∈ V, ∀ w ∈ V, ‖F' z - F' w‖ ≤ M * ‖z - w‖
  rev : ∀ z ∈ V, R (F z) ∈ V → F (R (F z)) = R z
  invol : ∀ v, R (R v) = v
  norm_R : ‖R‖ ≤ 1
  real : ∀ z ∈ V, star z = z → star (F z) = F z ∧ ∀ v, star (F' z v) = F' z (star v)
  real_R : ∀ v, star (R v) = R (star v)

/-- Symmetric real circles with a normal frame. -/
structure Circle [StarAddMonoid E] [StarAddMonoid W] (ρ : ℝ) (R : E →L[ℂ] E) (K : ℂ → E)
    (N : ℂ → W →L[ℂ] E) : Prop where
  perK : Per ρ K
  perN : Per ρ N
  symK : ∀ z ∈ strip ρ, R (K z) = K (-z)
  symN : ∀ z ∈ strip ρ, ∀ w, R (N z w) = N (-z) w
  realK : ∀ x : ℝ, star (K x) = K x
  realN : ∀ (x : ℝ) w, star (N x w) = N x (star w)

/-- `P(θ)(a, w) = a K'(θ) + N(θ) w`. -/
noncomputable def frame (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) : ℂ × W →L[ℂ] E :=
  ((ContinuousLinearMap.fst ℂ ℂ W).smulRight (deriv K z)) + (N z).comp (ContinuousLinearMap.snd ℂ ℂ W)

@[simp] theorem frame_apply (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) (v : ℂ × W) :
    frame K N z v = v.1 • deriv K z + N z v.2 := rfl

/-- `G(θ) = P(θ + τ)⁻¹ DF(K(θ)) P(θ)`. -/
noncomputable def transfer (F' : E → E →L[ℂ] E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) :
    ℂ × W →L[ℂ] ℂ × W :=
  (frame K N (z + τ)).inverse.comp ((F' (K z)).comp (frame K N z))

/-- `F(K(θ)) - K(θ + τ)`. -/
def circleError (F : E → E) (τ : ℝ) (K : ℂ → E) (z : ℂ) : E := F (K z) - K (z + τ)

/-- The error in the frame. -/
noncomputable def frameError (F : E → E) (τ : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) (z : ℂ) : ℂ × W :=
  (frame K N (z + τ)).inverse (circleError F τ K z)

/-- The frame is invertible with bounds `T`. -/
structure FrameBound (ρ T : ℝ) (K : ℂ → E) (N : ℂ → W →L[ℂ] E) : Prop where
  inv : ∀ z ∈ strip ρ, (frame K N z).IsInvertible
  le : ∀ z ∈ strip ρ, ‖frame K N z‖ ≤ T
  le_inv : ∀ z ∈ strip ρ, ‖(frame K N z).inverse‖ ≤ T

theorem FrameBound.mono {ρ ρ' T : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E} (h : FrameBound ρ T K N)
    (hρ : ρ' ≤ ρ) : FrameBound ρ' T K N :=
  ⟨fun z hz => h.inv z (strip_mono hρ hz), fun z hz => h.le z (strip_mono hρ hz),
    fun z hz => h.le_inv z (strip_mono hρ hz)⟩

section

variable [StarAddMonoid E] [StarAddMonoid W] {V : Set E} {F : E → E} {F' : E → E →L[ℂ] E}
  {R : E →L[ℂ] E} {M ρ τ T ε r : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}

theorem Circle.mono (hK : Circle ρ R K N) {ρ' : ℝ} (h : ρ' ≤ ρ) : Circle ρ' R K N :=
  ⟨hK.perK.mono h, hK.perN.mono h, fun z hz => hK.symK z (strip_mono h hz),
    fun z hz => hK.symN z (strip_mono h hz), hK.realK, hK.realN⟩

/-- `R K'(θ) = -K'(-θ)`. -/
theorem Circle.sym_deriv (hK : Circle ρ R K N) {z : ℂ} (hz : z ∈ strip ρ) :
    R (deriv K z) = -deriv K (-z) := by
  have h1 := R.hasFDerivAt.comp_hasDerivAt z (hK.perK.hasDerivAt hz)
  have h2 : HasDerivAt (fun z => K (-z)) (-deriv K (-z)) z := by
    exact ((hK.perK.hasDerivAt (neg_mem_strip.2 hz)).scomp z (hasDerivAt_neg z)).congr_deriv (by simp)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_strip ρ).mem_nhds hz] with w hw using hK.symK w hw

/-- `R P(θ) = P(-θ) J`. -/
theorem Circle.sym_frame (hK : Circle ρ R K N) {z : ℂ} (hz : z ∈ strip ρ) (v : ℂ × W) :
    R (frame K N z v) = frame K N (-z) (flip v) := by
  rw [frame_apply, map_add, map_smul, hK.sym_deriv hz, hK.symN z hz]
  simp

theorem shift_mem {z : ℂ} (hz : z ∈ strip ρ) (τ : ℝ) : z + τ ∈ strip ρ := (add_ofReal_mem_strip τ).2 hz

theorem reflect_mem {z : ℂ} (hz : z ∈ strip ρ) (τ : ℝ) : -z - τ ∈ strip ρ := by
  have := shift_mem (neg_mem_strip.2 hz) (-τ)
  simpa [sub_eq_add_neg] using this

omit [StarAddMonoid E] [StarAddMonoid W] in
theorem frame_transfer (hP : FrameBound ρ T K N) {z : ℂ} (hz : z ∈ strip ρ) (v : ℂ × W) :
    frame K N (z + τ) (transfer F' τ K N z v) = F' (K z) (frame K N z v) :=
  (hP.inv _ (shift_mem hz τ)).self_apply_inverse _

omit [StarAddMonoid E] [StarAddMonoid W] in
theorem frame_frameError (hP : FrameBound ρ T K N) {z : ℂ} (hz : z ∈ strip ρ) :
    frame K N (z + τ) (frameError F τ K N z) = circleError F τ K z :=
  (hP.inv _ (shift_mem hz τ)).self_apply_inverse _

/-- Quadratic remainder of `F`. -/
theorem RevMap.taylor (hF : RevMap V F F' R M) (hM : 0 ≤ M) {z v : E} {r : ℝ}
    (hr : Metric.closedBall z r ⊆ V) (hv : ‖v‖ ≤ r) :
    ‖F (z + v) - F z - F' z v‖ ≤ M * ‖v‖ ^ 2 := by
  have hsub : Metric.closedBall z ‖v‖ ⊆ V := (Metric.closedBall_subset_closedBall hv).trans hr
  have hz : z ∈ V := hsub (Metric.mem_closedBall_self (norm_nonneg _))
  have := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℂ)
    (f := F) (f' := F') (φ := F' z) (C := M * ‖v‖) (x := z) (y := z + v)
    (fun w hw => (hF.deriv w (hsub hw)).hasFDerivWithinAt)
    (fun w hw => (hF.lip w (hsub hw) z hz).trans (by
      gcongr; rwa [← dist_eq_norm, ← Metric.mem_closedBall]))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
  simpa [sq, mul_assoc] using this

/-- `R F(K(θ)) = K(-θ - τ) + R E(θ)`. -/
theorem reflect_image (hK : Circle ρ R K N) {z : ℂ} (hz : z ∈ strip ρ) :
    R (F (K z)) = K (-z - τ) + R (circleError F τ K z) := by
  have h := hK.symK _ (shift_mem hz τ)
  rw [neg_add'] at h
  rw [circleError, map_sub, h]; abel

theorem RevMap.reflect_mem (hF : RevMap V F F' R M) (hK : Circle ρ R K N)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K z) r ⊆ V) {z : ℂ} (hz : z ∈ strip ρ)
    (hE : ‖circleError F τ K z‖ ≤ r) : R (F (K z)) ∈ V := by
  rw [reflect_image (τ := τ) hK hz]
  refine hV _ (Geomnum.reflect_mem hz τ) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact (R.le_of_opNorm_le hF.norm_R _).trans (by rwa [one_mul])

/-- `E(-θ - τ) = -DF(K(-θ - τ)) R E(θ) + O(E²)`. -/
theorem RevMap.error_reflect (hF : RevMap V F F' R M) (hM : 0 ≤ M) (hK : Circle ρ R K N)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K z) r ⊆ V) {z : ℂ} (hz : z ∈ strip ρ)
    (hE : ‖circleError F τ K z‖ ≤ r) :
    ‖circleError F τ K (-z - τ) + F' (K (-z - τ)) (R (circleError F τ K z))‖ ≤
      M * ‖circleError F τ K z‖ ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hE
  have hRE : ‖R (circleError F τ K z)‖ ≤ ‖circleError F τ K z‖ :=
    (R.le_of_opNorm_le hF.norm_R _).trans (by rw [one_mul])
  have h1 := hF.taylor hM (hV _ (Geomnum.reflect_mem hz τ)) (hRE.trans hE)
  have h2 := hF.rev _ (hV z hz (Metric.mem_closedBall_self hr0)) (hF.reflect_mem (τ := τ) hK hV hz hE)
  rw [reflect_image (τ := τ) hK hz, hK.symK z hz] at h2
  rw [h2] at h1
  have e : circleError F τ K (-z - τ) = F (K (-z - τ)) - K (-z) := by
    rw [circleError]; congr 2; ring
  rw [e, ← norm_neg]
  refine (le_of_eq (congrArg _ ?_)).trans (h1.trans (by gcongr))
  abel

/-- `DF(R F(z)) R DF(z) = R`. -/
theorem RevMap.deriv_rev (hF : RevMap V F F' R M) {z : E} (hz : z ∈ V) (hz' : R (F z) ∈ V) (v : E) :
    F' (R (F z)) (R (F' z v)) = R v := by
  have h1 : HasFDerivAt (fun w => F (R (F w))) ((F' (R (F z))).comp (R.comp (F' z))) z :=
    (hF.deriv _ hz').comp z (R.hasFDerivAt.comp z (hF.deriv z hz))
  have hc : ContinuousAt (fun w => R (F w)) z :=
    R.continuous.continuousAt.comp (hF.deriv z hz).continuousAt
  have h2 : (fun w => F (R (F w))) =ᶠ[𝓝 z] R := by
    filter_upwards [hF.isOpen.mem_nhds hz, hc.preimage_mem_nhds (hF.isOpen.mem_nhds hz')] with w h h'
      using hF.rev w h h'
  have h3 := h1.unique (R.hasFDerivAt.congr_of_eventuallyEq h2)
  exact congrArg (fun L : E →L[ℂ] E => L v) h3

/-- **Reflection of the error in the frame.** -/
theorem frame_error_reflect (hF : RevMap V F F' R M) (hMT : M ≤ T) (hM : 0 ≤ M)
    (hK : Circle ρ R K N) (hP : FrameBound ρ T K N)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K z) r ⊆ V) (hεr : ε ≤ r)
    (hE : ∀ z ∈ strip ρ, ‖circleError F τ K z‖ ≤ ε) {z : ℂ} (hz : z ∈ strip ρ) :
    ‖frameError F τ K N (-z - τ) + transfer F' τ K N (-z - τ) (flip (frameError F τ K N z))‖ ≤
      T ^ 2 * ε ^ 2 := by
  have hz' := Geomnum.reflect_mem hz τ
  have h1 := hF.error_reflect hM hK hV hz ((hE z hz).trans hεr)
  have e0 : -z - (τ : ℂ) + τ = -z := by ring
  have h2 : R (circleError F τ K z) = frame K N (-z - τ) (flip (frameError F τ K N z)) := by
    rw [← frame_frameError hP hz, hK.sym_frame (shift_mem hz τ), neg_add']
  have h3 : frameError F τ K N (-z - τ) + transfer F' τ K N (-z - τ) (flip (frameError F τ K N z)) =
      (frame K N (-z - τ + τ)).inverse (circleError F τ K (-z - τ) +
        F' (K (-z - τ)) (R (circleError F τ K z))) := by
    rw [map_add, h2]; rfl
  have hT : 0 ≤ T := hM.trans hMT
  have hεz := hE z hz
  rw [h3]
  calc _ ≤ T * (M * ‖circleError F τ K z‖ ^ 2) :=
        (ContinuousLinearMap.le_of_opNorm_le _ (hP.le_inv _ (shift_mem hz' τ)) _).trans (by gcongr)
    _ ≤ T * (T * ε ^ 2) := by gcongr
    _ = _ := by ring

/-- **Reflection of the transfer matrix.** -/
theorem transfer_reflect (hF : RevMap V F F' R M) (hMT : M ≤ T) (hM : 0 ≤ M)
    (hK : Circle ρ R K N) (hP : FrameBound ρ T K N)
    (hV : ∀ z ∈ strip ρ, Metric.closedBall (K z) r ⊆ V) (hεr : ε ≤ r)
    (hE : ∀ z ∈ strip ρ, ‖circleError F τ K z‖ ≤ ε) {z : ℂ} (hz : z ∈ strip ρ) (v : ℂ × W) :
    ‖transfer F' τ K N (-z - τ) (flip (transfer F' τ K N z v)) - flip v‖ ≤ T ^ 4 * ε * ‖v‖ := by
  have hz' := Geomnum.reflect_mem hz τ
  have hT : 0 ≤ T := hM.trans hMT
  have hr0 : 0 ≤ r := (norm_nonneg _).trans ((hE z hz).trans hεr)
  have hKV := hV z hz (Metric.mem_closedBall_self hr0)
  have hKV' := hV _ hz' (Metric.mem_closedBall_self hr0)
  have hRV := hF.reflect_mem (τ := τ) hK hV hz ((hE z hz).trans hεr)
  set u := F' (K z) (frame K N z v) with hu
  have h1 : frame K N (-z - τ) (flip (transfer F' τ K N z v)) = R u := by
    rw [hu, ← frame_transfer (τ := τ) hP hz, hK.sym_frame (shift_mem hz τ), neg_add']
  have h2 : F' (R (F (K z))) (R u) = frame K N (-z) (flip v) := by
    rw [hu, hF.deriv_rev hKV hRV, hK.sym_frame hz]
  have e0 : -z - (τ : ℂ) + τ = -z := by ring
  have h3 : transfer F' τ K N (-z - τ) (flip (transfer F' τ K N z v)) - flip v =
      (frame K N (-z)).inverse ((F' (K (-z - τ)) - F' (R (F (K z)))) (R u)) := by
    have hi := (hP.inv _ (neg_mem_strip.2 hz)).inverse_apply_self (flip v)
    rw [sub_apply, h2, map_sub, hi]
    show (frame K N (-z - τ + τ)).inverse (F' (K (-z - τ)) (frame K N (-z - τ) _)) - _ = _
    rw [h1, e0]
  have hun : ‖R u‖ ≤ M * (T * ‖v‖) := by
    refine (R.le_of_opNorm_le hF.norm_R _).trans ?_
    rw [one_mul]
    exact ((F' (K z)).le_of_opNorm_le (hF.bound _ hKV) _).trans (by
      gcongr; exact (frame K N z).le_of_opNorm_le (hP.le z hz) v)
  have hd : ‖F' (K (-z - τ)) - F' (R (F (K z)))‖ ≤ M * ε := by
    refine (hF.lip _ hKV' _ hRV).trans ?_
    gcongr
    rw [reflect_image (τ := τ) hK hz, sub_add_cancel_left, norm_neg]
    exact (R.le_of_opNorm_le hF.norm_R _).trans (by rw [one_mul]; exact hE z hz)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hE z hz)
  rw [h3]
  calc _ ≤ T * ((M * ε) * (M * (T * ‖v‖))) :=
        (ContinuousLinearMap.le_of_opNorm_le _ (hP.le_inv _ (neg_mem_strip.2 hz)) _).trans (by
          gcongr
          exact (ContinuousLinearMap.le_of_opNorm_le _ hd _).trans (by gcongr))
    _ ≤ T * ((T * ε) * (T * (T * ‖v‖))) := by gcongr
    _ = _ := by ring

end

end Geomnum
