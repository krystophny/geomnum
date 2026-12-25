/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.ReversibleStep

/-!
# Correction of the curve and of the frame

`newton_curve` solves `(a, w) + G ξ - ξ⁺ = O(ε²)` with `ξ(-θ) = J ξ(θ)`. The mean of `w` vanishes up to
`O(ε²)` by reversibility, and the mean of `a + λ ξ₂` by the choice of the mean of `ξ₂`, which needs
the twist `⟨λ⟩ w₀ ≠ 0`.
-/

open Set Filter Topology Complex

namespace Geomnum

/-! ### Real structure -/

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V] [NormedStarGroup V]
  [StarModule ℂ V]

/-- `star` as a real-linear map. -/
noncomputable def conjR (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V]
    [NormedStarGroup V] [StarModule ℂ V] : V →L[ℝ] V where
  toFun := star
  map_add' := star_add
  map_smul' c v := by simp
  cont := continuous_star

@[simp] theorem conjR_apply (v : V) : conjR V v = star v := rfl

theorem star_vmean [CompleteSpace V] {ρ : ℝ} {f : ℂ → V} (hf : Per ρ f) (hρ : 0 < ρ)
    (hr : ∀ x : ℝ, star (f x) = f x) : star (vmean f) = vmean f := by
  have h := vmean_clm hf hρ (conjR V)
  rw [conjR_apply] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun x _ => hr x

theorem star_deriv {ρ : ℝ} {f : ℂ → V} (hf : Per ρ f) (hρ : 0 < ρ) (hr : ∀ x : ℝ, star (f x) = f x)
    (x : ℝ) : star (deriv f x) = deriv f x := by
  have h1 : HasDerivAt (fun y : ℝ => f y) (deriv f x) x :=
    ((hf.hasDerivAt (ofReal_mem_strip hρ x)).scomp x Complex.ofRealCLM.hasDerivAt).congr_deriv
      (by simp)
  have h2 := (conjR V).hasFDerivAt.comp_hasDerivAt x h1
  exact h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall hr))

theorem solution_star [CompleteSpace V] {ρ τ : ℝ} {f g : ℂ → V} (hg : Per ρ g) (hρ : 0 < ρ)
    (hi : Irrational τ) (he : ∀ z ∈ strip ρ, g (z + τ) - g z = f z) (h0 : vmean g = 0)
    (hr : ∀ x : ℝ, star (f x) = f x) (x : ℝ) : star (g x) = g x := by
  have := solution_real hg hρ hi he h0 (conjR V - ContinuousLinearMap.id ℝ V)
    (fun x => by simp [hr x]) x
  exact sub_eq_zero.1 this

end Real

/-- The cohomological equation in `V` is solvable with the constant `L`. -/
def SolverBound (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (ν : ℕ) (L : ℝ) : Prop :=
  ∀ {ρ A σ τ : ℝ} {f : ℂ → V}, Per ρ f → 0 < ρ →
    (∀ z ∈ strip ρ, ‖f z‖ ≤ A) → vmean f = 0 → 0 < σ →
    (∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) →
    ∃ g, Per ρ g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = f z) ∧ vmean g = 0 ∧
      ∀ δ, 0 < δ → δ ≤ 1 → ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ L * A / (σ * δ ^ (ν + 1))

theorem SolverBound.exists (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ν : ℕ) : ∃ L ≥ 1, SolverBound V ν L := exists_vector_solution V ν

/-- The solution of the cohomological equation with a bound by powers of `T`. -/
theorem solve_pow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ν : ℕ} {L : ℝ}
    (hL : SolverBound V ν L)
    {ρ A σ τ T δ : ℝ} {f : ℂ → V} (hf : Per ρ f) (hρ : 0 < ρ) (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A)
    (h0 : vmean f = 0) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hT0 : 0 ≤ T) (hLT : L ≤ T)
    (hσT : 1 / σ ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : 1 / δ ≤ T) :
    ∃ g, Per ρ g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = f z) ∧ vmean g = 0 ∧
      ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ T ^ (ν + 3) * A := by
  obtain ⟨g, g1, g2, g3, g4⟩ := hL hf hρ hA h0 hσ hτ
  refine ⟨g, g1, g2, g3, fun z hz => (g4 δ hδ hδ1 z hz).trans ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (zero_mem_strip hρ))
  calc L * A / (σ * δ ^ (ν + 1)) = L * (1 / σ) * (1 / δ) ^ (ν + 1) * A := by
        rw [one_div_pow]; field_simp
    _ ≤ T * T * T ^ (ν + 1) * A := by gcongr
    _ = _ := by ring

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

section Per

variable {ρ : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}

theorem per_frame [CompleteSpace E] (hK : Per ρ K) (hN : Per ρ N) : Per ρ (frame K N) :=
  (hK.deriv.clm_comp (ContinuousLinearMap.smulRightL ℂ (ℂ × W) E (ContinuousLinearMap.fst ℂ ℂ W))).add
    (hN.clm_comp ((ContinuousLinearMap.compL ℂ (ℂ × W) W E).flip (ContinuousLinearMap.snd ℂ ℂ W)))

theorem per_inverse [CompleteSpace W] {T : ℝ} (hP : Per ρ (frame K N)) (hF : FrameBound ρ T K N) :
    Per ρ fun z => (frame K N z).inverse := by
  refine ⟨fun z hz => ?_, fun z hz => by rw [hP.per z hz]⟩
  have h1 := ((hF.inv z hz).contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
  exact h1.comp_differentiableWithinAt z (hP.diff z hz)

theorem Per.clm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {A : ℂ → X →L[ℂ] Y} {f : ℂ → X} (hA : Per ρ A) (hf : Per ρ f) :
    Per ρ fun z => A z (f z) :=
  ⟨hA.diff.clm_apply hf.diff, fun z hz => by rw [hA.per z hz, hf.per z hz]⟩

theorem Per.clm_clm {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {A : ℂ → Y →L[ℂ] Z}
    {B : ℂ → X →L[ℂ] Y} (hA : Per ρ A) (hB : Per ρ B) : Per ρ fun z => (A z).comp (B z) :=
  ⟨hA.diff.clm_comp hB.diff, fun z hz => by rw [hA.per z hz, hB.per z hz]⟩

theorem Per.prodMk {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {f : ℂ → X} {g : ℂ → Y} (hf : Per ρ f) (hg : Per ρ g) :
    Per ρ fun z => (f z, g z) :=
  ⟨hf.diff.prodMk hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

end Per

namespace StepData

variable [StarAddMonoid E] [StarAddMonoid W] {V : Set E} {F : E → E} {F' : E → E →L[ℂ] E}
  {R : E →L[ℂ] E} {M ρ τ r T ε d δ σ : ℝ} {K : ℂ → E} {N : ℂ → W →L[ℂ] E}

section

variable [CompleteSpace E] [CompleteSpace W] (h : StepData V F F' R M ρ τ r T ε d K N)

include h

omit [CompleteSpace W] in
theorem per_frame : Per ρ (frame K N) := Geomnum.per_frame h.circ.perK h.circ.perN

theorem per_inv_shift : Per ρ fun z => (frame K N (z + τ)).inverse :=
  (per_inverse h.per_frame h.fb).shift τ

theorem per_frameError : Per ρ (frameError F τ K N) := h.per_inv_shift.clm_apply h.per_error

omit [CompleteSpace E] [CompleteSpace W] in
theorem per_deriv : Per ρ fun z => F' (K z) :=
  ⟨h.map.diff.comp h.circ.perK.diff fun _ hz => h.mem hz, fun z hz => by rw [h.circ.perK.per z hz]⟩

theorem per_transfer : Per ρ (transfer F' τ K N) :=
  h.per_inv_shift.clm_clm (h.per_deriv.clm_clm h.per_frame)

theorem per_twist : Per ρ (twist F' τ K N) :=
  (Per.const (ContinuousLinearMap.fst ℂ ℂ W)).clm_clm (h.per_transfer.clm_clm (.const _))

theorem per_defect : Per ρ (frameDefect F' τ K N) :=
  ((Per.const (ContinuousLinearMap.snd ℂ ℂ W)).clm_clm (h.per_transfer.clm_clm (.const _))).sub (.const _)

end

section

variable [NormedStarGroup E] [StarModule ℂ E] [StarModule ℂ W]
  (h : StepData V F F' R M ρ τ r T ε d K N)

include h

omit [StarModule ℂ W] in
theorem star_frame (hρ : 0 < ρ) (x : ℝ) (v : ℂ × W) :
    star (frame K N x v) = frame K N x (star v) := by
  simp only [frame_apply, star_add, star_smul, star_deriv h.circ.perK hρ h.circ.realK, h.circ.realN,
    Prod.fst_star, Prod.snd_star]

omit [StarModule ℂ W] in
theorem star_inverse (hρ : 0 < ρ) (x : ℝ) (u : E) :
    star ((frame K N x).inverse u) = (frame K N x).inverse (star u) := by
  have hi := h.fb.inv x (ofReal_mem_strip hρ x)
  have h1 := h.star_frame hρ x ((frame K N x).inverse u)
  have h2 : frame K N x ((frame K N x).inverse u) = u := hi.self_apply_inverse u
  rw [h2] at h1
  rw [h1]
  exact (hi.inverse_apply_self _).symm

omit [NormedStarGroup E] [StarModule ℂ E] [StarModule ℂ W] in
theorem star_error (hρ : 0 < ρ) (x : ℝ) : star (circleError F τ K x) = circleError F τ K x := by
  have h1 := h.circ.realK (x + τ)
  push_cast at h1
  rw [circleError, star_sub, (h.map.real _ (h.mem (ofReal_mem_strip hρ x)) (h.circ.realK x)).1, h1]

omit [StarModule ℂ W] in
theorem star_frameError (hρ : 0 < ρ) (x : ℝ) : star (frameError F τ K N x) = frameError F τ K N x := by
  have h1 := h.star_inverse hρ (x + τ) (circleError F τ K x)
  push_cast at h1
  rw [frameError, h1, h.star_error hρ]

omit [StarModule ℂ W] in
theorem star_transfer (hρ : 0 < ρ) (x : ℝ) (v : ℂ × W) :
    star (transfer F' τ K N x v) = transfer F' τ K N x (star v) := by
  have h1 := h.star_inverse hρ (x + τ) (F' (K x) (frame K N x v))
  push_cast at h1
  show star ((frame K N (x + τ)).inverse (F' (K x) (frame K N x v))) =
    (frame K N (x + τ)).inverse (F' (K x) (frame K N x (star v)))
  rw [h1, (h.map.real _ (h.mem (ofReal_mem_strip hρ x)) (h.circ.realK x)).2, h.star_frame hρ]

omit [StarModule ℂ W] in
theorem star_twist (hρ : 0 < ρ) (x : ℝ) (w : W) :
    star (twist F' τ K N x w) = twist F' τ K N x (star w) := by
  have h1 := congrArg Prod.fst (h.star_transfer hρ x (0, w))
  have h2 : star ((0, w) : ℂ × W) = (0, star w) := by ext <;> simp
  rw [h2] at h1
  exact h1

omit [StarModule ℂ W] in
theorem star_defect (hρ : 0 < ρ) (x : ℝ) (w : W) :
    star (frameDefect F' τ K N x w) = frameDefect F' τ K N x (star w) := by
  have h1 := congrArg Prod.snd (h.star_transfer hρ x (0, w))
  have h2 : star ((0, w) : ℂ × W) = (0, star w) := by ext <;> simp
  rw [h2] at h1
  show star ((transfer F' τ K N x (0, w)).2 - w) = (transfer F' τ K N x (0, star w)).2 - star w
  rw [star_sub, ← h1]; rfl

end

omit [StarAddMonoid E] [StarAddMonoid W] in
theorem _root_.Geomnum.norm_half_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {u v : X}
    {A : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ A) : ‖(1 / 2 : ℂ) • (u - v)‖ ≤ A := by
  rw [norm_smul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]; linarith [norm_sub_le u v]

/-- **Correction of the curve.** -/
theorem newton_curve [NormedStarGroup E] [StarModule ℂ E] [NormedStarGroup W] [StarModule ℂ W]
    [CompleteSpace E] [CompleteSpace W] {ν : ℕ} {L : ℝ} {w₀ : W}
    (hLc : SolverBound ℂ ν L)
    (hLW : SolverBound W ν L)
    (h : StepData V F F' R M ρ τ r T ε ε K N) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hi : Irrational τ)
    (hLT : L ≤ T) (hσT : 1 / σ ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : 1 / δ ≤ T) (hδρ : 2 * δ < ρ)
    (hw : ‖w₀‖ ≤ 1) (hws : star w₀ = w₀) (hlam : 1 ≤ T * ‖vmean (fun z => twist F' τ K N z w₀)‖) :
    ∃ ξ : ℂ → ℂ × W, Per (ρ - 2 * δ) ξ ∧ (∀ z ∈ strip (ρ - 2 * δ), ξ (-z) = flip (ξ z)) ∧
      (∀ x : ℝ, star (ξ x) = ξ x) ∧ (∀ z ∈ strip (ρ - 2 * δ), ‖ξ z‖ ≤ T ^ (2 * ν + 17) * ε) ∧
      ∀ z ∈ strip (ρ - 2 * δ), ‖frameError F τ K N z + transfer F' τ K N z (ξ z) - ξ (z + τ)‖ ≤
        T ^ (2 * ν + 20) * ε ^ 2 := by
  have hρ : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - δ := by linarith
  have hT0 := h.T0
  have hT1 := h.T1
  have hT4 := h.T4
  have hε := h.ε0
  have mono : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun hab => pow_le_pow_right₀ hT1 hab
  -- the error in the frame
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = fun z => (frameError F τ K N z).1 := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = fun z => (frameError F τ K N z).2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = twist F' τ K N := ⟨_, rfl⟩
  have pa : Per ρ a₁ := ha₁ ▸ h.per_frameError.clm_comp (ContinuousLinearMap.fst ℂ ℂ W)
  have pw : Per ρ w := hwd ▸ h.per_frameError.clm_comp (ContinuousLinearMap.snd ℂ ℂ W)
  have pl : Per ρ l := hl ▸ h.per_twist
  have ba : ∀ z ∈ strip ρ, ‖a₁ z‖ ≤ T * ε := fun z hz => ha₁ ▸ (h.frameError_blocks_le hz).1
  have bw : ∀ z ∈ strip ρ, ‖w z‖ ≤ T * ε := fun z hz => hwd ▸ (h.frameError_blocks_le hz).2
  have bl : ∀ z ∈ strip ρ, ‖l z‖ ≤ T ^ 3 := fun z hz => hl ▸ h.twist_le hz
  have sa : ∀ x : ℝ, star (a₁ x) = a₁ x := fun x => by
    rw [ha₁]; exact congrArg Prod.fst (h.star_frameError hρ x)
  have sw : ∀ x : ℝ, star (w x) = w x := fun x => by
    rw [hwd]; exact congrArg Prod.snd (h.star_frameError hρ x)
  have sl : ∀ (x : ℝ) v, star (l x v) = l x (star v) := fun x v => hl ▸ h.star_twist hρ x v
  have invol : ∀ z : ℂ, -(-z - τ) - τ = z := fun z => by ring
  have cast : ∀ x : ℝ, -(x : ℂ) - τ = ((-x - τ : ℝ) : ℂ) := fun x => by push_cast; ring
  -- the normal component
  obtain ⟨a, haD⟩ : ∃ a : ℂ → W, a = fun z => (1 / 2 : ℂ) • (w z - w (-z - τ)) := ⟨_, rfl⟩
  have pA : Per ρ a := haD ▸ (pw.sub (pw.reflect τ)).const_smul _
  have bA : ∀ z ∈ strip ρ, ‖a z‖ ≤ T * ε := fun z hz => haD ▸ norm_half_sub_le (bw z hz) (bw _ (reflect_mem hz τ))
  have mA : vmean a = 0 := by
    have h1 := (pw.sub (pw.reflect τ)).mean_sub (g := fun _ => 0) (.const _) hρ
    have h2 : vmean (fun z => w z - w (-z - τ)) = 0 := by
      rw [pw.mean_sub (pw.reflect τ) hρ, pw.mean_reflect hρ, sub_self]
    have h3 := vmean_clm (pw.sub (pw.reflect τ)) hρ
      ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ W |>.restrictScalars ℝ)
    rw [h2, map_zero] at h3
    rw [haD]; exact h3
  have sA : ∀ x : ℝ, star (a x) = a x := fun x => by
    rw [haD]
    simp only [cast, star_smul, star_sub, sw]
    congr 1; simp
  obtain ⟨g, g1, g2, g3, g4⟩ := solve_pow hLW pA hρ bA mA hσ hτ hT0 hLT hσT hδ hδ1 hδT
  have g4' : ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ T ^ (ν + 4) * ε := fun z hz =>
    (g4 z hz).trans (le_of_eq (by ring))
  have gs := solution_star g1 hρ hi g2 g3 sA
  have ge := solution_parity g1 hρ hi g2 g3 (s := 1) fun z _ => by
    rw [haD]; simp only [invol, one_smul]; rw [← smul_neg, neg_sub]
  -- its mean value
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, q = fun z => a₁ z + l z (g z) := ⟨_, rfl⟩
  have pq : Per ρ q := hq ▸ pa.add (pl.clm_apply g1)
  obtain ⟨m, hm⟩ : ∃ m, m = vmean (fun z => l z w₀) := ⟨_, rfl⟩
  have pm : Per ρ fun z => l z w₀ := pl.clm_apply (.const w₀)
  have hm1 : 1 ≤ T * ‖m‖ := by rw [hm, hl]; exact hlam
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, norm_zero, mul_zero] at hm1; linarith
  have sm : star m = m := hm ▸ star_vmean pm hρ fun x => by rw [sl, hws]
  have sq : star (vmean q) = vmean q := star_vmean pq hρ fun x => by
    rw [hq]; simp only [star_add, sa, sl, gs]
  obtain ⟨c, hc⟩ : ∃ c, c = -(vmean q / m) := ⟨_, rfl⟩
  have sc : star c = c := by
    have e1 : (starRingEnd ℂ) (vmean q) = vmean q := sq
    have e2 : (starRingEnd ℂ) m = m := sm
    rw [hc]; show (starRingEnd ℂ) _ = _
    rw [map_neg, map_div₀, e1, e2]
  have bq : ‖vmean q‖ ≤ T ^ (ν + 8) * ε := by
    refine norm_vmean_le fun x => ?_
    have hx := ofReal_mem_strip hρ1 x
    have hx' := ofReal_mem_strip hρ x
    have p := pow_add_pow_le hT4 (show 1 < ν + 8 by omega) (show ν + 7 < ν + 8 by omega)
    rw [hq]
    calc _ ≤ T * ε + T ^ 3 * (T ^ (ν + 4) * ε) := (norm_add_le _ _).trans (add_le_add (ba _ hx')
          (((l x).le_of_opNorm_le (bl _ hx') _).trans (by gcongr; exact g4' _ hx)))
      _ = (T ^ 1 + T ^ (ν + 7)) * ε := by ring
      _ ≤ _ := by gcongr
  have bc : ‖c‖ ≤ T ^ (ν + 9) * ε := by
    rw [hc, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 hm0)]
    calc _ ≤ T ^ (ν + 8) * ε * 1 := by rw [mul_one]; exact bq
      _ ≤ T ^ (ν + 8) * ε * (T * ‖m‖) := by gcongr
      _ = _ := by ring
  obtain ⟨y, hy⟩ : ∃ y : ℂ → W, y = fun z => g z + c • w₀ := ⟨_, rfl⟩
  have py : Per ρ y := hy ▸ g1.add (.const _)
  have yeq : ∀ z ∈ strip ρ, y (z + τ) = y z + a z := fun z hz => by
    rw [hy, ← g2 z hz]; simp only; abel
  have yev : ∀ z ∈ strip ρ, y (-z) = y z := fun z hz => by rw [hy]; simp only [ge z hz, one_smul]
  have ys : ∀ x : ℝ, star (y x) = y x := fun x => by rw [hy]; simp only [star_add, star_smul, gs, sc, hws]
  have hyb : ∀ z ∈ strip (ρ - δ), ‖y z‖ ≤ T ^ (ν + 10) * ε := fun z hz => by
    have p := pow_add_pow_le hT4 (show ν + 4 < ν + 10 by omega) (show ν + 9 < ν + 10 by omega)
    rw [hy]
    calc _ ≤ T ^ (ν + 4) * ε + T ^ (ν + 9) * ε * 1 := (norm_add_le _ _).trans
          (add_le_add (g4' z hz) (by rw [norm_smul]; gcongr))
      _ = (T ^ (ν + 4) + T ^ (ν + 9)) * ε := by ring
      _ ≤ _ := by gcongr
  -- the tangential component
  obtain ⟨s, hs⟩ : ∃ s : ℂ → ℂ, s = fun z => a₁ z + l z (y z) := ⟨_, rfl⟩
  have ps : Per ρ s := hs ▸ pa.add (pl.clm_apply py)
  have ms : vmean s = 0 := by
    have e1 : s = fun z => q z + c * l z w₀ := by
      rw [hs, hq, hy]; funext z; simp only [map_add, map_smul, smul_eq_mul]; ring
    have e2 : vmean (fun z => c * l z w₀) = c * m := by
      have := vmean_clm pm hρ ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
      rw [hm]; simpa using this
    have e3 : vmean (fun z => q z + c * l z w₀) = vmean q + vmean (fun z => c * l z w₀) :=
      pq.mean_add (pm.const_smul c) hρ
    rw [e1, e3, e2, hc]; field_simp; ring
  have ss : ∀ x : ℝ, star (s x) = s x := fun x => by rw [hs]; simp only [star_add, sa, sl, ys]
  have bs : ∀ z ∈ strip (ρ - δ), ‖s z‖ ≤ T ^ (ν + 14) * ε := fun z hz => by
    have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
    have p := pow_add_pow_le hT4 (show 1 < ν + 14 by omega) (show ν + 13 < ν + 14 by omega)
    rw [hs]
    calc _ ≤ T * ε + T ^ 3 * (T ^ (ν + 10) * ε) := (norm_add_le _ _).trans (add_le_add (ba _ hz1)
          (((l z).le_of_opNorm_le (bl _ hz1) _).trans (by gcongr; exact hyb _ hz)))
      _ = (T ^ 1 + T ^ (ν + 13)) * ε := by ring
      _ ≤ _ := by gcongr
  obtain ⟨b, hb⟩ : ∃ b : ℂ → ℂ, b = fun z => (1 / 2 : ℂ) • (s z - -s (-z - τ)) := ⟨_, rfl⟩
  have pnr : Per ρ fun z => -s (-z - τ) := by
    have := (ps.reflect τ).const_smul (-1)
    simpa using this
  have pb : Per ρ b := hb ▸ (ps.sub pnr).const_smul _
  have mb : vmean b = 0 := by
    have h2 : vmean (fun z => s z - -s (-z - τ)) = 0 := by
      have h4 := ps.mean_add (ps.reflect τ) hρ
      rw [ps.mean_reflect hρ, ms, add_zero] at h4
      simpa using h4
    have h3 := vmean_clm (ps.sub pnr) hρ
      ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ |>.restrictScalars ℝ)
    rw [h2, map_zero] at h3
    rw [hb]; exact h3
  have bb : ∀ z ∈ strip (ρ - δ), ‖b z‖ ≤ T ^ (ν + 14) * ε := fun z hz =>
    hb ▸ norm_half_sub_le (bs z hz) ((norm_neg _).trans_le (bs _ (reflect_mem hz τ)))
  have sb : ∀ x : ℝ, star (b x) = b x := fun x => by
    rw [hb]
    simp only [cast, star_smul, star_sub, star_neg, ss]
    congr 1; simp
  have hsub1 : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  obtain ⟨x₁, k1, k2, k3, k4⟩ := solve_pow hLc (pb.mono (by linarith : ρ - δ ≤ ρ)) hρ1 bb mb hσ hτ hT0
    hLT hσT hδ hδ1 hδT
  have e2δ : ρ - δ - δ = ρ - 2 * δ := by ring
  rw [e2δ] at k4
  have ks := solution_star k1 hρ1 hi k2 k3 sb
  have ko := solution_parity k1 hρ1 hi k2 k3 (s := -1) fun z _ => by
    rw [hb]; simp only [invol]; rw [neg_one_smul, neg_neg]; congr 1; ring
  have hsub2 : strip (ρ - 2 * δ) ⊆ strip (ρ - δ) := strip_mono (by linarith)
  have xb : ∀ z ∈ strip (ρ - 2 * δ), ‖x₁ z‖ ≤ T ^ (2 * ν + 17) * ε := fun z hz =>
    (k4 z hz).trans (le_of_eq (by ring))
  refine ⟨fun z => (x₁ z, y z), (k1.mono (by linarith)).prodMk (py.mono (by linarith)),
    fun z hz => ?_, fun x => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show (x₁ (-z), y (-z)) = flip (x₁ z, y z)
    rw [ko z (hsub2 hz), yev z (hsub1 (hsub2 hz))]
    simp [flip]
  · exact Prod.ext (ks x) (ys x)
  · refine norm_prod_le_iff.2 ⟨xb z hz, (hyb z (hsub2 hz)).trans
      (mul_le_mul_of_nonneg_right (mono (by omega)) hε)⟩
  · have hz1 := hsub2 hz
    have hz0 := hsub1 hz1
    have hz0' := reflect_mem hz0 τ
    have hz1' := reflect_mem hz1 τ
    have t1 := h.reflect_normal hδ hδT hz1
    have t2 := h.reflect_tangent hδ hδT hz1
    have t3 := h.reflect_twist hδ hδT hz1
    have t4 := h.tangentError_le hδ hδT hz1
    have t5 := (frameDefect F' τ K N z).le_of_opNorm_le (h.dle z hz0) (y z)
    rw [← hl] at t2 t3
    have ha1 : ∀ z, (frameError F τ K N z).1 = a₁ z := fun z => by rw [ha₁]
    have hw1 : ∀ z, (frameError F τ K N z).2 = w z := fun z => by rw [hwd]
    rw [hw1, hw1] at t1
    rw [ha1, ha1, hw1] at t2
    -- `a - w`
    have d1 : ‖a z - w z‖ ≤ T ^ 5 * ε ^ 2 := by
      have e : a z - w z = -((1 / 2 : ℂ) • (w (-z - τ) + w z)) := by
        rw [haD]; module
      have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [e, norm_neg, norm_smul, hn]
      have p := pow_add_pow_le hT4 (show 4 < 5 by norm_num) (show 1 < 5 by norm_num)
      calc _ ≤ 1 / 2 * (T ^ 4 * ε ^ 2 + T * ε * ε) := by gcongr
        _ ≤ 1 * (T ^ 4 * ε ^ 2 + T * ε * ε) := by gcongr; norm_num
        _ = (T ^ 4 + T ^ 1) * ε ^ 2 := by ring
        _ ≤ _ := by gcongr
    -- `s' - s`
    have d2 : ‖s (-z - τ) - s z‖ ≤ T ^ (ν + 18) * ε ^ 2 := by
      have e0 : y (-z - τ) = y z + a z := by
        rw [← yeq z hz0, ← yev _ (shift_mem hz0 τ), neg_add']
      have e : s (-z - τ) - s z = (a₁ (-z - τ) - (a₁ z - l (-z - τ) (w z))) +
          (l (-z - τ) (a z - w z) + (l (-z - τ) - l z) (y z)) := by
        rw [hs]; simp only [e0, map_add, map_sub, sub_apply]; ring
      have u1 : ‖l (-z - τ) (a z - w z)‖ ≤ T ^ 3 * (T ^ 5 * ε ^ 2) :=
        ((l _).le_of_opNorm_le (bl _ hz0') _).trans (by gcongr)
      have u2 : ‖(l (-z - τ) - l z) (y z)‖ ≤ (T ^ 6 * ε + T ^ 3 * ε) * (T ^ (ν + 10) * ε) :=
        (ContinuousLinearMap.le_of_opNorm_le _ t3 _).trans (by gcongr; exact hyb z hz1)
      have p1 := pow_add_pow_le hT4 (show 6 < 7 by norm_num) (show 3 < 7 by norm_num)
      have p2 := pow_add_pow_le hT4 (show 4 < 9 by norm_num) (show 8 < 9 by norm_num)
      have p3 := pow_add_pow_le hT4 (show 9 < ν + 18 by omega) (show ν + 17 < ν + 18 by omega)
      rw [e]
      calc _ ≤ T ^ 4 * ε ^ 2 + (T ^ 3 * (T ^ 5 * ε ^ 2) +
            (T ^ 6 * ε + T ^ 3 * ε) * (T ^ (ν + 10) * ε)) :=
            (norm_add_le _ _).trans (add_le_add t2 ((norm_add_le _ _).trans (add_le_add u1 u2)))
        _ = ((T ^ 4 + T ^ 8) + (T ^ 6 + T ^ 3) * T ^ (ν + 10)) * ε ^ 2 := by ring
        _ ≤ (T ^ 9 + T ^ 7 * T ^ (ν + 10)) * ε ^ 2 := by gcongr
        _ = (T ^ 9 + T ^ (ν + 17)) * ε ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hx := xb z hz
    have hxe : ‖x₁ z‖ * (T ^ 2 * ε) ≤ T ^ (2 * ν + 19) * ε ^ 2 := by
      calc _ ≤ T ^ (2 * ν + 17) * ε * (T ^ 2 * ε) := by gcongr
        _ = _ := by ring
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have e : (frameError F τ K N z + transfer F' τ K N z (x₁ z, y z) - (x₁ (z + τ), y (z + τ))).1 =
          x₁ z * (tangentError F' τ K N z).1 - (1 / 2 : ℂ) * (s (-z - τ) - s z) := by
        have e1 := k2 z hz1
        rw [transfer_blocks, ← hl]
        simp only [Prod.fst_sub, Prod.fst_add, ha1]
        have e2 : s z = a₁ z + l z (y z) := by rw [hs]
        rw [sub_eq_iff_eq_add'.1 e1, hb]
        simp only [smul_eq_mul]
        linear_combination -e2
      have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have p := pow_add_pow_le hT4 (show 2 * ν + 19 < 2 * ν + 20 by omega)
        (show ν + 18 < 2 * ν + 20 by omega)
      rw [e]
      calc _ ≤ T ^ (2 * ν + 19) * ε ^ 2 + 1 * (T ^ (ν + 18) * ε ^ 2) := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans t4) (norm_nonneg _)).trans hxe
            · rw [norm_mul, hn]
              exact mul_le_mul (by norm_num) d2 (norm_nonneg _) zero_le_one
        _ = (T ^ (2 * ν + 19) + T ^ (ν + 18)) * ε ^ 2 := by ring
        _ ≤ _ := by gcongr
    · have e : (frameError F τ K N z + transfer F' τ K N z (x₁ z, y z) - (x₁ (z + τ), y (z + τ))).2 =
          x₁ z • (tangentError F' τ K N z).2 + (frameDefect F' τ K N z (y z) - (a z - w z)) := by
        rw [transfer_blocks]
        simp only [Prod.snd_sub, Prod.snd_add, hw1, yeq z hz0]
        abel
      have p1 := pow_add_pow_le hT4 (show ν + 10 < ν + 11 by omega) (show 5 < ν + 11 by omega)
      have p2 := pow_add_pow_le hT4 (show 2 * ν + 19 < 2 * ν + 20 by omega)
        (show ν + 11 < 2 * ν + 20 by omega)
      rw [e]
      calc _ ≤ T ^ (2 * ν + 19) * ε ^ 2 + (ε * (T ^ (ν + 10) * ε) + T ^ 5 * ε ^ 2) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ d1)))
            · rw [norm_smul]
              exact (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans t4) (norm_nonneg _)).trans hxe
            · exact t5.trans (by gcongr; exact hyb z hz1)
        _ = (T ^ (2 * ν + 19) + (T ^ (ν + 10) + T ^ 5)) * ε ^ 2 := by ring
        _ ≤ (T ^ (2 * ν + 19) + T ^ (ν + 11)) * ε ^ 2 := by gcongr
        _ ≤ _ := by gcongr

/-- **Correction of the frame.** `η⁺ - η` equals the odd part of the defect. -/
theorem newton_frame [NormedStarGroup E] [StarModule ℂ E] [NormedStarGroup W] [StarModule ℂ W]
    [CompleteSpace E] [CompleteSpace W] {ν : ℕ} {L : ℝ}
    (hL : SolverBound (W →L[ℂ] W) ν L)
    (h : StepData V F F' R M ρ τ r T ε d K N) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (hi : Irrational τ)
    (hLT : L ≤ T) (hσT : 1 / σ ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : 1 / δ ≤ T) (hδρ : δ < ρ) :
    ∃ η : ℂ → W →L[ℂ] W, Per ρ η ∧ (∀ z ∈ strip ρ, η (-z) = η z) ∧
      (∀ (x : ℝ) w, star (η x w) = η x (star w)) ∧
      (∀ z ∈ strip (ρ - δ), ‖η z‖ ≤ T ^ (ν + 3) * d) ∧
      ∀ z ∈ strip (ρ - δ), ∀ w, ‖w + η z w + frameDefect F' τ K N z (w + η z w) - w - η (z + τ) w‖ ≤
        (T ^ 6 * ε + d ^ 2 + T ^ (ν + 3) * d ^ 2) * ‖w‖ := by
  have hρ : 0 < ρ := by linarith
  have hT0 := h.T0
  have hε := h.ε0
  have hd := h.d0
  obtain ⟨D, hD⟩ : ∃ D, D = frameDefect F' τ K N := ⟨_, rfl⟩
  have pD : Per ρ D := hD ▸ h.per_defect
  have bD : ∀ z ∈ strip ρ, ‖D z‖ ≤ d := fun z hz => hD ▸ h.dle z hz
  have sD : ∀ (x : ℝ) v, star (D x v) = D x (star v) := fun x v => hD ▸ h.star_defect hρ x v
  have invol : ∀ z : ℂ, -(-z - τ) - τ = z := fun z => by ring
  have cast : ∀ x : ℝ, -(x : ℂ) - τ = ((-x - τ : ℝ) : ℂ) := fun x => by push_cast; ring
  obtain ⟨a, haD⟩ : ∃ a : ℂ → W →L[ℂ] W, a = fun z => (1 / 2 : ℂ) • (D z - D (-z - τ)) := ⟨_, rfl⟩
  have pA : Per ρ a := haD ▸ (pD.sub (pD.reflect τ)).const_smul _
  have bA : ∀ z ∈ strip ρ, ‖a z‖ ≤ d := fun z hz =>
    haD ▸ norm_half_sub_le (bD z hz) (bD _ (reflect_mem hz τ))
  have mA : vmean a = 0 := by
    have h2 : vmean (fun z => D z - D (-z - τ)) = 0 := by
      rw [pD.mean_sub (pD.reflect τ) hρ, pD.mean_reflect hρ, sub_self]
    have h3 := vmean_clm (pD.sub (pD.reflect τ)) hρ
      ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (W →L[ℂ] W) |>.restrictScalars ℝ)
    rw [h2, map_zero] at h3
    rw [haD]; exact h3
  have sA : ∀ (x : ℝ) v, star (a x v) = a x (star v) := fun x v => by
    rw [haD]
    simp only [cast, smul_apply, sub_apply, star_smul, star_sub, sD]
    congr 1; simp
  obtain ⟨η, g1, g2, g3, g4⟩ := solve_pow hL pA hρ bA mA hσ hτ hT0 hLT hσT hδ hδ1 hδT
  have ge := solution_parity g1 hρ hi g2 g3 (s := 1) fun z _ => by
    rw [haD]; simp only [invol, one_smul]; rw [← smul_neg, neg_sub]
  refine ⟨η, g1, fun z hz => by rw [ge z hz, one_smul], fun x w => ?_, g4, fun z hz w => ?_⟩
  · -- reality
    have ev : ∀ w : W, ∃ A : (W →L[ℂ] W) →L[ℝ] W, ∀ L, A L = L w := fun w =>
      ⟨(ContinuousLinearMap.apply ℂ W w).restrictScalars ℝ, fun _ => rfl⟩
    obtain ⟨A, hA⟩ := ev w
    obtain ⟨B, hB⟩ := ev (star w)
    have := solution_real g1 hρ hi g2 g3 ((conjR W).comp A - B) (fun x => by simp [hA, hB, sA]) x
    simpa [hA, hB, sub_eq_zero] using this
  · have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
    have t1 := h.reflect_defect hδ hδT hz
    rw [← hD] at t1 ⊢
    have e1 : η (z + τ) = η z + a z := by rw [← g2 z hz1]; abel
    have e : w + η z w + D z (w + η z w) - w - η (z + τ) w =
        ((1 / 2 : ℂ) • (D (-z - τ) + D z)) w + D z (η z w) := by
      rw [e1, haD]
      simp only [map_add, add_apply, smul_apply, sub_apply]
      module
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have u1 : ‖(1 / 2 : ℂ) • (D (-z - τ) + D z)‖ ≤ T ^ 6 * ε + d ^ 2 := by
      rw [norm_smul, hn]; nlinarith [norm_nonneg (D (-z - τ) + D z)]
    have u2 : ‖D z (η z w)‖ ≤ d * (T ^ (ν + 3) * d * ‖w‖) :=
      ((D z).le_of_opNorm_le (bD z hz1) _).trans (by
        gcongr; exact (η z).le_of_opNorm_le (g4 z hz) w)
    rw [e]
    calc _ ≤ (T ^ 6 * ε + d ^ 2) * ‖w‖ + d * (T ^ (ν + 3) * d * ‖w‖) :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ u1 w) u2)
      _ = _ := by ring

end StepData

end Geomnum
