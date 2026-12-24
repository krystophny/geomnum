/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.ComplexOrbit
import Geomnum.Numerics.MidpointInvariantCurve
import Geomnum.Numerics.MidpointOscillator

/-!
# Invariant curves of the implicit midpoint rule for real-analytic Hamiltonians

`H` is real-analytic on an open set of the `(q, p)` plane, periodic in `q` with period `e` or defined
with `e = 0`. `OrbitFamily` is a `C²` family of closed orbits `θ ↦ Y(θ, E)`, `θ ∈ ℝ/ℤ`, with the energy
`E` as parameter and the period `Θ(E)`.

`OrbitFamily.exists_invariant_curve`: if `Θ'(E) ≠ 0`, then for every step `0 < h < h₀` with
`|e^{2πikh/Θ(E)} - 1| ≥ h γ |k|^{-ν}`, `k ≠ 0`, the implicit midpoint rule has a closed invariant curve
`K` with `K(θ) ↦ K(θ + h/Θ(E))`, `|K - Y(·, E)| ≤ C h²` and `|H(K) - E| ≤ C h²`.

`exists_invariant_curve_of_monodromy`: the same near one closed orbit, without a family. The twist
condition is that the monodromy of the orbit is not the identity. `OrbitFamily.monodromy` derives it from
`Θ'(E) ≠ 0`. The curves are real-analytic.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Geomnum

variable {H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {e : ℝ}

/-- The Hamiltonian field of a holomorphic function. -/
noncomputable def complexField (G : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (fderiv ℂ G z (0, 1), -fderiv ℂ G z (1, 0))

theorem hasFDerivAt_ofReal₂ (y : ℝ × ℝ) : HasFDerivAt ofReal₂
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).hasFDerivAt

theorem complexField_ofReal₂ {G : ℂ × ℂ → ℂ} {y : ℝ × ℝ} (hG : DifferentiableAt ℂ G (ofReal₂ y))
    (hH : DifferentiableAt ℝ H y) (he : G ∘ ofReal₂ =ᶠ[𝓝 y] fun y => (H y : ℂ)) :
    complexField G (ofReal₂ y) = ofReal₂ (canonicalField H y) := by
  have h1 := (hG.hasFDerivAt.restrictScalars ℝ).comp y (hasFDerivAt_ofReal₂ y)
  have h2 : HasFDerivAt (fun y => (H y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ H y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hH.hasFDerivAt
  have h3 := (h2.congr_of_eventuallyEq he).unique h1
  have a1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (0, 1)) h3
  have a2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.ofReal_zero, Complex.ofReal_one] at a1 a2
  simp only [complexField, canonicalField, ofReal₂, Complex.ofReal_neg, a1, a2]

/-- **Tube about a closed curve.** The holomorphic extension of the Hamiltonian field is bounded with
its derivatives on a tube about a closed curve. -/
theorem exists_hamTube (hU : IsOpen U) (hH : AnalyticOnNhd ℝ H U)
    (hUe : ∀ y, y + (e, 0) ∈ U ↔ y ∈ U) (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) {x : ℝ → ℝ × ℝ}
    (hx : Continuous x) (hxU : ∀ t, x t ∈ U) (hxe : ∀ t, x (t + 1) = x t + (e, 0)) :
    ∃ (W : Set (ℂ × ℂ)) (G : ℂ × ℂ → ℂ) (R B : ℝ), 0 < R ∧ 1 ≤ B ∧
      HamTube W G (complexField G) (fderiv ℂ (complexField G)) e B ∧
      (∀ t, ball (ofReal₂ (x t)) (2 * R) ⊆ W) ∧
      (∀ y ∈ U, complexField G (ofReal₂ y) = ofReal₂ (canonicalField H y)) ∧
      (∀ y, ofReal₂ y ∈ W → y ∈ U) ∧ ∀ y ∈ U, G (ofReal₂ y) = H y := by
  obtain ⟨W, G, hWo, hG, hUW, hre, hper⟩ := exists_global_extension hU hH hUe hHe
  have hfr : ∀ y ∈ U, complexField G (ofReal₂ y) = ofReal₂ (canonicalField H y) := fun y hy =>
    complexField_ofReal₂ (hG _ (hUW y hy).1).differentiableAt (hH y hy).differentiableAt (hUW y hy).2
  obtain ⟨f, hfd⟩ : ∃ f, f = complexField G := ⟨_, rfl⟩
  rw [← hfd] at hfr
  have hf : AnalyticOnNhd ℂ f W := fun z hz => by
    have h1 := hG.fderiv z hz
    rw [hfd]
    exact ((((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp h1)).prod
      (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp h1).neg
  have hGper : ∀ z ∈ W, fderiv ℂ G (z + ((e : ℂ), 0)) = fderiv ℂ G z := fun z hz => by
    have h1 : HasFDerivAt (fun w => G (w + ((e : ℂ), 0))) (fderiv ℂ G (z + ((e : ℂ), 0))) z := by
      simpa using! HasFDerivAt.comp z (hG _ ((hper z).1.2 hz)).differentiableAt.hasFDerivAt
        ((hasFDerivAt_id z).add_const ((e : ℂ), 0))
    exact h1.unique ((hG z hz).differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [hWo.mem_nhds hz] with w hw using (hper w).2 hw))
  have hfper : ∀ z ∈ W, f (z + ((e : ℂ), 0)) = f z := fun z hz => by
    rw [hfd]; simp only [complexField, hGper z hz]
  have hf'per : ∀ z ∈ W, fderiv ℂ f (z + ((e : ℂ), 0)) = fderiv ℂ f z := fun z hz => by
    have h1 : HasFDerivAt (fun w => f (w + ((e : ℂ), 0))) (fderiv ℂ f (z + ((e : ℂ), 0))) z := by
      simpa using! HasFDerivAt.comp z (hf _ ((hper z).1.2 hz)).differentiableAt.hasFDerivAt
        ((hasFDerivAt_id z).add_const ((e : ℂ), 0))
    exact h1.unique ((hf z hz).differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [hWo.mem_nhds hz] with w hw using hfper w hw))
  have hf''per : ∀ z ∈ W, fderiv ℂ (fderiv ℂ f) (z + ((e : ℂ), 0)) = fderiv ℂ (fderiv ℂ f) z :=
    fun z hz => by
      have h1 : HasFDerivAt (fun w => fderiv ℂ f (w + ((e : ℂ), 0)))
          (fderiv ℂ (fderiv ℂ f) (z + ((e : ℂ), 0))) z := by
        simpa using! HasFDerivAt.comp z (hf.fderiv _ ((hper z).1.2 hz)).differentiableAt.hasFDerivAt
          ((hasFDerivAt_id z).add_const ((e : ℂ), 0))
      exact h1.unique ((hf.fderiv z hz).differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
        filter_upwards [hWo.mem_nhds hz] with w hw using hf'per w hw))
  -- compact neighbourhood of one period
  have hxc : Continuous fun t => ofReal₂ (x t) := by unfold ofReal₂; fun_prop
  have hKc : IsCompact ((fun t => ofReal₂ (x t)) '' Icc 0 1) := isCompact_Icc.image hxc
  obtain ⟨R₁, hR₁, hsub⟩ := hKc.exists_cthickening_subset_open hWo (by
    rintro _ ⟨t, -, rfl⟩; exact (hUW _ (hxU t)).1)
  have hcc := hKc.cthickening (r := R₁)
  obtain ⟨b₁, hb₁⟩ := hcc.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨b₂, hb₂⟩ := hcc.exists_bound_of_continuousOn (hf.fderiv.continuousOn.mono hsub)
  obtain ⟨b₃, hb₃⟩ := hcc.exists_bound_of_continuousOn (hf.fderiv.fderiv.continuousOn.mono hsub)
  obtain ⟨b, hb1, m1, m2, m3⟩ : ∃ b : ℝ, 1 ≤ b ∧ b₁ ≤ b ∧ b₂ ≤ b ∧ b₃ ≤ b :=
    ⟨1 + |b₁| + |b₂| + |b₃|, by linarith [abs_nonneg b₁, abs_nonneg b₂, abs_nonneg b₃],
      by linarith [le_abs_self b₁, abs_nonneg b₂, abs_nonneg b₃],
      by linarith [abs_nonneg b₁, le_abs_self b₂, abs_nonneg b₃],
      by linarith [abs_nonneg b₁, abs_nonneg b₂, le_abs_self b₃]⟩
  have hxs : ∀ t, ofReal₂ (x (t + 1)) = ofReal₂ (x t) + ((e : ℂ), 0) := fun t => by
    rw [hxe]; simp [ofReal₂]
  let Pr : ℝ → Prop := fun t => ∀ z ∈ closedBall (ofReal₂ (x t)) R₁, z ∈ W ∧ ‖f z‖ ≤ b ∧
    ‖fderiv ℂ f z‖ ≤ b ∧ ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ b
  have hPper : Function.Periodic Pr 1 := fun t => by
    refine propext ⟨fun h z hz => ?_, fun h z hz => ?_⟩
    · have h1 : z + ((e : ℂ), 0) ∈ closedBall (ofReal₂ (x (t + 1))) R₁ := by
        rw [hxs, mem_closedBall, dist_add_right]; exact hz
      obtain ⟨a0, a1, a2, a3⟩ := h _ h1
      have hzW := (hper z).1.1 a0
      rw [hfper z hzW] at a1
      rw [hf'per z hzW] at a2
      rw [hf''per z hzW] at a3
      exact ⟨hzW, a1, a2, a3⟩
    · obtain ⟨w, rfl⟩ : ∃ w, z = w + ((e : ℂ), 0) := ⟨z - ((e : ℂ), 0), by abel⟩
      rw [hxs, mem_closedBall, dist_add_right] at hz
      obtain ⟨a0, a1, a2, a3⟩ := h w hz
      exact ⟨(hper w).1.2 a0, by rwa [hfper w a0], by rwa [hf'per w a0], by rwa [hf''per w a0]⟩
  have hP : ∀ t, Pr t := fun t => by
    obtain ⟨t', ht', he'⟩ := hPper.exists_mem_Ico₀ one_pos t
    rw [he']
    intro z hz
    have hz' := closedBall_subset_cthickening (mem_image_of_mem (fun t => ofReal₂ (x t))
      (show t' ∈ Icc (0 : ℝ) 1 from ⟨ht'.1, ht'.2.le⟩)) R₁ hz
    exact ⟨hsub hz', (hb₁ z hz').trans m1, (hb₂ z hz').trans m2, (hb₃ z hz').trans m3⟩
  obtain ⟨R, hR⟩ : ∃ R, R = R₁ / 3 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = b + 2 * b / R := ⟨_, rfl⟩
  have hbB : b ≤ B := by rw [hB]; have : 0 ≤ 2 * b / R := by positivity
                         linarith
  obtain ⟨W', hW'⟩ : ∃ W' : Set (ℂ × ℂ), W' = ⋃ t, ball (ofReal₂ (x t)) (2 * R) := ⟨_, rfl⟩
  have hmem : ∀ z, z ∈ W' ↔ ∃ t, z ∈ ball (ofReal₂ (x t)) (2 * R) := fun z => by rw [hW', mem_iUnion]
  have hbig : ∀ t z, z ∈ ball (ofReal₂ (x t)) (2 * R) → z ∈ closedBall (ofReal₂ (x t)) R₁ :=
    fun t z hz => ball_subset_closedBall (ball_subset_ball (by linarith) hz)
  have hb' : ∀ z ∈ W', z ∈ W ∧ ‖f z‖ ≤ b ∧ ‖fderiv ℂ f z‖ ≤ b ∧ ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ b :=
    fun z hz => by
      obtain ⟨t, ht⟩ := (hmem z).1 hz
      exact hP t z (hbig t z ht)
  have lipg : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ × ℂ → E),
      (∀ t, ∀ z ∈ closedBall (ofReal₂ (x t)) R₁, DifferentiableAt ℂ g z ∧ ‖fderiv ℂ g z‖ ≤ b) →
      (∀ z ∈ W', ‖g z‖ ≤ b) → ∀ z ∈ W', ∀ w ∈ W', ‖g z - g w‖ ≤ B * ‖z - w‖ := by
    intro E _ _ g h1 h2 z hz w hw
    obtain ⟨t, ht⟩ := (hmem z).1 hz
    by_cases hzw : ‖z - w‖ < R
    · have hw' : w ∈ closedBall (ofReal₂ (x t)) R₁ := by
        rw [mem_closedBall]
        have a1 := dist_triangle w z (ofReal₂ (x t))
        rw [dist_comm w z, dist_eq_norm z w] at a1
        have a2 := mem_ball.1 ht
        linarith
      refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
        (fun y hy => (h1 t y hy).1) (fun y hy => (h1 t y hy).2) hw' (hbig t z ht)).trans ?_
      gcongr
    · have a1 : 1 ≤ ‖z - w‖ / R := by rw [le_div_iff₀ hR0]; linarith
      calc _ ≤ b + b := (norm_sub_le _ _).trans (add_le_add (h2 z hz) (h2 w hw))
        _ = 2 * b * 1 := by ring
        _ ≤ 2 * b * (‖z - w‖ / R) := by gcongr
        _ = 2 * b / R * ‖z - w‖ := by ring
        _ ≤ _ := by gcongr; rw [hB]; linarith
  suffices key : HamTube W' G f (fderiv ℂ f) e B from ⟨W', G, R, B, hR0, hb1.trans hbB, hfd ▸ key,
    fun t z hz => (hmem z).2 ⟨t, hz⟩, hfd ▸ hfr,
    fun y hy => by simpa [rePart, ofReal₂] using hre _ (hb' _ hy).1 (isReal_ofReal₂ y),
    fun y hy => (hUW y hy).2.eq_of_nhds⟩
  refine ⟨by rw [hW']; exact isOpen_iUnion fun _ => isOpen_ball,
    fun z hz => (hf z (hb' z hz).1).contDiffAt.contDiffWithinAt,
    fun z hz => (hf z (hb' z hz).1).differentiableAt.hasFDerivAt, fun z hz => ?_, fun z hz => ?_,
    fun z hz => hfper z (hb' z hz).1, fun z hz => (hper z).2 (hb' z hz).1, fun z hz rz => ?_,
    fun z hz => (hb' z hz).2.1.trans hbB, lipg f (fun t z hz => ⟨(hf z (hP t z hz).1).differentiableAt,
      (hP t z hz).2.2.1⟩) fun z hz => (hb' z hz).2.1, lipg (fderiv ℂ f) (fun t z hz =>
        ⟨(hf.fderiv z (hP t z hz).1).differentiableAt, (hP t z hz).2.2.2⟩) fun z hz => (hb' z hz).2.2.1⟩
  · refine (hG z (hb' z hz).1).differentiableAt.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    nth_rewrite 1 [this]
    rw [map_add, map_smul, map_smul, hfd]
    simp only [complexField, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  · obtain ⟨t, ht⟩ := (hmem z).1 hz
    refine (hmem _).2 ⟨t + 1, ?_⟩
    rw [hxs, mem_ball, dist_add_right]; exact ht
  · have h1 := hfr _ (hre z (hb' z hz).1 rz)
    rw [rePart] at h1
    rw [rz.eq_ofReal₂, h1]
    exact isReal_ofReal₂ _

/-- **Complexified orbit.** A closed real orbit extends to a holomorphic orbit on a strip. -/
theorem exists_complex_curve {W : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ × ℂ}
    {f' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ} {R B T : ℝ} (Tb : HamTube W G f f' e B) (hR : 0 < R) (hB : 1 ≤ B)
    (hT : 0 < T) {x v : ℝ → ℝ × ℝ} (hx : ∀ t, HasDerivAt x (T • v t) t)
    (hfv : ∀ t, f (ofReal₂ (x t)) = ofReal₂ (v t)) (hxe : ∀ t, x (t + 1) = x t + (e, 0))
    (hW : ∀ t, ball (ofReal₂ (x t)) (2 * R) ⊆ W) :
    ∃ ρ > 0, ∃ X Y : ℂ → ℂ, CurveOn ρ e X Y ∧ (∀ t : ℝ, (X t, Y t) = ofReal₂ (x t)) ∧
      (∀ z ∈ strip ρ, tangent X Y z = (T : ℂ) • f (X z, Y z)) ∧
      ∀ z ∈ strip ρ, closedBall (X z, Y z) (R / 2) ⊆ W := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ × ℂ → ℂ × ℂ, g = fun z => (T : ℂ) • f z := ⟨_, rfl⟩
  have nT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hB0 : 0 < T * B := by positivity
  have gb : ∀ z ∈ W, ‖g z‖ ≤ T * B := fun z hz => by
    rw [hg]; simp only [norm_smul, nT]; gcongr; exact Tb.bdd z hz
  have gl : ∀ z ∈ W, ∀ w ∈ W, ‖g z - g w‖ ≤ T * B * ‖z - w‖ := fun z hz w hw => by
    rw [hg]; simp only [← smul_sub, norm_smul, nT]
    rw [mul_assoc]; gcongr; exact Tb.lip z hz w hw
  have gd : ∀ z ∈ W, DifferentiableAt ℂ g z := fun z hz => by
    have := (Tb.deriv z hz).differentiableAt
    rw [hg]; fun_prop
  have hW1 : ∀ t, closedBall (ofReal₂ (x t)) R ⊆ W := fun t =>
    (closedBall_subset_ball (by linarith)).trans (hW t)
  have kW : ∀ t, ofReal₂ (x t) ∈ W := fun t => hW1 t (mem_closedBall_self hR.le)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min R (1 / 2) / (T * B) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδe : T * B * δ = min R (1 / 2) := by rw [hδ]; field_simp
  have loc := fun t : ℝ => exists_holomorphic_solution (f := g) (z₀ := ofReal₂ (x t)) (B := T * B) hR hδ0
    (fun z hz => gd z (hW1 t hz)) (fun z hz => gb z (hW1 t hz))
    (fun z hz w hw => gl z (hW1 t hz) w (hW1 t hw)) (hδe.trans_le (min_le_left _ _))
    (hδe.trans_le (min_le_right _ _)) (t : ℂ)
  choose K K0 hK using loc
  have hkd : ∀ s, HasDerivAt (fun s => ofReal₂ (x s)) (g (ofReal₂ (x s))) s := fun s => by
    have h1 := HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_ofReal₂ (x s)) (hx s)
    refine h1.congr_deriv ?_
    rw [hg]; simp only [hfv]
    ext <;> simp [ofReal₂]
  -- the local solutions agree with the real orbit
  have rb : ∀ (t s : ℝ), (s : ℂ) ∈ ball (t : ℂ) δ ↔ s ∈ Ioo (t - δ) (t + δ) := fun t s => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have Kr : ∀ (t s : ℝ), (s : ℂ) ∈ ball (t : ℂ) δ → K t s = ofReal₂ (x s) := fun t s hs => by
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => W)
      (K := ⟨T * B, hB0.le⟩) (f := fun s : ℝ => K t s) (g := fun s => ofReal₂ (x s))
      (a := t - δ) (b := t + δ) (t₀ := t) (fun _ _ => ?_) ⟨by linarith, by linarith⟩ (fun s hs => ?_)
      (fun s _ => ⟨hkd s, kW s⟩) (K0 t) ((rb t s).1 hs)
    · refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]; exact gl z hz w hw
    · obtain ⟨h1, h2⟩ := hK t s ((rb t s).2 hs)
      have h3 := HasDerivAt.scomp s h2 (Complex.ofRealCLM.hasDerivAt (x := s))
      exact ⟨h3.congr_deriv (by simp), hW1 t h1⟩
  have Kan : ∀ t, AnalyticOnNhd ℂ (K t) (ball (t : ℂ) δ) := fun t =>
    DifferentiableOn.analyticOnNhd (fun z hz => (hK t z hz).2.differentiableAt.differentiableWithinAt)
      isOpen_ball
  have reb : ∀ (t : ℝ) (z : ℂ), z ∈ ball (t : ℂ) δ → ((z.re : ℝ) : ℂ) ∈ ball (t : ℂ) δ := fun t z hz => by
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := Complex.abs_re_le_norm (z - t)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans_lt hz
  have Kg : ∀ (t t' : ℝ) (z : ℂ), z ∈ ball (t : ℂ) δ → z ∈ ball (t' : ℂ) δ → K t z = K t' z :=
    fun t t' z h1 h2 => eqOn_of_real (D := ball (t : ℂ) δ ∩ ball (t' : ℂ) δ)
      (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
      ((Kan t).mono inter_subset_left) ((Kan t').mono inter_subset_right) (t₀ := z.re)
      ⟨reb t z h1, reb t' z h2⟩ (fun s hs => (Kr t s hs.1).trans (Kr t' s hs.2).symm) ⟨h1, h2⟩
  have zre : ∀ z ∈ strip δ, z ∈ ball ((z.re : ℝ) : ℂ) δ := fun z hz => by
    rw [mem_ball, Complex.dist_eq]
    have : z - (z.re : ℂ) = z.im * Complex.I := by
      nth_rewrite 1 [← Complex.re_add_im z]; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ × ℂ, k = fun z => K z.re z := ⟨_, rfl⟩
  have kr : ∀ t : ℝ, k t = ofReal₂ (x t) := fun t => by
    rw [hk]; exact Kr _ t (by simpa using hδ0)
  have kd : ∀ z ∈ strip δ, HasDerivAt k (g (k z)) z := fun z hz => by
    have h1 := (hK z.re z (zre z hz)).2
    rw [hk]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_strip δ).mem_nhds hz, isOpen_ball.mem_nhds (zre z hz)] with w h2 h3
    exact Kg _ _ w (zre w h2) h3
  have hdk : DifferentiableOn ℂ k (strip δ) := fun z hz =>
    (kd z hz).differentiableAt.differentiableWithinAt
  have s1 : ∀ z, z ∈ strip δ → z + 1 ∈ strip δ := fun z hz => by
    simpa using (add_ofReal_mem_strip (ρ := δ) (z := z) 1).2 hz
  have kper : ∀ z ∈ strip δ, k (z + 1) = k z + ((e : ℂ), 0) := fun z hz => by
    refine eqOn_of_real (g₁ := fun z => k (z + 1)) (g₂ := fun z => k z + ((e : ℂ), 0)) (isOpen_strip δ)
      (convex_strip δ) (DifferentiableOn.analyticOnNhd (hdk.comp (by fun_prop) s1) (isOpen_strip δ))
      (DifferentiableOn.analyticOnNhd (hdk.add_const _) (isOpen_strip δ)) (t₀ := 0)
      (ofReal_mem_strip hδ0 0) (fun t _ => ?_) hz
    have h1 := kr (t + 1)
    push_cast at h1
    simp only [h1, kr, hxe]
    simp [ofReal₂]
  have kre : ∀ t : ℝ, IsReal (k t) := fun t => by rw [kr]; exact isReal_ofReal₂ _
  refine ⟨δ, hδ0, fun z => (k z).1, fun z => (k z).2, ⟨hdk.fst, fun z hz => by simp [kper z hz],
    ⟨hdk.snd, fun z hz => by simp [kper z hz]⟩, fun t => (kre t).1, fun t => (kre t).2⟩, kr,
    fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := kd z hz
    rw [hg] at h1
    have a1 : HasDerivAt (fun z => (k z).1) _ z :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h1
    have a2 : HasDerivAt (fun z => (k z).2) _ z :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h1
    exact Prod.ext a1.deriv a2.deriv
  · have h1 := (hK z.re z (zre z hz)).1
    rw [hk]
    refine (closedBall_subset_ball' ?_).trans (hW z.re)
    have := mem_closedBall.1 h1
    linarith

/-- The real part of a holomorphic function on a strip is real-analytic on the real axis. -/
theorem contDiff_re_of_strip {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip ρ)) :
    ContDiff ℝ ω fun θ : ℝ => (g θ).re := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  have h1 : ContDiffAt ℝ ω g θ := ((hg.analyticOnNhd (isOpen_strip ρ)) _
    (ofReal_mem_strip hρ θ)).contDiffAt.restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp θ
    (h1.comp θ Complex.ofRealCLM.contDiff.contDiffAt)

/-- Invariant curves near the closed orbit `θ ↦ x(θ)` of period `T`, from a periodic solution `w` of
`w' = T' f(x) + T Df(x) w` with `dH(w) = 1` and `T' ≠ 0`. -/
theorem exists_invariant_curve_of_variation (ν : ℕ) (hU : IsOpen U)
    (hH : AnalyticOnNhd ℝ H U) (hUe : ∀ y, y + (e, 0) ∈ U ↔ y ∈ U)
    (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ × ℝ}
    (hxd : ∀ θ, HasDerivAt x (T • canonicalField H (x θ)) θ) (hxU : ∀ θ, x θ ∈ U)
    (hxe : ∀ θ, x (θ + 1) = x θ + (e, 0)) {w : ℝ → ℝ × ℝ} {T' : ℝ} (hT' : T' ≠ 0)
    (w1 : ∀ θ, fderiv ℝ H (x θ) (w θ) = 1) (w2 : w 1 = w 0)
    (w3 : ∀ θ, HasDerivAt w (T' • canonicalField H (x θ) +
      T • fderiv ℝ (canonicalField H) (x θ) (w θ)) θ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h, 0 < h → h < h₀ →
      (∀ k : ℤ, k ≠ 0 → h * γ / |(k : ℝ)| ^ ν ≤ ‖harmonic k (h / T : ℝ) - 1‖) →
      ∃ K K' : ℝ → ℝ × ℝ, ContDiff ℝ ω K ∧ (∀ θ, K (θ + 1) = K θ + (e, 0)) ∧
        (∀ θ, HasDerivAt K (K' θ) θ) ∧
        (∀ θ, K' θ ≠ 0) ∧ (∀ θ, K θ ∈ U) ∧
        (∀ θ, IsMidpointStep (canonicalField H) h (K θ) (K (θ + h / T)) ∧
          (1 / 2 : ℝ) • (K θ + K (θ + h / T)) ∈ U) ∧
        (∀ θ, ‖K θ - x θ‖ ≤ C * h ^ 2) ∧ (∀ θ, ‖K' θ - T • canonicalField H (x θ)‖ ≤ C * h ^ 2) ∧
        ∀ θ, |H (K θ) - H (x θ)| ≤ C * h ^ 2 := by
  obtain ⟨W, G, R, B, hR, hB, Tb, hW, hfr, hWU, hGH⟩ := exists_hamTube hU hH hUe hHe
    (x := x) (continuous_iff_continuousAt.2 fun θ => (hxd θ).continuousAt) hxU hxe
  obtain ⟨ρ, hρ, X, Z, hK, hKr, horb, hKW⟩ := exists_complex_curve Tb hR hB hT hxd
    (fun θ => hfr _ (hxU θ)) hxe hW
  have hB0 : 0 < B := by linarith
  have kW : ∀ z ∈ strip ρ, (X z, Z z) ∈ W := fun z hz =>
    hKW z hz (mem_closedBall_self (by positivity))
  -- `dH(w) = 1` and the variational equation in complex form
  have hen : ∀ θ : ℝ, area (complexField G (X θ, Z θ)) (ofReal₂ (w θ)) = 1 := fun θ => by
    rw [hKr, hfr _ (hxU θ)]
    have h1 := w1 θ
    have h2 : w θ = (w θ).1 • ((1 : ℝ), (0 : ℝ)) + (w θ).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [h2, map_add, map_smul, map_smul] at h1
    simp only [area, canonicalField, ofReal₂, smul_eq_mul] at h1 ⊢
    push_cast
    have h3 : (((w θ).1 * fderiv ℝ H (x θ) (1, 0) + (w θ).2 * fderiv ℝ H (x θ) (0, 1) : ℝ) : ℂ)
      = 1 := by exact_mod_cast h1
    push_cast at h3
    linear_combination h3
  have hreg : ∀ θ : ℝ, complexField G (X θ, Z θ) ≠ 0 := fun θ h0 => by
    have := hen θ
    rw [h0] at this
    simp [area] at this
  obtain ⟨ρ₃, hρ₃, h3ρ, -, b, -, c, hc, n, -, δ, -, -, bd⟩ :=
    exists_orbit_bounds Tb hB0 hT hρ hK horb kW hreg
  have s3 : strip ρ₃ ⊆ strip ρ := strip_mono h3ρ
  have hvar : ∀ θ : ℝ, HasDerivAt (fun θ => ofReal₂ (w θ))
      ((T' : ℂ) • complexField G (X θ, Z θ) +
        (T : ℂ) • fderiv ℂ (complexField G) (X θ, Z θ) (ofReal₂ (w θ))) θ := fun θ => by
    have hy := hxU θ
    have hyW : ofReal₂ (x θ) ∈ W := by rw [← hKr]; exact kW _ (ofReal_mem_strip hρ θ)
    have h1 := ((Tb.deriv _ hyW).restrictScalars ℝ).comp (x θ) (hasFDerivAt_ofReal₂ (x θ))
    have hc := (hasFDerivAt_canonicalField ((hH _ hy).contDiffAt (n := 2))).differentiableAt.hasFDerivAt
    have h2 := (hasFDerivAt_ofReal₂ (canonicalField H (x θ))).comp (x θ) hc
    have h3 := (h2.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hy] with y hy using hfr y hy)).unique h1
    have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ × ℂ => L (w θ)) h3
    have h5 : ofReal₂ (fderiv ℝ (canonicalField H) (x θ) (w θ)) =
        fderiv ℂ (complexField G) (ofReal₂ (x θ)) (ofReal₂ (w θ)) := h4
    refine ((hasFDerivAt_ofReal₂ (w θ)).comp_hasDerivAt θ (w3 θ)).congr_deriv ?_
    rw [hKr, ← h5, hfr _ hy]
    ext <;> simp [ofReal₂]
  have htw := mean_twist Tb hT hρ₃ (hK.mono h3ρ) (fun z hz => horb z (s3 hz)) (fun z hz => kW z (s3 hz))
    (fun z hz => norm_pos_iff.1 (hc.trans_le (bd z hz).2.1)) hvar hen (by rw [w2])
  obtain ⟨h₀, hh₀, ρ', hρ', C, hC, main⟩ := exists_midpoint_invariant_curve ν Tb hB0 hT hρ
    (half_pos hR) hK horb hKW hreg (by
      rw [htw]
      have h1 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      have h2 : (T' : ℂ) ≠ 0 := by exact_mod_cast hT'
      exact div_ne_zero (neg_ne_zero.2 h2) (pow_ne_zero 3 h1)) hγ
  refine ⟨h₀, hh₀, C * (1 + 2 * B), by positivity, fun h hh hlt hdio => ?_⟩
  obtain ⟨X', Z', c1, c2, c3, c4, c5, c6⟩ := main h hh hlt hdio
  have hr : ∀ θ : ℝ, (X' θ, Z' θ) = ofReal₂ ((X' θ).re, (Z' θ).re) := fun θ =>
    (isReal_curve c1 θ).eq_ofReal₂
  have ht : ∀ θ : ℝ, tangent X' Z' θ = ofReal₂ ((deriv X' θ).re, (deriv Z' θ).re) := fun θ =>
    (isReal_tangent c1 hρ' θ).eq_ofReal₂
  have hm := ofReal_mem_strip hρ'
  have hKU : ∀ θ : ℝ, ((X' θ).re, (Z' θ).re) ∈ U := fun θ => by
    have h1 := (c6 _ (hm θ)).1
    rw [hr] at h1
    exact hWU _ h1
  have hCC : C * h ^ 2 ≤ C * (1 + 2 * B) * h ^ 2 := by
    gcongr; exact le_mul_of_one_le_right hC.le (by linarith)
  refine ⟨fun θ => ((X' θ).re, (Z' θ).re), fun θ => ((deriv X' θ).re, (deriv Z' θ).re),
    (contDiff_re_of_strip hρ' c1.diffX).prodMk (contDiff_re_of_strip hρ' c1.perY.diff), fun θ => ?_,
    fun θ => ?_, fun θ h0 => ?_, hKU, fun θ => ?_, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · have h1 := c1.perX _ (hm θ)
    have h2 := c1.perY.per _ (hm θ)
    push_cast
    rw [h1, h2]; simp
  · have h1 := (c1.diffX.differentiableAt ((isOpen_strip ρ').mem_nhds (hm θ))).hasDerivAt
    have h2 := c1.perY.hasDerivAt (hm θ)
    exact h1.real_of_complex.prodMk h2.real_of_complex
  · refine c5 _ (hm θ) ?_
    have h1 : ((deriv X' θ).re, (deriv Z' θ).re) = (0 : ℝ × ℝ) := h0
    rw [ht, h1]; simp [ofReal₂]
  · obtain ⟨h1, h2⟩ := c2 _ (hm θ)
    have e1 : (θ : ℂ) + ((h / T : ℝ) : ℂ) = ((θ + h / T : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, hr θ, hr (θ + h / T)] at h1 h2
    show IsMidpointStep _ h ((X' θ).re, (Z' θ).re) ((X' ((θ + h / T : ℝ) : ℂ)).re,
      (Z' ((θ + h / T : ℝ) : ℂ)).re) ∧ (1 / 2 : ℝ) • (((X' θ).re, (Z' θ).re) +
        ((X' ((θ + h / T : ℝ) : ℂ)).re, (Z' ((θ + h / T : ℝ) : ℂ)).re)) ∈ U
    generalize ((X' θ).re, (Z' θ).re) = p at *
    generalize ((X' ((θ + h / T : ℝ) : ℂ)).re, (Z' ((θ + h / T : ℝ) : ℂ)).re) = q at *
    have e2 : (1 / 2 : ℝ) • (ofReal₂ p + ofReal₂ q) = ofReal₂ ((1 / 2 : ℝ) • (p + q)) := by
      ext <;> simp [ofReal₂]
    rw [e2] at h2
    rw [IsMidpointStep, e2, hfr _ (hWU _ h2), ← ofReal₂_add_smul] at h1
    exact ⟨congrArg rePart h1, hWU _ h2⟩
  · have h1 := c3 _ (hm θ)
    rw [hr, hKr, ← ofReal₂_sub, norm_ofReal₂] at h1
    exact h1.trans hCC
  · have h1 := c4 _ (hm θ)
    have h2 : (T : ℂ) • ofReal₂ (canonicalField H (x θ)) =
        ofReal₂ (T • canonicalField H (x θ)) := by ext <;> simp [ofReal₂]
    rw [ht, horb _ (ofReal_mem_strip hρ θ), hKr, hfr _ (hxU θ), h2, ← ofReal₂_sub, norm_ofReal₂] at h1
    exact h1.trans hCC
  · have h1 := (c6 _ (hm θ)).2
    rw [hr, hKr, hGH _ (hKU θ), hGH _ (hxU θ), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have : 0 ≤ C * h ^ 2 := by positivity
    linarith

/-- Derivative of the canonical field applied to a vector. -/
theorem fderiv_canonicalField_apply {y : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H y) (v : ℝ × ℝ) :
    fderiv ℝ (canonicalField H) y v = (hess H y (1, 0) (0, 1) * v.1 + hess H y (0, 1) (0, 1) * v.2,
      -hess H y (1, 0) (1, 0) * v.1 - hess H y (1, 0) (0, 1) * v.2) := by
  rw [(hasFDerivAt_canonicalField hH).fderiv]; simp [hamiltonianMatrix]

/-- **Invariant curves of the implicit midpoint rule near one closed orbit.** `x(θ)`, `θ ∈ ℝ/ℤ`, is a
closed orbit of period `T`. The twist condition is that a solution `v` of the variational equation
`v' = T Df(x) v` with `dH(v) = 1` is not periodic, that is, the monodromy of the orbit is not the
identity. -/
theorem exists_invariant_curve_of_monodromy (ν : ℕ) (hU : IsOpen U)
    (hH : AnalyticOnNhd ℝ H U) (hUe : ∀ y, y + (e, 0) ∈ U ↔ y ∈ U)
    (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ × ℝ}
    (hxd : ∀ θ, HasDerivAt x (T • canonicalField H (x θ)) θ) (hxU : ∀ θ, x θ ∈ U)
    (hxe : ∀ θ, x (θ + 1) = x θ + (e, 0)) {v : ℝ → ℝ × ℝ}
    (hv : ∀ θ, HasDerivAt v (T • fderiv ℝ (canonicalField H) (x θ) (v θ)) θ)
    (hv0 : fderiv ℝ H (x 0) (v 0) = 1) (hv1 : v 1 ≠ v 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h, 0 < h → h < h₀ →
      (∀ k : ℤ, k ≠ 0 → h * γ / |(k : ℝ)| ^ ν ≤ ‖harmonic k (h / T : ℝ) - 1‖) →
      ∃ K K' : ℝ → ℝ × ℝ, ContDiff ℝ ω K ∧ (∀ θ, K (θ + 1) = K θ + (e, 0)) ∧
        (∀ θ, HasDerivAt K (K' θ) θ) ∧
        (∀ θ, K' θ ≠ 0) ∧ (∀ θ, K θ ∈ U) ∧
        (∀ θ, IsMidpointStep (canonicalField H) h (K θ) (K (θ + h / T)) ∧
          (1 / 2 : ℝ) • (K θ + K (θ + h / T)) ∈ U) ∧
        (∀ θ, ‖K θ - x θ‖ ≤ C * h ^ 2) ∧ (∀ θ, ‖K' θ - T • canonicalField H (x θ)‖ ≤ C * h ^ 2) ∧
        ∀ θ, |H (K θ) - H (x θ)| ≤ C * h ^ 2 := by
  have hH2 : ∀ θ, ContDiffAt ℝ 2 H (x θ) := fun θ => (hH _ (hxU θ)).contDiffAt
  have hdH : ∀ (y u : ℝ × ℝ), fderiv ℝ H y u =
      (canonicalField H y).1 * u.2 - (canonicalField H y).2 * u.1 := fun y u => by
    have h2 : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    nth_rewrite 1 [h2]
    rw [map_add, map_smul, map_smul]
    simp only [canonicalField, smul_eq_mul]; ring
  have hfd : ∀ θ, HasDerivAt (fun θ => canonicalField H (x θ))
      (T • fderiv ℝ (canonicalField H) (x θ) (canonicalField H (x θ))) θ := fun θ => by
    have h1 := (hasFDerivAt_canonicalField (hH2 θ)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hxd θ)
    rwa [map_smul] at h1
  -- `dH(v)` is constant
  have hc : ∀ θ, fderiv ℝ H (x θ) (v θ) = 1 := fun θ => by
    have hd : ∀ θ, HasDerivAt (fun θ => (canonicalField H (x θ)).1 * (v θ).2 -
        (canonicalField H (x θ)).2 * (v θ).1) 0 θ := fun θ => by
      have a1 : HasDerivAt (fun θ => (canonicalField H (x θ)).1) _ θ := (hfd θ).fst
      have a2 : HasDerivAt (fun θ => (canonicalField H (x θ)).2) _ θ := (hfd θ).snd
      have b1 : HasDerivAt (fun θ => (v θ).1) _ θ := (hv θ).fst
      have b2 : HasDerivAt (fun θ => (v θ).2) _ θ := (hv θ).snd
      refine (HasDerivAt.sub (HasDerivAt.mul a1 b2) (HasDerivAt.mul a2 b1)).congr_deriv ?_
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, fderiv_canonicalField_apply (hH2 θ)]
      ring
    have h1 := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt) (fun θ => (hd θ).deriv) θ 0
    rw [hdH, h1, ← hdH, hv0]
  have hx1 : x 1 = x 0 + (e, 0) := by have := hxe 0; rwa [zero_add] at this
  have hper : ∀ y ∈ U, fderiv ℝ H (y + (e, 0)) = fderiv ℝ H y := fun y hy => by
    rw [← fderiv_comp_add_right]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hy] with z hz using hHe z hz
  -- `v(1) - v(0)` is a multiple of the field
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, v 1 - v 0 = κ • canonicalField H (x 0) := by
    have h1 := hc 1
    have h0 := hc 0
    rw [hx1, hper _ (hxU 0)] at h1
    have h2 : fderiv ℝ H (x 0) (v 1 - v 0) = 0 := by rw [map_sub, h1, h0, sub_self]
    rw [hdH] at h2 h0
    generalize canonicalField H (x 0) = φ at *
    generalize v 1 - v 0 = d at *
    by_cases h3 : φ.1 = 0
    · have h4 : φ.2 ≠ 0 := by rintro h4; rw [h3, h4] at h0; simp at h0
      rw [h3] at h2
      have h5 : d.1 = 0 := by
        rcases mul_eq_zero.1 (show φ.2 * d.1 = 0 by linarith) with h | h
        · exact absurd h h4
        · exact h
      exact ⟨d.2 / φ.2, Prod.ext (by simp [h3, h5]) (by simp [h4])⟩
    · refine ⟨d.1 / φ.1, Prod.ext (by simp [h3]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hκ
    exact hv1 hκ
  refine exists_invariant_curve_of_variation ν hU hH hUe hHe hT hxd hxU hxe (T' := -κ)
    (w := fun θ => v θ - (θ * κ) • canonicalField H (x θ)) (neg_ne_zero.2 hκ0) (fun θ => ?_) ?_
    (fun θ => ?_) hγ
  · rw [map_sub, hc, map_smul, hdH _ (canonicalField H (x θ))]
    simp only [smul_eq_mul]; ring
  · have h1 : canonicalField H (x 1) = canonicalField H (x 0) := by
      rw [hx1]; simp only [canonicalField, hper _ (hxU 0)]
    simp only [h1, one_mul, zero_mul, zero_smul, sub_zero, ← hκ]
    abel
  · have h1 : HasDerivAt (fun θ : ℝ => θ * κ) κ θ := by simpa using (hasDerivAt_id θ).mul_const κ
    refine (HasDerivAt.sub (hv θ) (HasDerivAt.smul h1 (hfd θ))).congr_deriv ?_
    rw [map_sub, map_smul]
    module

/-- `C²` family of closed orbits `θ ↦ Y(θ, E)` with the energy `E` as parameter and period `Θ(E)`. -/
structure OrbitFamily (H : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (e : ℝ) (I : Set ℝ) (Y : ℝ × ℝ → ℝ × ℝ)
    (Θ : ℝ → ℝ) : Prop where
  isOpen : IsOpen I
  smooth : ContDiffOn ℝ 2 Y (univ ×ˢ I)
  period : DifferentiableOn ℝ Θ I
  pos : ∀ E ∈ I, 0 < Θ E
  mem : ∀ θ, ∀ E ∈ I, Y (θ, E) ∈ U
  orbit : ∀ θ, ∀ E ∈ I, HasDerivAt (fun s => Y (s, E)) (Θ E • canonicalField H (Y (θ, E))) θ
  closed : ∀ θ, ∀ E ∈ I, Y (θ + 1, E) = Y (θ, E) + (e, 0)
  energy : ∀ θ, ∀ E ∈ I, H (Y (θ, E)) = E

namespace OrbitFamily

variable {I : Set ℝ} {Y : ℝ × ℝ → ℝ × ℝ} {Θ : ℝ → ℝ}

/-- `w = ∂Y/∂E`: `dH(w) = 1`, `w' = Θ' f + Θ Df w` and `w(1) = w(0)`. -/
theorem variation (F : OrbitFamily H U e I Y Θ) (hH : AnalyticOnNhd ℝ H U) {E : ℝ}
    (hE : E ∈ I) : ∃ w : ℝ → ℝ × ℝ,
      (∀ θ, fderiv ℝ H (Y (θ, E)) (w θ) = 1) ∧ w 1 = w 0 ∧
      ∀ θ, HasDerivAt w (deriv Θ E • canonicalField H (Y (θ, E)) +
        Θ E • fderiv ℝ (canonicalField H) (Y (θ, E)) (w θ)) θ := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod F.isOpen
  have hY : ∀ θ, ∀ E ∈ I, ContDiffAt ℝ 2 Y (θ, E) := fun θ E hE =>
    F.smooth.contDiffAt (hO.mem_nhds ⟨mem_univ θ, hE⟩)
  have hYd : ∀ θ, ∀ E ∈ I, HasFDerivAt Y (fderiv ℝ Y (θ, E)) (θ, E) := fun θ E hE =>
    ((hY θ E hE).differentiableAt two_ne_zero).hasFDerivAt
  have lE : ∀ θ E : ℝ, HasDerivAt (fun s : ℝ => (θ, s)) ((0 : ℝ), (1 : ℝ)) E := fun θ E =>
    (hasDerivAt_const E θ).prodMk (hasDerivAt_id E)
  have lθ : ∀ θ E : ℝ, HasDerivAt (fun s : ℝ => (s, E)) ((1 : ℝ), (0 : ℝ)) θ := fun θ E =>
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ E)
  have hw : ∀ θ, HasDerivAt (fun s => Y (θ, s)) (fderiv ℝ Y (θ, E) (0, 1)) E := fun θ =>
    (hYd θ E hE).comp_hasDerivAt E (lE θ E)
  have hIn : ∀ᶠ s in 𝓝 E, s ∈ I := F.isOpen.mem_nhds hE
  refine ⟨fun θ => fderiv ℝ Y (θ, E) (0, 1), fun θ => ?_, ?_, fun θ => ?_⟩
  · have h1 := (hH _ (F.mem θ E hE)).differentiableAt.hasFDerivAt.comp_hasDerivAt E (hw θ)
    exact h1.unique ((hasDerivAt_id E).congr_of_eventuallyEq (hIn.mono fun s hs => F.energy θ s hs))
  · have h1 := (hw 1).congr_of_eventuallyEq (f₁ := fun s => Y (0, s) + (e, 0)) (hIn.mono fun s hs => by
      have := F.closed 0 s hs
      rw [zero_add] at this
      exact this.symm)
    exact (h1.unique ((hw 0).add_const _))
  · -- symmetry of the second derivative
    have hD : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) (θ, E)) (θ, E) :=
      (((hY θ E hE).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasDerivAt (fun s => fderiv ℝ Y (s, E) (0, 1))
        (fderiv ℝ (fderiv ℝ Y) (θ, E) (1, 0) (0, 1)) θ := by
      have := (hD.comp_hasDerivAt θ (lθ θ E))
      exact ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt θ this)
    have h2 : HasDerivAt (fun s => fderiv ℝ Y (θ, s) (1, 0))
        (fderiv ℝ (fderiv ℝ Y) (θ, E) (0, 1) (1, 0)) E := by
      have := (hD.comp_hasDerivAt E (lE θ E))
      exact ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt E this)
    have hsym := ((hY θ E hE).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hθ : ∀ s ∈ I, fderiv ℝ Y (θ, s) (1, 0) = Θ s • canonicalField H (Y (θ, s)) := fun s hs =>
      ((hYd θ s hs).comp_hasDerivAt θ (lθ θ s)).unique (F.orbit θ s hs)
    have hc := (hasFDerivAt_canonicalField ((hH _ (F.mem θ E hE)).contDiffAt (n := 2)))
    have h3 := HasDerivAt.smul ((F.period.differentiableAt hIn).hasDerivAt)
      (hc.differentiableAt.hasFDerivAt.comp_hasDerivAt E (hw θ))
    have h4 := h2.unique (h3.congr_of_eventuallyEq (hIn.mono hθ))
    rw [← hsym, h4] at h1
    refine h1.congr_deriv ?_
    rw [add_comm]; rfl

/-- **Twist of a family.** For `Θ'(E) ≠ 0` the variational equation has a solution `v` with `dH(v) = 1` and
`v(1) ≠ v(0)`, the hypothesis of `exists_invariant_curve_of_monodromy`. -/
theorem monodromy (F : OrbitFamily H U e I Y Θ) (hH : AnalyticOnNhd ℝ H U)
    (hU : IsOpen U) (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) {E : ℝ} (hE : E ∈ I) (hΘ : deriv Θ E ≠ 0) :
    ∃ v : ℝ → ℝ × ℝ,
      (∀ θ, HasDerivAt v (Θ E • fderiv ℝ (canonicalField H) (Y (θ, E)) (v θ)) θ) ∧
        fderiv ℝ H (Y (0, E)) (v 0) = 1 ∧ v 1 ≠ v 0 := by
  obtain ⟨w, w1, w2, w3⟩ := F.variation hH hE
  have hH2 : ∀ θ, ContDiffAt ℝ 2 H (Y (θ, E)) := fun θ => (hH _ (F.mem θ E hE)).contDiffAt
  have hfd : ∀ θ, HasDerivAt (fun θ => canonicalField H (Y (θ, E)))
      (Θ E • fderiv ℝ (canonicalField H) (Y (θ, E)) (canonicalField H (Y (θ, E)))) θ := fun θ => by
    have h1 := (hasFDerivAt_canonicalField (hH2 θ)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
      (F.orbit θ E hE)
    rwa [map_smul] at h1
  refine ⟨fun θ => w θ - (θ * deriv Θ E) • canonicalField H (Y (θ, E)), fun θ => ?_, ?_, fun h => ?_⟩
  · have h1 : HasDerivAt (fun θ : ℝ => θ * deriv Θ E) (deriv Θ E) θ := by
      simpa using (hasDerivAt_id θ).mul_const (deriv Θ E)
    refine (HasDerivAt.sub (w3 θ) (HasDerivAt.smul h1 (hfd θ))).congr_deriv ?_
    rw [map_sub, map_smul]
    module
  · simpa using w1 0
  · have h0 : canonicalField H (Y (0, E)) ≠ 0 := fun h0 => by
      have h1 := w1 0
      have h2 : w 0 = (w 0).1 • ((1 : ℝ), (0 : ℝ)) + (w 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [h2, map_add, map_smul, map_smul] at h1
      have h3 := congrArg Prod.fst h0
      have h4 := congrArg Prod.snd h0
      simp only [canonicalField, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h3 h4
      rw [h3, h4] at h1
      simp at h1
    have e1 : canonicalField H (Y (1, E)) = canonicalField H (Y (0, E)) := by
      have h1 := F.closed 0 E hE
      rw [zero_add] at h1
      have h2 : fderiv ℝ H (Y (0, E) + (e, 0)) = fderiv ℝ H (Y (0, E)) := by
        rw [← fderiv_comp_add_right]
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hU.mem_nhds (F.mem 0 E hE)] with z hz using hHe z hz
      rw [h1]; simp only [canonicalField, h2]
    simp only [w2, e1, one_mul, zero_mul, zero_smul, sub_zero, sub_eq_self, smul_eq_zero] at h
    exact h.elim hΘ h0

/-- **Invariant curves near an orbit of a family.** The twist condition is `Θ'(E) ≠ 0`. -/
theorem exists_invariant_curve (ν : ℕ) (F : OrbitFamily H U e I Y Θ) (hU : IsOpen U)
    (hH : AnalyticOnNhd ℝ H U) (hUe : ∀ y, y + (e, 0) ∈ U ↔ y ∈ U)
    (hHe : ∀ y ∈ U, H (y + (e, 0)) = H y) {E : ℝ} (hE : E ∈ I) (hΘ : deriv Θ E ≠ 0) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h, 0 < h → h < h₀ →
      (∀ k : ℤ, k ≠ 0 → h * γ / |(k : ℝ)| ^ ν ≤ ‖harmonic k (h / Θ E : ℝ) - 1‖) →
      ∃ K K' : ℝ → ℝ × ℝ, ContDiff ℝ ω K ∧ (∀ θ, K (θ + 1) = K θ + (e, 0)) ∧
        (∀ θ, HasDerivAt K (K' θ) θ) ∧
        (∀ θ, K' θ ≠ 0) ∧ (∀ θ, K θ ∈ U) ∧
        (∀ θ, IsMidpointStep (canonicalField H) h (K θ) (K (θ + h / Θ E)) ∧
          (1 / 2 : ℝ) • (K θ + K (θ + h / Θ E)) ∈ U) ∧
        (∀ θ, ‖K θ - Y (θ, E)‖ ≤ C * h ^ 2) ∧ (∀ θ, ‖K' θ - Θ E • canonicalField H (Y (θ, E))‖ ≤ C * h ^ 2) ∧
        ∀ θ, |H (K θ) - E| ≤ C * h ^ 2 := by
  obtain ⟨w, w1, w2, w3⟩ := F.variation hH hE
  have := exists_invariant_curve_of_variation ν hU hH hUe hHe (F.pos E hE)
    (fun θ => F.orbit θ E hE) (fun θ => F.mem θ E hE) (fun θ => F.closed θ E hE) hΘ w1 w2 w3 hγ
  simpa only [F.energy _ E hE] using this

end OrbitFamily

end Geomnum
