/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.NewtonCurve
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Interpolation defect of a smooth near-identity family

`Ψ h` is a family of maps, jointly smooth in `(x, h)` near `(x₀, 0)`, with `Ψ 0 = id`.

* `exists_div`: a `Cⁿ⁺¹` function `w(p, s)` with `w(p, 0) = 0` is `s v(p, s)` with `v ∈ Cⁿ`.
* `orbitDiff_eq`: the differences along the orbit are `Δʲ x = hʲ u_j(x, h)` with `u_j ∈ Cʳ⁻ʲ`.
* `defect_bound`: for `Ψ ∈ C²ᴹ⁺³` the defect `R(t) = Ψ(γ_x(t)) - γ_{Ψ x}(t)` of the
  interpolated orbit of `NewtonCurve` satisfies `‖R(t)‖, ‖R'(t)‖ ≤ C |h|^(M + 2)` for
  `t ∈ [0, 1]`, uniformly for `(x, h)` near `(x₀, 0)`.
-/

open Finset Filter Topology MeasureTheory

namespace Geomnum

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Division by a coordinate.** -/
theorem exists_div [CompleteSpace E] {n : ℕ} {w : P × ℝ → E} {p₀ : P}
    (hw : ContDiffAt ℝ (n + 1 : ℕ) w (p₀, 0)) (h0 : ∀ᶠ p in 𝓝 p₀, w (p, 0) = 0) :
    ∃ v : P × ℝ → E, ContDiffAt ℝ n v (p₀, 0) ∧ ∀ᶠ q in 𝓝 (p₀, (0 : ℝ)), w q = q.2 • v q := by
  obtain ⟨u, hu, hwu⟩ := hw.contDiffOn le_rfl (by simp)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 h0
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  set O : Set (P × ℝ) := Metric.ball (p₀, 0) r with hO
  have hOo : IsOpen O := Metric.isOpen_ball
  have hwO : ContDiffOn ℝ (n + 1 : ℕ) w O :=
    hwu.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hb₁)
  have hmem : ∀ {q : P × ℝ}, q ∈ O ↔ dist q.1 p₀ < r ∧ |q.2| < r := fun {q} => by
    simp [hO, Metric.mem_ball, Prod.dist_eq]
  have hstar : ∀ {q : P × ℝ}, q ∈ O → ∀ τ ∈ Set.Icc (0 : ℝ) 1, (q.1, τ * q.2) ∈ O :=
    fun {q} hq τ hτ => by
      have := hmem.1 hq
      refine hmem.2 ⟨this.1, lt_of_le_of_lt ?_ this.2⟩
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hτ.2
  -- the partial derivative in the last variable
  set g : P × ℝ → E := fun q => fderiv ℝ w q (0, 1) with hg
  have hgO : ContDiffOn ℝ n g O :=
    (hwO.fderiv_of_isOpen hOo (by norm_cast)).clm_apply contDiffOn_const
  have u01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  refine ⟨fun q => ∫ τ in (0 : ℝ)..1, g (q.1, τ * q.2), ?_, ?_⟩
  · have hc : ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞)
        (Function.uncurry fun (q : P × ℝ) (τ : ℝ) => g (q.1, τ * q.2))
        (O ×ˢ Set.uIcc (0 : ℝ) 1) := by
      rw [u01]
      exact hgO.comp (f := fun a : (P × ℝ) × ℝ => (a.1.1, a.2 * a.1.2))
        (by fun_prop) fun a ha => hstar ha.1 a.2 ha.2
    exact (hc.parametric_intervalIntegral hOo).contDiffAt (hOo.mem_nhds (Metric.mem_ball_self hr))
  · filter_upwards [hOo.mem_nhds (Metric.mem_ball_self hr)] with q hq
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ => w (q.1, τ * q.2))
        (q.2 • g (q.1, τ * q.2)) τ := fun τ hτ => by
      rw [u01] at hτ
      have h1 : HasFDerivAt w (fderiv ℝ w (q.1, τ * q.2)) (q.1, τ * q.2) :=
        ((hwO.contDiffAt (hOo.mem_nhds (hstar hq τ hτ))).differentiableAt
          (by norm_cast)).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => (q.1, τ * q.2)) ((0 : P), q.2) τ := by
        simpa using (hasDerivAt_const τ q.1).prodMk ((hasDerivAt_id τ).mul_const q.2)
      have h3 := h1.comp_hasDerivAt τ h2
      have e : ((0 : P), q.2) = q.2 • ((0 : P), (1 : ℝ)) := by ext <;> simp
      rw [e, map_smul] at h3
      exact h3
    have hint : IntervalIntegrable (fun τ => q.2 • g (q.1, τ * q.2)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [u01]
      exact continuousOn_const.smul (hgO.continuousOn.comp
        (f := fun τ : ℝ => (q.1, τ * q.2)) (by fun_prop) fun τ hτ => hstar hq τ hτ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    have hz : w (q.1, 0) = 0 := hb₂ q.1 (by
      rw [Metric.mem_ball]; exact (hmem.1 hq).1.trans_le (min_le_right _ _))
    rw [intervalIntegral.integral_smul] at h
    simp only [one_mul, zero_mul, hz, sub_zero] at h
    exact h.symm

/-- Division by `s - c h` for a function of `((x, h), s)`. -/
theorem exists_div_shift [CompleteSpace E] {n : ℕ} {w : (P × ℝ) × ℝ → E} {x₀ : P} (c : ℝ)
    (hw : ContDiffAt ℝ (n + 1 : ℕ) w ((x₀, 0), 0))
    (h0 : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), w (p, c * p.2) = 0) :
    ∃ v : (P × ℝ) × ℝ → E, ContDiffAt ℝ n v ((x₀, 0), 0) ∧
      ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)), w q = (q.2 - c * q.1.2) • v q := by
  set T : (P × ℝ) × ℝ → (P × ℝ) × ℝ := fun q => (q.1, q.2 + c * q.1.2) with hT
  set T' : (P × ℝ) × ℝ → (P × ℝ) × ℝ := fun q => (q.1, q.2 - c * q.1.2) with hT'
  have cT : ContDiff ℝ (n + 1 : ℕ) T := by fun_prop
  have cT' : ContDiff ℝ n T' := by fun_prop
  have T0 : T ((x₀, 0), 0) = ((x₀, 0), 0) := by simp [hT]
  have T'0 : T' ((x₀, 0), 0) = ((x₀, 0), 0) := by simp [hT']
  obtain ⟨v, hv, hvw⟩ := exists_div (w := w ∘ T) (p₀ := (x₀, (0 : ℝ)))
    (ContDiffAt.comp _ (by rw [T0]; exact hw) cT.contDiffAt)
    (by filter_upwards [h0] with p hp; simpa [hT] using hp)
  refine ⟨v ∘ T', ContDiffAt.comp _ (by rw [T'0]; exact hv) cT'.contDiffAt, ?_⟩
  have ht : Tendsto T' (𝓝 ((x₀, 0), 0)) (𝓝 ((x₀, 0), 0)) := by
    have := cT'.continuous.tendsto ((x₀, (0 : ℝ)), (0 : ℝ))
    rwa [T'0] at this
  filter_upwards [ht.eventually hvw] with q hq
  have e : T (T' q) = q := by ext <;> simp [hT, hT']
  simpa [e] using hq

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
/-- A continuous function that vanishes for `h ≠ 0` vanishes for `h = 0`. -/
theorem eventually_zero_of_ne {g : P × ℝ → E} {x₀ : P}
    (hc : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), ContinuousAt g p)
    (h0 : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), p.2 ≠ 0 → g p = 0) :
    ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), g p = 0 := by
  filter_upwards [hc, h0.eventually_nhds, h0] with p hcp hp hp'
  rcases ne_or_eq p.2 0 with hne | he
  · exact hp' hne
  · -- approach `p = (x, 0)` along `(x, τ)`
    have hι : Tendsto (fun τ : ℝ => (p.1, τ)) (𝓝[≠] 0) (𝓝 p) := by
      have : ContinuousAt (fun τ : ℝ => (p.1, τ)) 0 := by fun_prop
      have h1 : Tendsto (fun τ : ℝ => (p.1, τ)) (𝓝 0) (𝓝 (p.1, 0)) := this
      have h2 : (p.1, (0 : ℝ)) = p := by rw [← he]
      rw [h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun τ : ℝ => g (p.1, τ)) (𝓝[≠] 0) (𝓝 (g p)) := hcp.tendsto.comp hι
    have h2 : (fun τ : ℝ => g (p.1, τ)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [hι.eventually hp, self_mem_nhdsWithin] with τ h3 h4 using h3 h4
    exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds |>.symm ▸ rfl

omit [NormedSpace ℝ P] in
/-- Statements at `((x, h), h t)` for `|t| ≤ 2` from statements near `((x₀, 0), 0)`. -/
theorem eventually_scaled {p : (P × ℝ) × ℝ → Prop} {x₀ : P}
    (hp : ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)), p q) :
    ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t : ℝ, |t| ≤ 2 → p (q, q.2 * t) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hp
  filter_upwards [Metric.ball_mem_nhds (x₀, (0 : ℝ)) (half_pos hr)] with q hq t ht
  refine hb _ ?_
  rw [Metric.mem_ball] at hq ⊢
  rw [Prod.dist_eq]
  have h2 : dist q.2 0 < r / 2 := (le_max_right _ _).trans_lt hq
  refine max_lt (hq.trans (by linarith)) ?_
  rw [dist_zero_right, Real.norm_eq_abs] at h2 ⊢
  rw [abs_mul]
  nlinarith [abs_nonneg q.2]

section Family

variable [CompleteSpace E] {Ψ : ℝ → E → E} {x₀ : E}

omit [CompleteSpace E] in
theorem tendsto_family {r : ℕ} (hΨ : ContDiffAt ℝ r (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) :
    Tendsto (fun q : E × ℝ => (Ψ q.2 q.1, q.2)) (𝓝 (x₀, 0)) (𝓝 (x₀, 0)) := by
  have h : ContinuousAt (fun q : E × ℝ => (Ψ q.2 q.1, q.2)) (x₀, 0) :=
    hΨ.continuousAt.prodMk continuousAt_snd
  have h0 : (Ψ ((x₀, (0 : ℝ)) : E × ℝ).2 ((x₀, (0 : ℝ)) : E × ℝ).1,
      ((x₀, (0 : ℝ)) : E × ℝ).2) = (x₀, 0) := by simp [hid.self_of_nhds]
  have := h.tendsto
  rwa [h0] at this

/-- **The scaled differences are smooth.** -/
theorem orbitDiff_eq {r : ℕ} (hΨ : ContDiffAt ℝ r (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) (j n : ℕ) (hjn : n + j = r) :
    ∃ u : E × ℝ → E, ContDiffAt ℝ n u (x₀, 0) ∧
      ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), orbitDiff (Ψ q.2) j q.1 = q.2 ^ j • u q := by
  induction j generalizing n with
  | zero => exact ⟨Prod.fst, contDiffAt_fst, Eventually.of_forall fun q => by simp [orbitDiff]⟩
  | succ j ih =>
    obtain ⟨u, hu, hue⟩ := ih (n + 1) (by omega)
    have ht := tendsto_family hΨ hid
    have h0 : (Ψ ((x₀, (0 : ℝ)) : E × ℝ).2 ((x₀, (0 : ℝ)) : E × ℝ).1,
        ((x₀, (0 : ℝ)) : E × ℝ).2) = (x₀, 0) := by simp [hid.self_of_nhds]
    have hcomp : ContDiffAt ℝ (n + 1 : ℕ) (fun q : E × ℝ => u (Ψ q.2 q.1, q.2)) (x₀, 0) := by
      refine ContDiffAt.comp (x₀, (0 : ℝ)) (g := u) (f := fun q : E × ℝ => (Ψ q.2 q.1, q.2)) ?_ ?_
      · rw [h0]; exact hu
      · exact (hΨ.of_le (by norm_cast; omega)).prodMk contDiffAt_snd
    obtain ⟨v, hv, hve⟩ := exists_div (w := fun q : E × ℝ => u (Ψ q.2 q.1, q.2) - u q)
      (hcomp.sub hu) (by filter_upwards [hid] with x hx; simp [hx])
    refine ⟨v, hv, ?_⟩
    filter_upwards [hue, ht.eventually hue, hve] with q h1 h2 h3
    simp only [orbitDiff]
    rw [h1, h2, ← smul_sub, h3, smul_smul, pow_succ]

/-- `Π_{l < j} (s - l h)/j!`, so that `h^j C(t, j)` is its value at `s = h t`. -/
noncomputable def scaledBinom (j : ℕ) (h s : ℝ) : ℝ :=
  (∏ l ∈ range j, (s - l * h)) / (j.factorial : ℝ)

theorem scaledBinom_mul (j : ℕ) (h t : ℝ) : scaledBinom j h (h * t) = binom j t * h ^ j := by
  have : ∏ l ∈ range j, (h * t - l * h) = h ^ j * ∏ l ∈ range j, (t - l) := by
    rw [← card_range j, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun l _ => by ring
  rw [scaledBinom, binom, this]; ring

/-- The interpolated orbit as a smooth function of `((x, h), s)`, `s = h t`. -/
theorem newtonCurve_eq {M n : ℕ}
    (hΨ : ContDiffAt ℝ (n + M : ℕ) (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) :
    ∃ c : (E × ℝ) × ℝ → E, ContDiffAt ℝ n c ((x₀, 0), 0) ∧ c ((x₀, 0), 0) = x₀ ∧
      ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t, newtonCurve ℝ (Ψ q.2) M q.1 t = c (q, q.2 * t) := by
  choose! u hu hue using fun j (hj : j ≤ M) =>
    orbitDiff_eq hΨ hid j (n + M - j) (by omega)
  refine ⟨fun q => ∑ j ∈ range (M + 1), scaledBinom j q.1.2 q.2 • u j q.1, ?_, ?_, ?_⟩
  · refine ContDiffAt.sum fun j hj => ?_
    have hj' : j ≤ M := by simpa [Nat.lt_succ_iff] using hj
    have h1 : ContDiffAt ℝ n (fun q : (E × ℝ) × ℝ => scaledBinom j q.1.2 q.2) ((x₀, 0), 0) := by
      unfold scaledBinom
      exact (ContDiff.div_const (contDiff_prod fun l _ => by fun_prop) _).contDiffAt
    have h2 : ContDiffAt ℝ n (fun q : (E × ℝ) × ℝ => u j q.1) ((x₀, 0), 0) :=
      ContDiffAt.comp _ ((hu j hj').of_le (by norm_cast; omega)) contDiffAt_fst
    exact h1.smul h2
  · show ∑ j ∈ range (M + 1), scaledBinom j 0 0 • u j (x₀, 0) = x₀
    rw [sum_range_succ', sum_eq_zero fun j _ => ?_]
    · have := (hue 0 (Nat.zero_le M)).self_of_nhds
      simp [orbitDiff] at this
      simp [scaledBinom, ← this]
    · simp [scaledBinom]
  · have : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ j ∈ range (M + 1),
        orbitDiff (Ψ q.2) j q.1 = q.2 ^ j • u j q :=
      (eventually_all_finset _).2 fun j hj => hue j (by simpa [Nat.lt_succ_iff] using hj)
    filter_upwards [this] with q hq t
    unfold newtonCurve
    exact sum_congr rfl fun j hj => by rw [hq j hj, scaledBinom_mul, smul_smul]

/-- `(x, h) ↦ Ψ h (γ_x(t)) - γ_{Ψ x}(t)`. -/
noncomputable def orbitDefect (Ψ : ℝ → E → E) (M : ℕ) (q : E × ℝ) (t : ℝ) : E :=
  Ψ q.2 (newtonCurve ℝ (Ψ q.2) M q.1 t) - newtonCurve ℝ (Ψ q.2) M (Ψ q.2 q.1) t

/-- The defect has the factor `h Π_{l ≤ M} (s - l h)`. -/
theorem defect_factor {M : ℕ}
    (hΨ : ContDiffAt ℝ (2 * M + 3 : ℕ) (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) :
    ∃ v : (E × ℝ) × ℝ → E, ContDiffAt ℝ 1 v ((x₀, 0), 0) ∧
      ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t : ℝ, |t| ≤ 2 →
        orbitDefect Ψ M q t = (q.2 ^ (M + 2) * ∏ l ∈ range (M + 1), (t - l)) • v (q, q.2 * t) := by
  obtain ⟨c, hc, hc0, hce⟩ := newtonCurve_eq (M := M) (n := M + 3) (Ψ := Ψ)
    (by rwa [show M + 3 + M = 2 * M + 3 by ring]) hid
  have ht := tendsto_family hΨ hid
  have hx₀ : Ψ 0 x₀ = x₀ := hid.self_of_nhds
  have hΨ' : ContDiffAt ℝ (M + 3 : ℕ) (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0) :=
    hΨ.of_le (by norm_cast; omega)
  set w : (E × ℝ) × ℝ → E := fun q => Ψ q.1.2 (c q) - c ((Ψ q.1.2 q.1.1, q.1.2), q.2) with hw
  have hwc : ContDiffAt ℝ (M + 3 : ℕ) w ((x₀, 0), 0) := by
    refine ContDiffAt.sub ?_ ?_
    · refine ContDiffAt.comp ((x₀, (0 : ℝ)), (0 : ℝ)) (g := fun q : E × ℝ => Ψ q.2 q.1)
        (f := fun q : (E × ℝ) × ℝ => (c q, q.1.2)) ?_ (hc.prodMk (by fun_prop))
      simp only [hc0]; exact hΨ'
    · refine ContDiffAt.comp ((x₀, (0 : ℝ)), (0 : ℝ)) (g := c)
        (f := fun q : (E × ℝ) × ℝ => ((Ψ q.1.2 q.1.1, q.1.2), q.2)) ?_ ?_
      · simp only [hx₀]; exact hc
      · refine ContDiffAt.prodMk (ContDiffAt.prodMk ?_ (by fun_prop)) contDiffAt_snd
        exact ContDiffAt.comp ((x₀, (0 : ℝ)), (0 : ℝ)) (g := fun q : E × ℝ => Ψ q.2 q.1)
          (f := Prod.fst) hΨ' contDiffAt_fst
  -- `w` at the scaled argument is the defect
  have hwd : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t, w (q, q.2 * t) = orbitDefect Ψ M q t := by
    filter_upwards [hce, ht.eventually hce] with q h1 h2 t
    simp only [hw, orbitDefect, h1, h2]
  -- factor `h`
  obtain ⟨v₀, hv₀, hv₀e⟩ : ∃ v : (E × ℝ) × ℝ → E, ContDiffAt ℝ (M + 2 : ℕ) v ((x₀, 0), 0) ∧
      ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)), w q = q.1.2 • v q := by
    set σ : (E × ℝ) × ℝ → (E × ℝ) × ℝ := fun q => ((q.1.1, q.2), q.1.2) with hσ
    have cσ : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n σ := by intro n; fun_prop
    have σ0 : σ ((x₀, 0), 0) = ((x₀, 0), 0) := rfl
    have tσ : Tendsto σ (𝓝 ((x₀, 0), 0)) (𝓝 ((x₀, 0), 0)) := by
      have := (cσ (n := 0)).continuous.tendsto ((x₀, (0 : ℝ)), (0 : ℝ))
      rwa [σ0] at this
    have hz : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), (w ∘ σ) (p, 0) = 0 := by
      have t1 : Tendsto (fun p : E × ℝ => c ((p.1, 0), p.2)) (𝓝 (x₀, 0)) (𝓝 x₀) := by
        have h1 : ContinuousAt c ((x₀, 0), 0) := hc.continuousAt
        have h2 : ContinuousAt (fun p : E × ℝ => (((p.1, 0), p.2) : (E × ℝ) × ℝ)) (x₀, 0) := by
          fun_prop
        have := ContinuousAt.comp (g := c) (x := (x₀, (0 : ℝ))) h1 h2
        have h3 := this.tendsto
        simp only [Function.comp_def, hc0] at h3
        exact h3
      filter_upwards [t1.eventually hid, continuousAt_fst.eventually hid] with p h1 h2
      simp only [Function.comp_apply, hσ, hw, h1]
      rw [h2, sub_self]
    obtain ⟨v, hv, hve⟩ := exists_div (w := w ∘ σ) (n := M + 2) (p₀ := (x₀, (0 : ℝ)))
      (ContDiffAt.comp _ (by rw [σ0]; exact hwc) cσ.contDiffAt) hz
    refine ⟨v ∘ σ, ContDiffAt.comp _ (by rw [σ0]; exact hv) cσ.contDiffAt, ?_⟩
    filter_upwards [tσ.eventually hve] with q hq
    exact hq
  -- factors `s - l h`
  have key : ∀ k ≤ M + 1, ∃ v : (E × ℝ) × ℝ → E,
      ContDiffAt ℝ (M + 2 - k : ℕ) v ((x₀, 0), 0) ∧
      ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)),
        w q = (q.1.2 * ∏ l ∈ range k, (q.2 - l * q.1.2)) • v q := by
    intro k
    induction k with
    | zero => intro _; exact ⟨v₀, hv₀, by simpa using hv₀e⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, hve⟩ := ih (by omega)
      have hn : M + 2 - k = (M + 2 - (k + 1)) + 1 := by omega
      rw [hn] at hv
      have tk : Tendsto (fun p : E × ℝ => (p, (k : ℝ) * p.2)) (𝓝 (x₀, 0)) (𝓝 ((x₀, 0), 0)) := by
        have h1 : ContinuousAt (fun p : E × ℝ => (p, (k : ℝ) * p.2)) (x₀, 0) := by fun_prop
        have h2 := h1.tendsto
        simp only [mul_zero] at h2
        exact h2
      have hz : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), v (p, k * p.2) = 0 := by
        refine eventually_zero_of_ne (g := fun p : E × ℝ => v (p, k * p.2)) ?_ ?_
        · have h1 : ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)), ContDiffAt ℝ _ v q :=
            hv.eventually (by simp)
          filter_upwards [tk.eventually h1] with p hp
          have h2 : ContinuousAt (fun p : E × ℝ => (p, (k : ℝ) * p.2)) p := by fun_prop
          exact ContinuousAt.comp (g := v) (x := p) hp.continuousAt h2
        · filter_upwards [tk.eventually hve, hwd] with p h1 h2 hne
          have h3 : w (p, k * p.2) = 0 := by
            rw [mul_comm, h2, orbitDefect]
            exact defect_nat (𝕜 := ℝ) (Ψ p.2) (by omega) p.1
          rw [h3] at h1
          refine (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero hne ?_)
          refine prod_ne_zero_iff.2 fun l hl => ?_
          have hlk : (l : ℝ) < k := by exact_mod_cast mem_range.1 hl
          show (k : ℝ) * p.2 - l * p.2 ≠ 0
          rw [← sub_mul]
          exact mul_ne_zero (sub_ne_zero.2 hlk.ne') hne
      obtain ⟨v', hv', hve'⟩ := exists_div_shift (k : ℝ) hv hz
      refine ⟨v', hv', ?_⟩
      filter_upwards [hve, hve'] with q h1 h2
      rw [h1, h2, smul_smul, prod_range_succ]
      congr 1; ring
  obtain ⟨v, hv, hve⟩ := key (M + 1) le_rfl
  refine ⟨v, by rw [show M + 2 - (M + 1) = 1 by omega] at hv; exact_mod_cast hv, ?_⟩
  filter_upwards [hwd, eventually_scaled hve] with q h1 h2 t ht
  rw [← h1, h2 t ht]
  congr 1
  have : ∏ l ∈ range (M + 1), (q.2 * t - l * q.2) =
      q.2 ^ (M + 1) * ∏ l ∈ range (M + 1), (t - l) := by
    rw [← card_range (M + 1), ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun l _ => by ring
  show q.2 * ∏ l ∈ range (M + 1), (q.2 * t - l * q.2) = _
  rw [this]; ring

omit [CompleteSpace E] in
/-- A `C¹` function has a bounded value and derivative near a point. -/
theorem eventually_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F → E} {a : F}
    (hv : ContDiffAt ℝ 1 v a) :
    ∃ C ≥ 0, ∀ᶠ q in 𝓝 a, DifferentiableAt ℝ v q ∧ ‖v q‖ ≤ C ∧ ‖fderiv ℝ v q‖ ≤ C := by
  have h1 : ContinuousAt (fderiv ℝ v) a := (hv.fderiv_right (m := 0) (by norm_num)).continuousAt
  refine ⟨max ‖v a‖ ‖fderiv ℝ v a‖ + 1, by positivity, ?_⟩
  filter_upwards [hv.eventually (by simp), hv.continuousAt.norm.eventually_lt_const
    (show ‖v a‖ < max ‖v a‖ ‖fderiv ℝ v a‖ + 1 by linarith [le_max_left ‖v a‖ ‖fderiv ℝ v a‖]),
    h1.norm.eventually_lt_const (show ‖fderiv ℝ v a‖ < max ‖v a‖ ‖fderiv ℝ v a‖ + 1 by
      linarith [le_max_right ‖v a‖ ‖fderiv ℝ v a‖])] with q h1 h2 h3
  exact ⟨h1.differentiableAt one_ne_zero, h2.le, h3.le⟩

/-- **The defect and its derivative are `O(h^(M + 2))`.** -/
theorem defect_bound {M : ℕ}
    (hΨ : ContDiffAt ℝ (2 * M + 3 : ℕ) (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) :
    ∃ C, ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖orbitDefect Ψ M q t‖ ≤ C * |q.2| ^ (M + 2) ∧ ‖deriv (orbitDefect Ψ M q) t‖ ≤ C * |q.2| ^ (M + 2) := by
  obtain ⟨v, hv, hve⟩ := defect_factor hΨ hid
  obtain ⟨C₁, hC₁, hb⟩ := eventually_bounds hv
  set π : ℝ → ℝ := fun t => ∏ l ∈ range (M + 1), (t - (l : ℝ)) with hπ
  have cπ : ContDiff ℝ 1 π := contDiff_prod fun l _ => contDiff_id.sub contDiff_const
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    cπ.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (cπ.continuous_deriv le_rfl).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0 h0)
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0 h0)
  refine ⟨K₁ * C₁ + K₂ * C₁, ?_⟩
  have hsmall : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), |q.2| < 1 := by
    have : ContinuousAt (fun q : E × ℝ => |q.2|) (x₀, 0) := by fun_prop
    exact this.eventually_lt_const (by simp)
  filter_upwards [hve, eventually_scaled hb, hsmall] with q h1 h2 h3 t ht
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨hd, hb1, hb2⟩ := h2 t (by linarith)
  have hP : ‖π t‖ ≤ K₁ := hK₁ t ht
  have hP' : ‖deriv π t‖ ≤ K₂ := hK₂ t ht
  constructor
  · rw [h1 t (by linarith), norm_smul, norm_mul, norm_pow, Real.norm_eq_abs]
    calc |q.2| ^ (M + 2) * ‖π t‖ * ‖v (q, q.2 * t)‖ ≤ |q.2| ^ (M + 2) * K₁ * C₁ := by gcongr
      _ ≤ (K₁ * C₁ + K₂ * C₁) * |q.2| ^ (M + 2) := by
        have : 0 ≤ K₂ * C₁ * |q.2| ^ (M + 2) := by positivity
        nlinarith
  · have hev : orbitDefect Ψ M q =ᶠ[𝓝 t] fun t => (q.2 ^ (M + 2) * π t) • v (q, q.2 * t) := by
      have : ∀ᶠ t' in 𝓝 t, |t'| < 2 :=
        continuous_abs.continuousAt.eventually_lt_const (by linarith)
      filter_upwards [this] with t' ht' using h1 t' ht'.le
    have d1 : HasDerivAt (fun t => q.2 ^ (M + 2) * π t) (q.2 ^ (M + 2) * deriv π t) t :=
      ((cπ.differentiable one_ne_zero t).hasDerivAt).const_mul _
    have d2 : HasDerivAt (fun t : ℝ => (q, q.2 * t)) ((0 : E × ℝ), q.2) t := by
      simpa using (hasDerivAt_const t q).prodMk ((hasDerivAt_id t).const_mul q.2)
    have d3 : HasDerivAt (fun t : ℝ => v (q, q.2 * t))
        (fderiv ℝ v (q, q.2 * t) ((0 : E × ℝ), q.2)) t := hd.hasFDerivAt.comp_hasDerivAt t d2
    have d4 := d1.smul d3
    have hD : deriv (orbitDefect Ψ M q) t = _ := (d4.congr_of_eventuallyEq hev).deriv
    rw [hD]
    have hn : ‖((0 : E × ℝ), q.2)‖ ≤ 1 := by
      rw [Prod.norm_def]; simpa using h3.le
    have e2 : ‖fderiv ℝ v (q, q.2 * t) ((0 : E × ℝ), q.2)‖ ≤ C₁ := by
      calc _ ≤ ‖fderiv ℝ v (q, q.2 * t)‖ * ‖((0 : E × ℝ), q.2)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ * 1 := by gcongr
        _ = C₁ := mul_one _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs]
    calc |q.2| ^ (M + 2) * ‖π t‖ * ‖fderiv ℝ v (q, q.2 * t) ((0 : E × ℝ), q.2)‖ +
          |q.2| ^ (M + 2) * ‖deriv π t‖ * ‖v (q, q.2 * t)‖
        ≤ |q.2| ^ (M + 2) * K₁ * C₁ + |q.2| ^ (M + 2) * K₂ * C₁ := by gcongr
      _ = _ := by ring

/-- The interpolated orbits from `x` and `Ψ x` stay near `x₀` with bounded derivative, and differ
from the chord by `O(h²)`. -/
theorem curve_bounds {M : ℕ} (hM : 1 ≤ M)
    (hΨ : ContDiffAt ℝ (2 * M + 3 : ℕ) (fun q : E × ℝ => Ψ q.2 q.1) (x₀, 0))
    (hid : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = x) {V : Set E} (hV : V ∈ 𝓝 x₀) :
    ∃ C, ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      newtonCurve ℝ (Ψ q.2) M q.1 t ∈ V ∧
      ‖newtonCurve ℝ (Ψ q.2) M (Ψ q.2 q.1) t‖ ≤ C ∧
      ‖deriv (newtonCurve ℝ (Ψ q.2) M (Ψ q.2 q.1)) t‖ ≤ C ∧
      ‖newtonCurve ℝ (Ψ q.2) M q.1 t - q.1 - t • (Ψ q.2 q.1 - q.1)‖ ≤ C * |q.2| ^ 2 ∧
      ‖deriv (newtonCurve ℝ (Ψ q.2) M q.1) t - (Ψ q.2 q.1 - q.1)‖ ≤ C * |q.2| ^ 2 := by
  obtain ⟨c, hc, hc0, hce⟩ := newtonCurve_eq (M := M) (n := M + 3) (Ψ := Ψ)
    (by rwa [show M + 3 + M = 2 * M + 3 by ring]) hid
  have ht := tendsto_family hΨ hid
  obtain ⟨C₁, hC₁, hb⟩ := eventually_bounds (hc.of_le (by norm_cast; omega))
  have hcV : ∀ᶠ q in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)), c q ∈ V :=
    hc.continuousAt.eventually (by rw [hc0]; exact hV)
  have hsmall : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), |q.2| < 1 := by
    have : ContinuousAt (fun q : E × ℝ => |q.2|) (x₀, 0) := by fun_prop
    exact this.eventually_lt_const (by simp)
  -- the differences of order `≥ 2`
  choose! u hu hue using fun j (hj : j ≤ M) =>
    orbitDiff_eq hΨ hid j (2 * M + 3 - j) (by omega)
  have hub : ∀ j, ∃ K ≥ 0, j ≤ M → ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ‖u j q‖ ≤ K := fun j => by
    refine ⟨‖u j (x₀, 0)‖ + 1, by positivity, fun hj => ?_⟩
    filter_upwards [(hu j hj).continuousAt.norm.eventually_lt_const
      (lt_add_one ‖u j (x₀, 0)‖)] with q hq using hq.le
  choose K hK0 hK using hub
  have hbin : ∀ j : ℕ, ∃ L ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖binom j t‖ ≤ L ∧
      ‖deriv (binom j) t‖ ≤ L := fun j => by
    have cb : ContDiff ℝ 1 (binom j : ℝ → ℝ) := contDiff_binom j
    obtain ⟨L₁, h₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      cb.continuous.continuousOn
    obtain ⟨L₂, h₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (cb.continuous_deriv le_rfl).continuousOn
    exact ⟨max (max L₁ L₂) 0, le_max_right _ _, fun t ht =>
      ⟨(h₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (h₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  choose L hL0 hL using hbin
  set K' : ℝ := ∑ j ∈ range (M - 1), L (j + 2) * K (j + 2) with hK'
  have hK'0 : 0 ≤ K' := sum_nonneg fun j _ => mul_nonneg (hL0 _) (hK0 _)
  have hall : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), ∀ j ∈ range (M + 1),
      orbitDiff (Ψ q.2) j q.1 = q.2 ^ j • u j q ∧ ‖u j q‖ ≤ K j :=
    (eventually_all_finset _).2 fun j hj =>
      (hue j (by simpa [Nat.lt_succ_iff] using hj)).and
        (hK j (by simpa [Nat.lt_succ_iff] using hj))
  refine ⟨max C₁ K', ?_⟩
  filter_upwards [hce, ht.eventually hce, eventually_scaled hb, ht.eventually (eventually_scaled hb),
    eventually_scaled hcV, hsmall, hall] with q h1 h2 h3 h4 h5 h6 h7 t ht
  have habs : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  -- the curve minus its chord
  have hsplit : ∀ t : ℝ, newtonCurve ℝ (Ψ q.2) M q.1 t = q.1 + t • (Ψ q.2 q.1 - q.1) +
      ∑ j ∈ range (M - 1), binom (j + 2) t • orbitDiff (Ψ q.2) (j + 2) q.1 := fun t => by
    unfold newtonCurve
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ']
    simp only [binom_zero, binom_one, orbitDiff, id, one_smul, zero_add, Nat.add_sub_cancel]
    abel
  have hterm : ∀ j ∈ range (M - 1), ‖orbitDiff (Ψ q.2) (j + 2) q.1‖ ≤ K (j + 2) * |q.2| ^ 2 :=
    fun j hj => by
      have hj' : j + 2 ∈ range (M + 1) := by simp at hj ⊢; omega
      obtain ⟨e1, e2⟩ := h7 _ hj'
      rw [e1, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul e2 ?_ (by positivity) (hK0 _)
      exact pow_le_pow_of_le_one (abs_nonneg _) h6.le (by omega)
  have hsum : ∀ g : ℕ → ℝ, (∀ j, ‖g j‖ ≤ L (j + 2)) →
      ‖∑ j ∈ range (M - 1), g j • orbitDiff (Ψ q.2) (j + 2) q.1‖ ≤ max C₁ K' * |q.2| ^ 2 :=
    fun g hg => by
      calc _ ≤ ∑ j ∈ range (M - 1), L (j + 2) * (K (j + 2) * |q.2| ^ 2) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
            rw [norm_smul]
            exact mul_le_mul (hg j) (hterm j hj) (norm_nonneg _) (hL0 _)
        _ = K' * |q.2| ^ 2 := by
            rw [hK', sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  refine ⟨by rw [h1]; exact h5 t habs, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact ((h4 t habs).2.1).trans (le_max_left _ _)
  · obtain ⟨hd, -, hb2⟩ := h4 t habs
    have d2 : HasDerivAt (fun t : ℝ => ((Ψ q.2 q.1, q.2), q.2 * t)) ((0 : E × ℝ), q.2) t := by
      simpa using (hasDerivAt_const t (Ψ q.2 q.1, q.2)).prodMk ((hasDerivAt_id t).const_mul q.2)
    have d3 := hd.hasFDerivAt.comp_hasDerivAt t d2
    rw [show newtonCurve ℝ (Ψ q.2) M (Ψ q.2 q.1) = fun t => c ((Ψ q.2 q.1, q.2), q.2 * t) from
      funext h2]
    have hD : deriv (fun t => c ((Ψ q.2 q.1, q.2), q.2 * t)) t = _ := d3.deriv
    rw [hD]
    have hn : ‖((0 : E × ℝ), q.2)‖ ≤ 1 := by
      rw [Prod.norm_def]; simpa using h6.le
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · rw [hsplit, show q.1 + t • (Ψ q.2 q.1 - q.1) +
        ∑ j ∈ range (M - 1), binom (j + 2) t • orbitDiff (Ψ q.2) (j + 2) q.1 - q.1 -
        t • (Ψ q.2 q.1 - q.1) =
        ∑ j ∈ range (M - 1), binom (j + 2) t • orbitDiff (Ψ q.2) (j + 2) q.1 by abel]
    exact hsum _ fun j => (hL (j + 2) t ht).1
  · have d : HasDerivAt (newtonCurve ℝ (Ψ q.2) M q.1) ((Ψ q.2 q.1 - q.1) +
        ∑ j ∈ range (M - 1), deriv (binom (j + 2)) t • orbitDiff (Ψ q.2) (j + 2) q.1) t := by
      rw [show newtonCurve ℝ (Ψ q.2) M q.1 = _ from funext hsplit]
      have e1 : HasDerivAt (fun t : ℝ => q.1 + t • (Ψ q.2 q.1 - q.1)) (Ψ q.2 q.1 - q.1) t := by
        simpa using ((hasDerivAt_id t).smul_const (Ψ q.2 q.1 - q.1)).const_add q.1
      refine HasDerivAt.fun_add e1 (HasDerivAt.fun_sum fun j _ => ?_)
      exact (((contDiff_binom (n := 1) (j + 2)).differentiable one_ne_zero t).hasDerivAt).smul_const
        _
    rw [d.deriv, add_sub_cancel_left]
    exact hsum _ fun j => (hL (j + 2) t ht).2

end Family

end Geomnum
