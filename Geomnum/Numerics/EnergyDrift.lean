/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ExactStep
import Geomnum.Numerics.InterpolationDefect
import Geomnum.Numerics.ModifiedEnergy
import Geomnum.Numerics.StepMap

/-!
# Energy of symplectic methods over long times

Let `dH = ω(f, ·)` for a constant antisymmetric `ω`, `f ∈ C^(2M+3)(U)`, and let the coefficients
satisfy `SymplecticCoef ω A b`. For numerical orbits `u 0, …, u N` in a compact `K ⊆ U`

  `|H(u n) - H(u 0)| ≤ C |h|^p + C n |h|^(M + 1)`   (`energy_drift_one`, `energy_drift_two`)

with `p = 1` for `∑ b i = 1`, and `p = 2` if also `∑ b i ∑ A i j = 1/2`. The energy error is
`O(h^p)` for `n |h| ≤ |h|^(p - M)`. Hairer, Lubich and Wanner, *Geometric Numerical Integration*,
Theorem IX.8.1, prove the analogue for analytic `H`.

The proof uses no modified vector field. The curve `γ_x` interpolates the points `Ψʲ(x)`,
`j ≤ M`, and `Ĥ(x) = (S(x) - ∫₀¹ ½ ω(γ_x, γ_x') dt) / h` with the generating function `S` of the
step changes by `O(h^(M + 1))` per step.
-/

open Finset Filter Metric Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

/-- Generating function of a step, a function of the initial point. -/
noncomputable def stepAction (ω : E →L[ℝ] E →L[ℝ] ℝ) (A : Fin s → Fin s → E →L[ℝ] E)
    (b : Fin s → ℝ) (f : E → E) (H : E → ℝ) (δ h : ℝ) (x : E) : ℝ :=
  h * ∑ i, b i * (1 / 2 * ω (ballStages A f δ h x i) (f (ballStages A f δ h x i)) + H (ballStages A f δ h x i))

/-- `h` times the modified energy. -/
noncomputable def modAction (ω : E →L[ℝ] E →L[ℝ] ℝ) (A : Fin s → Fin s → E →L[ℝ] E)
    (b : Fin s → ℝ) (f : E → E) (H : E → ℝ) (δ : ℝ) (M : ℕ) (h : ℝ) (x : E) : ℝ :=
  modEnergyAt ω (stepMap A b f δ h) (stepAction ω A b f H δ h) M x

/-- Local bounds along `K × {0}` are uniform. -/
theorem uniform_of_local {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {G g : X × ℝ → ℝ} (hg : ∀ q, 0 ≤ g q)
    (hloc : ∀ x ∈ K, ∃ C, ∀ᶠ q in 𝓝 (x, (0 : ℝ)), G q ≤ C * g q) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ x ∈ K, ∀ h, |h| < h₀ → G (x, h) ≤ C * g (x, h) := by
  refine hK.induction_on (p := fun S => ∃ C ≥ 0, ∃ h₀ > 0, ∀ x ∈ S, ∀ h, |h| < h₀ →
    G (x, h) ≤ C * g (x, h)) ⟨0, le_rfl, 1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨C, hC, h₀, hh₀, h⟩
    exact ⟨C, hC, h₀, hh₀, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨C, hC, h₀, hh₀, h⟩ ⟨C', hC', h₀', hh₀', h'⟩
    refine ⟨max C C', hC.trans (le_max_left _ _), min h₀ h₀', lt_min hh₀ hh₀', ?_⟩
    rintro x (hx | hx) t ht
    · exact (h x hx t (ht.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _))
    · exact (h' x hx t (ht.trans_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg _))
  · intro x hx
    obtain ⟨C, hC⟩ := hloc x hx
    rw [nhds_prod_eq] at hC
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hC
    obtain ⟨r, hr, hrQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
    refine ⟨{y | P y}, mem_nhdsWithin_of_mem_nhds hP, max C 0, le_max_right _ _, r, hr,
      fun y hy h hh => (hPQ hy (hrQ h (by simpa using hh))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _))⟩

section Local

variable {ω : E →L[ℝ] E →L[ℝ] ℝ} {A : Fin s → Fin s → E →L[ℝ] E}
  {b : Fin s → ℝ} {f : E → E} {H : E → ℝ} {U V : Set E} {δ h₀ m L : ℝ} {n : WithTop ℕ∞}

/-- The modified energy changes by at most the interpolation defect. -/
theorem modAction_step (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b) (hU : IsOpen U)
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f U) (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y)
    (R : IsStepRegion A f n U V δ h₀ m L) {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : |h| < h₀) {x : E}
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, newtonCurve ℝ (stepMap A b f δ h) M x t ∈ V) {ε B : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖orbitDefect (stepMap A b f δ) M (x, h) t‖ ≤ ε)
    (hR' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv (orbitDefect (stepMap A b f δ) M (x, h)) t‖ ≤ ε)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖newtonCurve ℝ (stepMap A b f δ h) M (stepMap A b f δ h x) t‖ ≤ B)
    (hB' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (newtonCurve ℝ (stepMap A b f δ h) M (stepMap A b f δ h x)) t‖ ≤ B) :
    |modAction ω A b f H δ M h (stepMap A b f δ h x) - modAction ω A b f H δ M h x| ≤
      1 / 2 * ‖ω‖ * (ε * (B + ε) + B * ε) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hex : ∀ y ∈ V, ∃ S' : E →L[ℝ] ℝ, HasFDerivAt (stepAction ω A b f H δ h) S' y ∧
      ∀ v, 1 / 2 * ω (stepMap A b f δ h y) (fderiv ℝ (stepMap A b f δ h) y v) - 1 / 2 * ω y v =
        S' v := fun y hy => by
    obtain ⟨Ψ', S', h1, h2, h3⟩ := step_exact (H' := fun y => ω (f y)) hω hA
      (Y := ballStages A f δ h) (x := y) (h := h) (H := H) (f := f)
      (by filter_upwards [R.isOpen.mem_nhds hy] with y' hy' using R.eqn y' hy' h hh)
      (fun i => (contDiffAt_pi.1 (R.contDiffAt_stages_left hy hh) i).differentiableAt hn0)
      (fun i => (R.contDiffAt_field hU hf hy hh i).differentiableAt hn0)
      (fun i => hH _ (R.ball y hy (R.mem y hy h hh i))) (fun i v => rfl)
    refine ⟨S', h2, fun v => ?_⟩
    have : fderiv ℝ (stepMap A b f δ h) y = Ψ' := HasFDerivAt.fderiv h1
    rw [this]; exact h3 v
  choose! S' hS1 hS2 using hex
  exact modEnergyAt_step R.isOpen
    (fun y hy => ((R.contDiffAt_stepMap_left hU hf b hy hh).of_le hn).contDiffWithinAt)
    hS1 hS2 hM hγ hR hR' hB hB'

/-- Distance of the modified energy from the energy. -/
theorem modAction_sub (hω : ∀ u v, ω u v = -ω v u) (R : IsStepRegion A f n U V δ h₀ m L)
    (hm0 : 0 ≤ m) {β : ℝ} (hβ : ∑ i, |b i| ≤ β) {M : ℕ} (hM : 1 ≤ M) {h : ℝ}
    (hh : |h| < h₀) (hh1 : |h| ≤ 1) {x : E} (hx : x ∈ V) {p : ℕ} (hp : p ≤ 2) {C₁ C₂ : ℝ}
    (hC₂ : 0 ≤ C₂)
    (hE : |∑ i, b i * (1 / 2 * ω (ballStages A f δ h x i) (f (ballStages A f δ h x i)) +
      H (ballStages A f δ h x i)) - 1 / 2 * ω x (∑ i, b i • f (ballStages A f δ h x i)) - H x| ≤
        C₁ * |h| ^ p)
    (hη : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖newtonCurve ℝ (stepMap A b f δ h) M x t - x -
      t • (stepMap A b f δ h x - x)‖ ≤ C₂ * |h| ^ 2)
    (hη' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv (newtonCurve ℝ (stepMap A b f δ h) M x) t -
      (stepMap A b f δ h x - x)‖ ≤ C₂ * |h| ^ 2) :
    |modAction ω A b f H δ M h x - h * H x| ≤
      (C₁ + ‖ω‖ * (2 * C₂ * (β * m) + C₂ ^ 2)) * |h| ^ (p + 1) := by
  set Ψ := stepMap A b f δ h with hΨ
  set Y := ballStages A f δ h x with hY
  set d := Ψ x - x with hd
  have hdeq : d = h • ∑ i, b i • f (Y i) := by rw [hd, hΨ]; simp [stepMap, hY]
  have hβ0 : 0 ≤ β := (sum_nonneg fun i _ => abs_nonneg _).trans hβ
  have hdn : ‖d‖ ≤ |h| * (β * m) := by
    rw [hdeq, norm_smul, Real.norm_eq_abs]; gcongr
    exact norm_weighted_le hβ hm0 fun i => R.bound x hx _ (R.mem x hx h hh i)
  have hact := action_chord hω (contDiff_newtonCurve (𝕜 := ℝ) Ψ M x) (x := x) (d := d)
    (by simpa using newtonCurve_nat (𝕜 := ℝ) Ψ (Nat.zero_le M) x)
    (by rw [hd]; simpa using newtonCurve_nat (𝕜 := ℝ) Ψ hM x) hη hη'
  have e : modAction ω A b f H δ M h x - h * H x =
      h * (∑ i, b i * (1 / 2 * ω (Y i) (f (Y i)) + H (Y i)) -
        1 / 2 * ω x (∑ i, b i • f (Y i)) - H x) -
      ((∫ t in (0 : ℝ)..1, 1 / 2 * ω (newtonCurve ℝ Ψ M x t) (deriv (newtonCurve ℝ Ψ M x) t)) -
        1 / 2 * ω x d) := by
    rw [hdeq, map_smul, smul_eq_mul]
    simp only [modAction, modEnergyAt, stepAction, ← hY, ← hΨ]
    ring
  have a0 : 0 ≤ |h| := abs_nonneg h
  have a3 : |h| ^ 3 ≤ |h| ^ (p + 1) := pow_le_pow_of_le_one a0 hh1 (by omega)
  have a4 : |h| ^ 4 ≤ |h| ^ (p + 1) := pow_le_pow_of_le_one a0 hh1 (by omega)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc _ ≤ |h| * (C₁ * |h| ^ p) +
        ‖ω‖ * (2 * (C₂ * |h| ^ 2) * (|h| * (β * m)) + (C₂ * |h| ^ 2) ^ 2) := by
        refine add_le_add (by gcongr) (hact.trans ?_)
        gcongr
    _ = C₁ * |h| ^ (p + 1) + ‖ω‖ * (2 * C₂ * (β * m) * |h| ^ 3 + C₂ ^ 2 * |h| ^ 4) := by ring
    _ ≤ C₁ * |h| ^ (p + 1) + ‖ω‖ * (2 * C₂ * (β * m) * |h| ^ (p + 1) + C₂ ^ 2 * |h| ^ (p + 1)) := by
        gcongr
    _ = _ := by ring

end Local

/-- From one modified energy to a bound on the energy error. -/
theorem energy_of_modified {X : Type*} {H Hm : X → ℝ} {K : Set X} {Ψ : X → X} {h a ε : ℝ} (hh : h ≠ 0)
    (h1 : ∀ x ∈ K, |Hm x - h * H x| ≤ a * |h|) (h2 : ∀ x ∈ K, |Hm (Ψ x) - Hm x| ≤ ε * |h|)
    {N : ℕ} {u : ℕ → X} (hu : ∀ n ≤ N, u n ∈ K) (hs : ∀ n < N, u (n + 1) = Ψ (u n)) {n : ℕ}
    (hn : n ≤ N) : |H (u n) - H (u 0)| ≤ 2 * a + n * ε := by
  have key : ∀ n ≤ N, |Hm (u n) - Hm (u 0)| ≤ n * (ε * |h|) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have e1 := h2 (u n) (hu n (by omega))
      rw [← hs n (by omega)] at e1
      have := abs_sub_le (Hm (u (n + 1))) (Hm (u n)) (Hm (u 0))
      push_cast
      linarith [ih (by omega)]
  have hpos : 0 < |h| := abs_pos.2 hh
  refine le_of_mul_le_mul_right ?_ hpos
  have e : |H (u n) - H (u 0)| * |h| = |h * H (u n) - h * H (u 0)| := by
    rw [← mul_sub, abs_mul, mul_comm]
  rw [e]
  have b1 := h1 _ (hu n hn)
  have b2 := h1 _ (hu 0 (Nat.zero_le _))
  have b3 := key n hn
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> nlinarith

section Global

variable [FiniteDimensional ℝ E] {ω : E →L[ℝ] E →L[ℝ] ℝ} {A : Fin s → Fin s → E →L[ℝ] E}
  {b : Fin s → ℝ} {f : E → E} {H : E → ℝ} {U K : Set E}

/-- Numerical orbits in `K` with steps `h`, stages within `δ` of the step's initial point. -/
def IsOrbit (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (K : Set E) (δ h : ℝ)
    (N : ℕ) (u : ℕ → E) : Prop :=
  (∀ n ≤ N, u n ∈ K) ∧ ∀ n < N, IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1))

theorem energy_drift_aux (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hU : IsOpen U) (hK : IsCompact K) {M : ℕ} (hM : 1 ≤ M)
    (hf : ContDiffOn ℝ (2 * M + 3 : ℕ) f U) (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) {V : Set E}
    (hKV : K ⊆ V) {δ h₀ m L : ℝ} (hδ : 0 < δ) (hh₀ : 0 < h₀) (hm0 : 0 ≤ m)
    (R : IsStepRegion A f (2 * M + 3 : ℕ) U V δ h₀ m L) {p : ℕ} (hp : p ≤ 2) {C₁ : ℝ}
    (hE : ∀ x ∈ V, ∀ h, |h| < h₀ →
      |∑ i, b i * (1 / 2 * ω (ballStages A f δ h x i) (f (ballStages A f δ h x i)) +
        H (ballStages A f δ h x i)) - 1 / 2 * ω x (∑ i, b i • f (ballStages A f δ h x i)) - H x| ≤
          C₁ * |h| ^ p) :
    ∃ C, ∃ h₁ > 0, ∀ h, h ≠ 0 → |h| < h₁ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| ^ p + C * n * |h| ^ (M + 1) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hn1 : (1 : WithTop ℕ∞) ≤ (2 * M + 3 : ℕ) := by norm_cast; omega
  have hsmall : ∀ r > 0, ∀ x : E, ∀ᶠ q in 𝓝 (x, (0 : ℝ)), |q.2| < r := fun r hr x => by
    have : ContinuousAt (fun q : E × ℝ => |q.2|) (x, 0) := by fun_prop
    exact this.eventually_lt_const (by simpa using hr)
  have hΨ : ∀ x ∈ K, ContDiffAt ℝ (2 * M + 3 : ℕ)
      (fun q : E × ℝ => stepMap A b f δ q.2 q.1) (x, 0) := fun x hx =>
    R.contDiffAt_stepMap hU hf b (hKV hx) (by simpa using hh₀)
  have hid : ∀ x : E, ∀ᶠ y in 𝓝 x, stepMap A b f δ 0 y = y := fun x =>
    Eventually.of_forall fun y => stepMap_zero A b f δ y
  have hβ : (0 : ℝ) ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨D₁, hD₁0, r₁, hr₁, hD₁⟩ := uniform_of_local hK (g := fun q => |q.2| ^ (M + 2))
    (G := fun q => |modAction ω A b f H δ M q.2 (stepMap A b f δ q.2 q.1) -
      modAction ω A b f H δ M q.2 q.1|) (fun q => by positivity) fun x hx => by
    obtain ⟨C, hC⟩ := defect_bound (hΨ x hx) (hid x)
    obtain ⟨B, hB⟩ := curve_bounds hM (hΨ x hx) (hid x) (R.isOpen.mem_nhds (hKV hx))
    refine ⟨1 / 2 * ‖ω‖ * (2 * |C| * |B| + |C| ^ 2), ?_⟩
    filter_upwards [hC, hB, hsmall h₀ hh₀ x, hsmall 1 one_pos x] with q h1 h2 h3 h4
    have hCC : C * |q.2| ^ (M + 2) ≤ |C| * |q.2| ^ (M + 2) := by gcongr; exact le_abs_self C
    have := modAction_step (H := H) hω hA hU hn1 hf hH R hM h3 (x := q.1)
      (ε := |C| * |q.2| ^ (M + 2)) (B := |B|) (fun t ht => (h2 t ht).1)
      (fun t ht => ((h1 t ht).1).trans hCC) (fun t ht => ((h1 t ht).2).trans hCC)
      (fun t ht => ((h2 t ht).2.1).trans (le_abs_self B))
      (fun t ht => ((h2 t ht).2.2.1).trans (le_abs_self B))
    refine this.trans ?_
    have hw : |q.2| ^ (M + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) h4.le
    have hw0 : 0 ≤ |q.2| ^ (M + 2) := by positivity
    rw [mul_assoc (1 / 2 * ‖ω‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : |C| ^ 2 * |q.2| ^ (M + 2) * |q.2| ^ (M + 2) ≤ |C| ^ 2 * |q.2| ^ (M + 2) :=
      mul_le_of_le_one_right (by positivity) hw
    nlinarith
  obtain ⟨D₂, hD₂0, r₂, hr₂, hD₂⟩ := uniform_of_local hK (g := fun q => |q.2| ^ (p + 1))
    (G := fun q => |modAction ω A b f H δ M q.2 q.1 - q.2 * H q.1|)
    (fun q => by positivity) fun x hx => by
    obtain ⟨B, hB⟩ := curve_bounds hM (hΨ x hx) (hid x) (R.isOpen.mem_nhds (hKV hx))
    refine ⟨C₁ + ‖ω‖ * (2 * |B| * ((∑ i, |b i|) * m) + |B| ^ 2), ?_⟩
    have hV : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), q.1 ∈ V :=
      continuousAt_fst.eventually (R.isOpen.mem_nhds (hKV hx))
    filter_upwards [hB, hsmall h₀ hh₀ x, hsmall 1 one_pos x, hV] with q h2 h3 h4 h5
    have hBB : B * |q.2| ^ 2 ≤ |B| * |q.2| ^ 2 := by gcongr; exact le_abs_self B
    exact modAction_sub hω R hm0 le_rfl hM h3 h4.le h5 hp (abs_nonneg B)
      (hE q.1 h5 q.2 h3) (fun t ht => ((h2 t ht).2.2.2.1).trans hBB)
      (fun t ht => ((h2 t ht).2.2.2.2).trans hBB)
  refine ⟨max (2 * D₂) D₁, min (min h₀ (δ / ((∑ i, |b i|) * m + 1))) (min r₁ r₂),
    lt_min (lt_min hh₀ (div_pos hδ (by positivity))) (lt_min hr₁ hr₂), fun h hne hh => ?_⟩
  have hh0 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hhs := hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh1 := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun x hx => ⟨R.ball x (hKV hx), _,
    R.ball x (hKV hx) (R.stepMap_mem b hm0 hδ (hKV hx) hh0 hhs), R.isStep (hKV hx) hh0⟩, fun N u hu n hn => ?_⟩
  have := energy_of_modified (H := H) (Hm := modAction ω A b f H δ M h) (a := D₂ * |h| ^ p)
    (ε := D₁ * |h| ^ (M + 1)) hne
    (fun x hx => (hD₂ x hx h hh2).trans (by show D₂ * |h| ^ (p + 1) ≤ _; rw [pow_succ, mul_assoc]))
    (fun x hx => (hD₁ x hx h hh1).trans (by
      show D₁ * |h| ^ (M + 2) ≤ _; rw [pow_succ |h| (M + 1), mul_assoc]))
    hu.1 (fun n hn => R.eq_stepMap (hKV (hu.1 n hn.le)) hh0 (hu.2 n hn)) hn
  refine this.trans ?_
  have g1 : 2 * (D₂ * |h| ^ p) ≤ max (2 * D₂) D₁ * |h| ^ p := by
    rw [← mul_assoc]; gcongr; exact le_max_left _ _
  have g2 : (n : ℝ) * (D₁ * |h| ^ (M + 1)) ≤ max (2 * D₂) D₁ * n * |h| ^ (M + 1) := by
    rw [mul_comm (max _ _) (n : ℝ), mul_assoc]; gcongr; exact le_max_right _ _
  exact add_le_add g1 g2

/-- **Energy over long times, order one.** -/
theorem energy_drift_one (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hb : ∑ i, b i = 1) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {M : ℕ} (hM : 1 ≤ M)
    (hf : ContDiffOn ℝ (2 * M + 3 : ℕ) f U) (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) :
    ∃ δ > 0, ∃ C, ∃ h₀ > 0, ∀ h, h ≠ 0 → |h| < h₀ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| + C * n * |h| ^ (M + 1) := by
  obtain ⟨V, hKV, δ, hδ, h₀, hh₀, m, hm0, L, hL0, R⟩ :=
    exists_stepMap A hU hK hKU (n := (2 * M + 3 : ℕ)) (by norm_cast; omega) hf
  have hα : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  refine ⟨δ, hδ, ?_⟩
  simpa only [pow_one] using energy_drift_aux (p := 1)
    (C₁ := (∑ i, |b i|) * (2 * ‖ω‖ * (∑ i, ∑ j, ‖A i j‖) * m ^ 2)) hω hA hU hK hM hf hH hKV hδ hh₀
    hm0 R (by norm_num) fun x hx h hh =>
    (stage_energy_one hδ.le (fun y hy => hH y (R.ball x hx hy)) hm0 (R.bound x hx) hα0 hα le_rfl hb
      (R.mem x hx h hh) (R.eqn x hx h hh)).trans (le_of_eq (by ring))

/-- **Energy over long times, order two.** -/
theorem energy_drift_two (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hb : ∑ i, b i = 1) (hbA : ∀ v, ∑ i, b i • ∑ j, A i j v = (1 / 2 : ℝ) • v) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {M : ℕ} (hM : 1 ≤ M)
    (hf : ContDiffOn ℝ (2 * M + 3 : ℕ) f U) (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) :
    ∃ δ > 0, ∃ C, ∃ h₀ > 0, ∀ h, h ≠ 0 → |h| < h₀ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| ^ 2 + C * n * |h| ^ (M + 1) := by
  obtain ⟨V, hKV, δ, hδ, h₀, hh₀, m, hm0, L, hL0, R⟩ :=
    exists_stepMap A hU hK hKU (n := (2 * M + 3 : ℕ)) (by norm_cast; omega) hf
  have hα : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  refine ⟨δ, hδ, ?_⟩
  exact energy_drift_aux (p := 2)
    (C₁ := (∑ i, |b i|) * (3 * ‖ω‖ * L * (∑ i, ∑ j, ‖A i j‖) ^ 2 * m ^ 2)) hω hA hU hK hM hf hH hKV
    hδ hh₀ hm0 R le_rfl fun x hx h hh =>
    (stage_energy_two hω hδ.le (fun y hy => hH y (R.ball x hx hy)) hm0 (R.bound x hx) hL0
      (R.lipschitz x hx) hα0 hα le_rfl hb hbA (R.mem x hx h hh) (R.eqn x hx h hh)).trans
      (le_of_eq (by ring))

end Global

end Geomnum
