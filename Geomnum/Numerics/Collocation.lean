/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.SmoothDependence
import Geomnum.Numerics.RungeKuttaFour
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Order of collocation methods

A collocation method has distinct nodes `c i ∈ [0, 1]`, coefficients `a i j` and weights `b i` with

  `C(s)`: `∑ j, a i j c_jᵏ = c_iᵏ⁺¹/(k+1)` for `k < s`,  `B(p)`: `∑ i, b i c_iᵏ = 1/(k+1)` for `k < p`,

where `s ≤ p` is the number of stages. Its order is the order `p` of the quadrature
(`collocation_convergence`), so the `s`-stage Gauss method has order `2s`:
`gauss2_convergence`, `gauss3_convergence` and `gauss4_convergence` for `s = 2, 3, 4`.

Proof. Let `u` be the polynomial of degree `s` with `u(0) = x`, `u(c_i h) = Y i`, `u'(c_i h) = f(Y i)`, and `Φ` the
flow of `f`. Then `g(t) = Φ(u(t), h - t)` leads from the exact value `g(0)` to the numerical value `g(h)`, and
`g'(c_i h) = 0` at all nodes. The quadrature error of `∫ g'` is therefore the local error, `O(hᵖ⁺¹)`. The derivatives
of `g` are bounded because those of `u` are (`node_polynomial_bound`).
-/

open Set Metric Finset Topology
open scoped ContDiff Nat

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor's formula for a chain `d₀, d₁ = d₀', …` with `‖dₙ‖ ≤ D` on `[0, h]`. -/
theorem taylor_chain {n : ℕ} : ∀ {d : ℕ → ℝ → E} {h D : ℝ},
    (∀ k < n, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) τ) (Icc 0 h) τ) →
    (∀ τ ∈ Icc 0 h, ‖d n τ‖ ≤ D) → ∀ τ ∈ Icc 0 h,
    ‖d 0 τ - ∑ k ∈ range n, (τ ^ k / k ! : ℝ) • d k 0‖ ≤ D * h ^ n := by
  induction n with
  | zero => intro d h D _ hD τ hτ; simpa using hD τ hτ
  | succ n ih =>
    intro d h D hd hD τ hτ
    have hh : 0 ≤ h := hτ.1.trans hτ.2
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD τ hτ)
    have i1 := ih (d := fun k => d (k + 1)) (fun k hk => hd (k + 1) (by omega)) hD
    have key := chain_step (g := fun τ => d 0 τ - ∑ k ∈ range (n + 1), (τ ^ k / k ! : ℝ) • d k 0)
      (g' := fun τ => d 1 τ - ∑ k ∈ range n, (τ ^ k / k ! : ℝ) • d (k + 1) 0) (h := h) (R := D * h ^ n)
      (fun σ hσ => by
        refine (hd 0 (by omega) σ hσ).sub ?_
        have e : (fun τ : ℝ => ∑ k ∈ range (n + 1), (τ ^ k / k ! : ℝ) • d k 0) =
            fun τ : ℝ => ∑ k ∈ range n, (τ ^ (k + 1) / (k + 1)! : ℝ) • d (k + 1) 0 + d 0 0 := by
          funext τ; rw [sum_range_succ']; simp
        rw [e]
        refine HasDerivWithinAt.add_const _ (HasDerivWithinAt.fun_sum fun k _ => ?_)
        have h1 := (((hasDerivAt_pow (k + 1) σ).div_const ((k + 1)! : ℝ)).smul_const (d (k + 1) 0)).hasDerivWithinAt
          (s := Icc 0 h)
        refine h1.congr_deriv ?_
        congr 1
        rw [Nat.factorial_succ]; push_cast
        have : (k ! : ℝ) ≠ 0 := by positivity
        field_simp) (by simp [sum_range_succ']) i1 (by positivity) hτ
    calc _ ≤ _ := key
      _ = _ := by ring

/-- **Quadrature error.** Weights `w` with nodes `c` integrate powers below `q` over `[0, θ]` exactly. -/
theorem quadrature_error {s q : ℕ} {w c : Fin s → ℝ} {θ : ℝ} (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hw : ∀ k < q, ∑ i, w i * c i ^ k = θ ^ (k + 1) / (k + 1)) {d : ℕ → ℝ → E}
    {h D : ℝ} (hh : 0 ≤ h)
    (hd : ∀ k < q + 1, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) τ) (Icc 0 h) τ)
    (hD : ∀ τ ∈ Icc 0 h, ‖d (q + 1) τ‖ ≤ D) :
    ‖h • ∑ i, w i • d 1 (c i * h) - (d 0 (θ * h) - d 0 0)‖ ≤ (1 + ∑ i, |w i|) * D * h ^ (q + 1) := by
  have hm : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x * h ∈ Icc 0 h := fun hx =>
    ⟨mul_nonneg hx.1 hh, mul_le_of_le_one_left hh hx.2⟩
  have t0 := taylor_chain hd hD _ (hm hθ)
  have t1 := taylor_chain (d := fun k => d (k + 1)) (fun k hk => hd (k + 1) (by omega)) hD
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (left_mem_Icc.2 hh))
  have e : h • ∑ i, w i • ∑ k ∈ range q, ((c i * h) ^ k / k ! : ℝ) • d (k + 1) 0 =
      ∑ k ∈ range (q + 1), ((θ * h) ^ k / k ! : ℝ) • d k 0 - d 0 0 := by
    rw [sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, add_sub_cancel_right]
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_smul]
    congr 1
    have h1 := hw k (mem_range.1 hk)
    have : ∑ i, h * (w i * ((c i * h) ^ k / k !)) = h ^ (k + 1) / k ! * ∑ i, w i * c i ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_pow]; ring
    rw [this, h1, Nat.factorial_succ]
    have : (k ! : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have split : h • ∑ i, w i • d 1 (c i * h) - (d 0 (θ * h) - d 0 0) =
      h • ∑ i, w i • (d 1 (c i * h) - ∑ k ∈ range q, ((c i * h) ^ k / k ! : ℝ) • d (k + 1) 0) -
        (d 0 (θ * h) - ∑ k ∈ range (q + 1), ((θ * h) ^ k / k ! : ℝ) • d k 0) := by
    simp only [smul_sub, sum_sub_distrib] at e ⊢
    rw [e]; abel
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  have n1 : ‖h • ∑ i, w i • (d 1 (c i * h) - ∑ k ∈ range q, ((c i * h) ^ k / k ! : ℝ) • d (k + 1) 0)‖ ≤
      h * ∑ i, |w i| * (D * h ^ q) := by
    rw [norm_smul, Real.norm_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)) hh
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (t1 _ (hm (hc i))) (abs_nonneg _)
  refine (add_le_add n1 t0).trans (le_of_eq ?_)
  rw [← sum_mul]; ring

/-- Coefficients of the integrated Lagrange polynomials `∫₀ᵗ ℓ_j = ∑ k, β j k tᵏ⁺¹`. -/
theorem exists_lagrange_coef {s p : ℕ} {a : Fin s → Fin s → ℝ} {b c : Fin s → ℝ} (hc : Function.Injective c)
    (hC : ∀ i, ∀ k < s, ∑ j, a i j * c j ^ k = c i ^ (k + 1) / (k + 1))
    (hB : ∀ k < p, ∑ i, b i * c i ^ k = 1 / (k + 1)) (hsp : s ≤ p) :
    ∃ β : Fin s → Fin s → ℝ, (∀ i j, ∑ k, β j k * c i ^ (k.1 + 1) = a i j) ∧ (∀ j, ∑ k, β j k = b j) ∧
      (∀ i j, ∑ k, β j k * ((k.1 + 1) * c i ^ k.1) = if i = j then 1 else 0) ∧
      ∀ k m : Fin s, ∑ j, β j k * c j ^ m.1 = if k = m then 1 / ((k.1 : ℝ) + 1) else 0 := by
  classical
  set M := Matrix.vandermonde c with hM
  have hdet : IsUnit M.det := (Matrix.det_vandermonde_ne_zero_iff.2 hc).isUnit
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hdet
  have e1 : ∀ i j, ∑ k : Fin s, c i ^ k.1 * M⁻¹ k j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun h1 i) j
    simpa [Matrix.mul_apply, hM, Matrix.vandermonde_apply, Matrix.one_apply] using this
  have pos : ∀ k : Fin s, ((k.1 : ℝ) + 1) ≠ 0 := fun k => by positivity
  -- weights that are exact on powers below `s` are integrals of the Lagrange polynomials
  have ex : ∀ (w : Fin s → ℝ) (θ : ℝ), (∀ k < s, ∑ j, w j * c j ^ k = θ ^ (k + 1) / (k + 1)) →
      ∀ j, ∑ k : Fin s, M⁻¹ k j / (k.1 + 1) * θ ^ (k.1 + 1) = w j := fun w θ hw j => by
    calc _ = ∑ k : Fin s, (∑ l, w l * c l ^ k.1) * M⁻¹ k j := sum_congr rfl fun k _ => by
          rw [hw k k.2]; ring
      _ = ∑ l, w l * ∑ k : Fin s, c l ^ k.1 * M⁻¹ k j := by
          simp only [sum_mul, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
      _ = w j := by simp [e1]
  refine ⟨fun j k => M⁻¹ k j / (k.1 + 1), fun i j => ex (a i) (c i) (hC i) j, fun j => ?_, fun i j => ?_,
    fun k m => ?_⟩
  · simpa using ex b 1 (fun k hk => by rw [hB k (hk.trans_le hsp), one_pow]) j
  · rw [← e1 i j]
    refine sum_congr rfl fun k _ => ?_
    have := pos k
    field_simp
  · have := congrFun (congrFun h2 k) m
    simp only [Matrix.mul_apply, hM, Matrix.vandermonde_apply, Matrix.one_apply] at this
    calc _ = (∑ j, M⁻¹ k j * c j ^ m.1) / (k.1 + 1) := by
          rw [sum_div]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; split <;> simp

/-- **Smooth local flow** `Φ(x, τ)` with `∂ₓΦ f(x) = ∂_τΦ`. -/
theorem exists_smooth_flow [CompleteSpace E] {f : E → E} {U : Set E} {n : ℕ} (hn : n ≠ 0) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ Φ : E × ℝ → E, (∀ x ∈ ball x₀ r, ∀ τ ∈ ball (0 : ℝ) r, ContDiffAt ℝ n Φ (x, τ)) ∧
      (∀ x ∈ ball x₀ r, Φ (x, 0) = x) ∧
      (∀ y : ℝ → E, ∀ τ, 0 ≤ τ → τ < r → y 0 ∈ ball x₀ r →
        (∀ t ∈ Icc 0 τ, HasDerivWithinAt y (f (y t)) (Icc 0 τ) t ∧ y t ∈ U) → y τ = Φ (y 0, τ)) ∧
      ∀ x ∈ ball x₀ r, ∀ τ, 0 ≤ τ → τ < r → fderiv ℝ Φ (x, τ) (f x, -1) = 0 := by
  have hnω : ((n : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  obtain ⟨ε, hε, Φ, hΦ, huniq⟩ := exists_local_flow hnω (by exact_mod_cast ENat.natCast_ne_top n) hU hf hx₀
  -- solutions through nearby points, on a common time interval and inside `U`
  have hf1 : ContDiffAt ℝ 1 f x₀ := (hf.contDiffAt (hU.mem_nhds hx₀)).of_le hn1
  obtain ⟨K, S, hS, hK⟩ := hf1.exists_lipschitzOnWith
  have hS' : S ∩ U ∩ {z | ‖f z‖ < ‖f x₀‖ + 1} ∈ 𝓝 x₀ := Filter.inter_mem (Filter.inter_mem hS (hU.mem_nhds hx₀))
    (hf1.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨ρ, hρ, hρS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS'
  obtain ⟨B, hB⟩ : ∃ q : NNReal, (q : ℝ) = ‖f x₀‖ + 1 := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨ρ₁, hρ₁⟩ : ∃ q : NNReal, (q : ℝ) = ρ := ⟨⟨_, hρ.le⟩, rfl⟩
  obtain ⟨ρ₂, hρ₂⟩ : ∃ q : NNReal, (q : ℝ) = ρ / 2 := ⟨⟨_, by positivity⟩, rfl⟩
  have hB0 : (0 : ℝ) < B := by rw [hB]; positivity
  set η : ℝ := ρ / 2 / B with hη
  have hη0 : 0 < η := by positivity
  have sol : ∀ x ∈ ball x₀ (ρ / 2), ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc (-η) η,
      HasDerivWithinAt α (f (α t)) (Icc (-η) η) t ∧ α t ∈ U := fun x hx => by
    have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη0.le⟩
    have hpl : IsPicardLindelof (fun _ => f) (⟨0, h0⟩ : Icc (-η) η) x₀ ρ₁ ρ₂ B K :=
      { lipschitzOnWith := fun _ _ => hK.mono fun z hz => (hρS (hρ₁ ▸ hz)).1.1
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ z hz => hB ▸ le_of_lt (hρS (hρ₁ ▸ hz)).2
        mul_max_le := by
          rw [hρ₁, hρ₂]
          rw [sub_zero, zero_sub, neg_neg, max_self, hη]
          field_simp; norm_num }
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (hρ₂.symm ▸ ball_subset_closedBall hx)
    have hmem : ∀ t, α.compProj t ∈ closedBall x₀ ρ := fun t => hρ₁ ▸ α.compProj_mem_closedBall hpl.mul_max_le
    refine ⟨α.compProj, ?_, fun t ht => ⟨?_, (hρS (hmem t)).1.2⟩⟩
    · have : α.compProj ((⟨0, h0⟩ : Icc (-η) η) : ℝ) = x := by
        rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
      exact this
    · refine (ODE.hasDerivWithinAt_picard_Icc h0 hpl.continuousOn_uncurry α.continuous_compProj.continuousOn
        (fun _ _ => hρ₁.symm ▸ hmem _) x ht).congr_of_mem (fun t' ht' => ?_) ht
      nth_rw 1 [← hα]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  set r := min ε (min (ρ / 2) η)
  have r1 : r ≤ ε := min_le_left _ _
  have r2 : r ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, lt_min hε (lt_min (by positivity) hη0), Φ, fun x hx τ hτ =>
    hΦ x (ball_subset_ball r1 hx) τ (ball_subset_ball r1 hτ), fun x hx => ?_, fun y τ h0 hτ hy0 hy => ?_,
    fun x hx τ h0 hτ => ?_⟩
  · obtain ⟨α, hα0, hα⟩ := sol x (ball_subset_ball r2 hx)
    have := huniq x (ball_subset_ball r1 hx) 0 (mem_ball_self hε) α 0 hα0 fun t ht => by
      obtain rfl : t = 0 := by simpa using ht
      exact ⟨(hα 0 ⟨by linarith, hη0.le⟩).1.mono (by simp [hη0.le]), (hα 0 ⟨by linarith, hη0.le⟩).2⟩
    rw [← this, add_zero, hα0]
  · have := huniq (y 0) (ball_subset_ball r1 hy0) τ
      (by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg h0]; linarith) y 0 rfl (by
        rwa [zero_add, uIcc_of_le h0])
    rwa [zero_add] at this
  · obtain ⟨α, hα0, hα⟩ := sol x (ball_subset_ball r2 hx)
    have hτε : τ ∈ ball (0 : ℝ) ε := by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg h0]; linarith
    have dα : HasDerivAt α (f x) 0 := by
      have := (hα 0 ⟨by linarith, hη0.le⟩).1.hasDerivAt (Icc_mem_nhds (by linarith) hη0)
      rwa [hα0] at this
    have dc : HasDerivAt (fun σ => ((α σ, τ - σ) : E × ℝ)) (f x, -1) 0 :=
      dα.prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub τ)
    have dΦ : HasFDerivAt Φ (fderiv ℝ Φ (x, τ)) (α 0, τ - 0) := by
      rw [hα0, sub_zero]
      exact ((hΦ x (ball_subset_ball r1 hx) τ hτε).differentiableAt hnω).hasFDerivAt
    have d1 := dΦ.comp_hasDerivAt (0 : ℝ) dc
    have hev : (Φ ∘ fun σ => ((α σ, τ - σ) : E × ℝ)) =ᶠ[𝓝 0] fun _ => α τ := by
      have c1 : ∀ᶠ σ in 𝓝 (0 : ℝ), α σ ∈ ball x₀ ε := dα.continuousAt.eventually (isOpen_ball.mem_nhds (by
        rw [hα0]; exact ball_subset_ball r1 hx))
      have c2 : ∀ᶠ σ in 𝓝 (0 : ℝ), τ - σ ∈ ball (0 : ℝ) ε :=
        (continuous_const.sub continuous_id).continuousAt.eventually
          (isOpen_ball.mem_nhds (by change τ - 0 ∈ _; rwa [sub_zero]))
      have c3 : ∀ᶠ σ in 𝓝 (0 : ℝ), σ ∈ Icc (-η) η := Icc_mem_nhds (by linarith) hη0
      filter_upwards [c1, c2, c3] with σ h1 h2 h3
      have hsub : uIcc σ (σ + (τ - σ)) ⊆ Icc (-η) η := by
        rw [add_sub_cancel]; exact uIcc_subset_Icc h3 ⟨by linarith, by linarith⟩
      have := huniq (α σ) h1 (τ - σ) h2 α σ rfl fun t ht => ⟨(hα t (hsub ht)).1.mono hsub, (hα t (hsub ht)).2⟩
      rw [add_sub_cancel] at this
      exact this.symm
    exact d1.unique ((hasDerivAt_const (0 : ℝ) (α τ)).congr_of_eventuallyEq hev)

/-- Derivatives in `t` of `F(t, q)` and their bound on a compact set. -/
theorem exists_time_derivatives {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : ℝ × P → E}
    {O : Set (ℝ × P)} (hO : IsOpen O) {n : ℕ} (hF : ContDiffOn ℝ n F O) {K : Set (ℝ × P)} (hK : IsCompact K)
    (hKO : K ⊆ O) : ∃ d : ℕ → ℝ × P → E, d 0 = F ∧
      (∀ k < n, ∀ t q, (t, q) ∈ O → HasDerivAt (fun t => d k (t, q)) (d (k + 1) (t, q)) t) ∧
      ∃ D, 0 ≤ D ∧ ∀ k ≤ n, ∀ z ∈ K, ‖d k z‖ ≤ D := by
  let d : ℕ → ℝ × P → E := fun k => Nat.rec F (fun _ G z => fderiv ℝ G z (1, 0)) k
  have smooth : ∀ k m : ℕ, k + m = n → ContDiffOn ℝ m (d k) O := fun k => by
    induction k with
    | zero => intro m hm; obtain rfl : m = n := by omega
              exact hF
    | succ k ih =>
      intro m hm
      exact ((ih (m + 1) (by omega)).fderiv_of_isOpen hO (by norm_cast)).clm_apply contDiffOn_const
  have bd : ∀ k ≤ n, ∃ C, ∀ z ∈ K, ‖d k z‖ ≤ C := fun k hk =>
    hK.exists_bound_of_continuousOn ((smooth k (n - k) (by omega)).continuousOn.mono hKO)
  choose! C hC using bd
  refine ⟨d, rfl, fun k hk t q hz => ?_, ∑ k ∈ range (n + 1), |C k|, sum_nonneg fun _ _ => abs_nonneg _,
    fun k hk z hz => ((hC k hk z hz).trans (le_abs_self _)).trans
      (single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega)))⟩
  have h1 := (((smooth k (n - k) (by omega)).contDiffAt (hO.mem_nhds hz)).differentiableAt
    (by exact_mod_cast (by omega : n - k ≠ 0))).hasFDerivAt
  exact h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t q))

/-- **Local error.** Near `x₀` the error of one step is at most `C hᵖ⁺¹`, uniformly in the starting point. -/
theorem collocation_local [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {s p : ℕ} {a : Fin s → Fin s → ℝ}
    {b c : Fin s → ℝ} (hc : Function.Injective c) (hc01 : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (hC : ∀ i, ∀ k < s, ∑ j, a i j * c j ^ k = c i ^ (k + 1) / (k + 1))
    (hB : ∀ k < p, ∑ i, b i * c i ^ k = 1 / (k + 1)) (hsp : s ≤ p) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (p + 1 : ℕ) f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ h₀ > 0, ∃ C ≥ 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ y : ℝ → E,
      (∀ t ∈ Icc 0 h, HasDerivWithinAt y (f (y t)) (Icc 0 h) t) → (∀ t ∈ Icc 0 h, y t ∈ ball x₀ r) →
      ∀ Y : Fin s → E, (∀ i, Y i ∈ ball x₀ r) → (∀ i, Y i = y 0 + h • ∑ j, a i j • f (Y j)) →
      ‖y 0 + h • ∑ i, b i • f (Y i) - y h‖ ≤ C * h ^ (p + 1) := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.proper_real E
  obtain ⟨β, β1, β2, β3, β4⟩ := exists_lagrange_coef hc hC hB hsp
  obtain ⟨r₁, hr₁, Φ, hΦ, hΦ0, hΦy, hΦf⟩ := exists_smooth_flow (n := p + 1) (by omega) hU hf hx₀
  have hf1 : ContDiffAt ℝ 1 f x₀ := (hf.contDiffAt (hU.mem_nhds hx₀)).of_le (by exact_mod_cast (by omega : 1 ≤ p + 1))
  obtain ⟨L, S, hS, hL⟩ := hf1.exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hr₂S⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hS (hU.mem_nhds hx₀))
  set r : ℝ := min r₁ r₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrr₁ : 2 * r ≤ r₁ := by rw [hr]; linarith [min_le_left r₁ r₂]
  have hrr₂ : 2 * r ≤ r₂ := by rw [hr]; linarith [min_le_right r₁ r₂]
  have sub1 : closedBall x₀ r ⊆ ball x₀ r₁ := closedBall_subset_ball (by linarith)
  have sub2 : ball x₀ r ⊆ S ∩ U := (ball_subset_ball (by linarith)).trans hr₂S
  -- time derivatives of the flow
  set O₁ : Set (ℝ × E) := ball (0 : ℝ) r₁ ×ˢ ball x₀ r₁
  have hO₁ : IsOpen O₁ := isOpen_ball.prod isOpen_ball
  have hF₁ : ContDiffOn ℝ (p + 1 : ℕ) (fun z : ℝ × E => Φ (z.2, z.1)) O₁ := fun z hz =>
    ((hΦ z.2 hz.2 z.1 hz.1).comp z (contDiff_snd.prodMk contDiff_fst).contDiffAt).contDiffWithinAt
  obtain ⟨d, hd0, hd, D, hD0, hD⟩ := exists_time_derivatives hO₁ hF₁
    (isCompact_Icc.prod (isCompact_closedBall x₀ r) : IsCompact (Icc (0 : ℝ) r ×ˢ closedBall x₀ r))
    (prod_mono (fun t ht => by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; linarith [ht.2]) sub1)
  set α : ℝ := ∑ i, ∑ j, |a i j| with hα
  have hα0 : 0 ≤ α := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hαi : ∀ i, ∑ j, |a i j| ≤ α := fun i =>
    single_le_sum (f := fun i => ∑ j, |a i j|) (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i)
  set βs : ℝ := ∑ j, ∑ k, |β j k| with hβs
  have hβ0 : 0 ≤ βs := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  -- bound of the coefficients of the node polynomial
  set R : ℝ := L * (2 * ((1 + α) * D)) + D with hR
  have hR0 : 0 ≤ R := by positivity
  set V : ℝ := D + βs * R with hV
  have hV0 : 0 ≤ V := by positivity
  -- the curve `g` and its time derivatives, uniformly in all parameters
  let u : ℝ × (E × (Fin s → E) × ℝ) → E := fun z => z.2.1 + ∑ k : Fin s, z.1 ^ (k.1 + 1) • z.2.2.1 k
  have hu : ContDiff ℝ ω u := by
    refine contDiff_snd.fst.add (ContDiff.sum fun k _ => (contDiff_fst.pow _).smul ?_)
    exact contDiff_pi.1 contDiff_snd.snd.fst k
  let m : ℝ × (E × (Fin s → E) × ℝ) → E × ℝ := fun z => (u z, z.2.2.2 - z.1)
  have hm : ContDiff ℝ ω m := hu.prodMk (contDiff_snd.snd.snd.sub contDiff_fst)
  set O₂ : Set (ℝ × (E × (Fin s → E) × ℝ)) := m ⁻¹' (ball x₀ r₁ ×ˢ ball (0 : ℝ) r₁)
  have hO₂ : IsOpen O₂ := (isOpen_ball.prod isOpen_ball).preimage hm.continuous
  have hF₂ : ContDiffOn ℝ (p + 1 : ℕ) (fun z => Φ (m z)) O₂ := fun z hz =>
    ((hΦ (m z).1 hz.1 (m z).2 hz.2).comp z (hm.contDiffAt.of_le le_top)).contDiffWithinAt
  set h₀ : ℝ := min (min 1 (r / 2)) (min (1 / (2 * (α * L + 1))) (r / (2 * (s * V + 1)))) with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have h01 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h0r : h₀ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h0L : h₀ * (α * L) ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (2 * (α * L + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have h0V : h₀ * (s * V) ≤ r / 2 := by
    have h1 : h₀ ≤ r / (2 * (s * V + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hK₂ : IsCompact (Icc (0 : ℝ) h₀ ×ˢ (closedBall x₀ r ×ˢ (closedBall (0 : Fin s → E) V ×ˢ Icc (0 : ℝ) h₀))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc))
  have hKO₂ : Icc (0 : ℝ) h₀ ×ˢ (closedBall x₀ r ×ˢ (closedBall (0 : Fin s → E) V ×ˢ Icc (0 : ℝ) h₀)) ⊆ O₂ := by
    rintro ⟨t, x, v, h⟩ ⟨ht, hx, hv, hh⟩
    simp only [mem_closedBall] at ht hx hv hh
    refine ⟨?_, ?_⟩
    · have n1 : ‖∑ k : Fin s, t ^ (k.1 + 1) • v k‖ ≤ h₀ * (s * V) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k : Fin s, ‖t ^ (k.1 + 1) • v k‖ ≤ ∑ _k : Fin s, h₀ * V := sum_le_sum fun k _ => by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
              refine mul_le_mul ?_ ?_ (norm_nonneg _) hh₀0.le
              · exact (pow_le_of_le_one ht.1 (ht.2.trans h01) (by omega)).trans ht.2
              · rw [dist_zero_right] at hv; exact (norm_le_pi_norm v k).trans hv
          _ = _ := by simp; ring
      change dist (x + ∑ k : Fin s, t ^ (k.1 + 1) • v k) x₀ < r₁
      have : dist (x + ∑ k : Fin s, t ^ (k.1 + 1) • v k) x₀ ≤ ‖∑ k : Fin s, t ^ (k.1 + 1) • v k‖ + dist x x₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc _ = ‖∑ k : Fin s, t ^ (k.1 + 1) • v k + (x - x₀)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      linarith
    · change dist (h - t) 0 < r₁
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hh.1, hh.2]
  obtain ⟨e, he0, he, D', hD'0, hD'⟩ := exists_time_derivatives hO₂ hF₂ hK₂ hKO₂
  refine ⟨r, hr0, h₀, hh₀0, (1 + ∑ i, |b i|) * D', by positivity, fun h hh hle y hy hyr Y hYr hY => ?_⟩
  have hh1 : h ≤ 1 := hle.trans h01
  have i0 : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.2 hh.le
  have hxr := hyr 0 i0
  have hxr' : y 0 ∈ closedBall x₀ r := ball_subset_closedBall hxr
  have hm01 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x * h ∈ Icc 0 h := fun hx =>
    ⟨mul_nonneg hx.1 hh.le, mul_le_of_le_one_left hh.le hx.2⟩
  -- the solution is the flow
  have yΦ : ∀ t ∈ Icc 0 h, y t = Φ (y 0, t) := fun t ht =>
    hΦy y t ht.1 (by linarith [ht.2]) (sub1 hxr') fun t' ht' =>
      ⟨(hy t' ⟨ht'.1, ht'.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2), (sub2 (hyr t' ⟨ht'.1, ht'.2.trans ht.2⟩)).2⟩
  have memO₁ : ∀ t ∈ Icc 0 h, (t, y 0) ∈ O₁ := fun t ht =>
    ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; linarith [ht.2], sub1 hxr'⟩
  have dc : ∀ k < p + 1, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (fun t => d k (t, y 0)) (d (k + 1) (τ, y 0)) (Icc 0 h) τ :=
    fun k hk τ hτ => (hd k hk τ (y 0) (memO₁ τ hτ)).hasDerivWithinAt
  have dD : ∀ k ≤ p + 1, ∀ τ ∈ Icc 0 h, ‖d k (τ, y 0)‖ ≤ D := fun k hk τ hτ =>
    hD k hk _ ⟨⟨hτ.1, by linarith [hτ.2]⟩, hxr'⟩
  have d0y : ∀ t ∈ Icc 0 h, d 0 (t, y 0) = y t := fun t ht => by rw [hd0, yΦ t ht]
  have d1y : ∀ t ∈ Icc 0 h, d 1 (t, y 0) = f (y t) := fun t ht => by
    have h1 := (dc 0 (by omega) t ht).congr (f₁ := y) (fun t' ht' => (d0y t' ht').symm) (d0y t ht).symm
    exact ((uniqueDiffOn_Icc hh) t ht).eq_deriv _ h1 (hy t ht)
  have lip : ∀ {v w : E}, v ∈ ball x₀ r → w ∈ ball x₀ r → ‖f v - f w‖ ≤ L * ‖v - w‖ := fun hv hw => by
    have := hL.dist_le_mul _ (sub2 hv).1 _ (sub2 hw).1
    rwa [dist_eq_norm, dist_eq_norm] at this
  -- stage errors
  have stage : ‖fun i => Y i - y (c i * h)‖ ≤ 2 * ((1 + α) * D) * h ^ s := by
    set q := ‖fun i => Y i - y (c i * h)‖ with hq
    have h1 : q ≤ h * α * L * q + (1 + α) * D * h ^ (s + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have q1 := quadrature_error (w := a i) (θ := c i) (q := s) hc01 (hc01 i) (hC i) hh.le
        (d := fun k t => d k (t, y 0)) (fun k hk => dc k (by omega)) (dD (s + 1) (by omega))
      simp only [d0y _ (hm01 (hc01 _)), d0y 0 i0, d1y _ (hm01 (hc01 _))] at q1
      have split : Y i - y (c i * h) = h • ∑ j, a i j • (f (Y j) - f (y (c j * h))) +
          (h • ∑ j, a i j • f (y (c j * h)) - (y (c i * h) - y 0)) := by
        rw [hY i]; simp only [smul_sub, sum_sub_distrib]; abel
      rw [split]
      refine (norm_add_le _ _).trans (add_le_add ?_ (q1.trans ?_))
      · rw [norm_smul, Real.norm_of_nonneg hh.le, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hh.le
        calc ∑ j, ‖a i j • (f (Y j) - f (y (c j * h)))‖ ≤ ∑ j, |a i j| * (L * q) := sum_le_sum fun j _ => by
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left ((lip (hYr j) (hyr _ (hm01 (hc01 j)))).trans ?_) (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => Y i - y (c i * h)) j) L.2
          _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hαi i) (by positivity)
      · gcongr; exact hαi i
    have h2 : h * α * L ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ α * L)
      linarith
    have h3 : h ^ (s + 1) ≤ h ^ s := pow_le_pow_of_le_one hh.le hh1 (by omega)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + α) * D)
    have hq0 : 0 ≤ q := norm_nonneg _
    nlinarith
  -- the polynomial through the stages
  let v : Fin s → E := fun k => (h ^ k.1)⁻¹ • ∑ j, β j k • f (Y j)
  have hhk : ∀ k : ℕ, h ^ k ≠ 0 := fun k => (pow_pos hh k).ne'
  have hv : ‖v‖ ≤ V := (pi_norm_le_iff_of_nonneg hV0).2 fun k => by
    let T : Fin s → E := fun j => ∑ l ∈ range s, ((c j * h) ^ l / l ! : ℝ) • d (l + 1) (0, y 0)
    have hT : ∀ j, ‖f (Y j) - T j‖ ≤ R * h ^ s := fun j => by
      have t1 := taylor_chain (n := s) (d := fun k t => d (k + 1) (t, y 0)) (fun k hk => dc (k + 1) (by omega))
        (dD (s + 1) (by omega)) _ (hm01 (hc01 j))
      simp only [zero_add] at t1
      rw [d1y _ (hm01 (hc01 j))] at t1
      have t2 := (lip (hYr j) (hyr _ (hm01 (hc01 j)))).trans (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (fun i => Y i - y (c i * h)) j).trans stage) L.2)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (y (c j * h))) _).trans ((add_le_add t2 t1).trans (le_of_eq ?_))
      rw [hR]; ring
    have e1 : ∑ j, β j k • T j = (h ^ k.1 * (1 / (k.1 + 1) / k.1 !) : ℝ) • d (k.1 + 1) (0, y 0) := by
      simp only [T, smul_sum, smul_smul]
      rw [sum_comm, sum_range]
      rw [sum_eq_single k]
      · rw [← sum_smul]
        congr 1
        have := β4 k k
        rw [ite_eq_left rfl] at this
        rw [← this, sum_div, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
      · intro l _ hlk
        rw [← sum_smul]
        have h4 := β4 k l
        rw [ite_eq_right (Ne.symm hlk)] at h4
        have : ∑ j, β j k * ((c j * h) ^ l.1 / l.1 !) = h ^ l.1 / l.1 ! * ∑ j, β j k * c j ^ l.1 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
        rw [this, h4, mul_zero, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have e2 : v k = (1 / (k.1 + 1) / k.1 ! : ℝ) • d (k.1 + 1) (0, y 0) +
        (h ^ k.1)⁻¹ • ∑ j, β j k • (f (Y j) - T j) := by
      simp only [v, smul_sub, sum_sub_distrib]
      rw [← smul_sub, e1, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hhk _), one_mul]
      abel
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (dD (k.1 + 1) (by omega) 0 i0) (by positivity)).trans
        (mul_le_of_le_one_left hD0 ?_)
      have f1 : (1 : ℝ) ≤ k.1 + 1 := by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
      have f2 : (1 : ℝ) ≤ k.1 ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [div_div]
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le f1 f2) (by positivity)
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (pow_nonneg hh.le _)]
      have n1 : ‖∑ j, β j k • (f (Y j) - T j)‖ ≤ βs * (R * h ^ s) := by
        refine (norm_sum_le _ _).trans ?_
        rw [hβs, sum_mul]
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (single_le_sum (f := fun k => |β j k|) (fun _ _ => abs_nonneg _) (mem_univ k)) (hT j)
          (norm_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      rw [inv_mul_le_iff₀ (pow_pos hh _)]
      refine n1.trans ?_
      have : h ^ s ≤ h ^ k.1 := pow_le_pow_of_le_one hh.le hh1 k.2.le
      calc βs * (R * h ^ s) = βs * R * h ^ s := by ring
        _ ≤ βs * R * h ^ k.1 := by gcongr
        _ = _ := by ring
  let q : E × (Fin s → E) × ℝ := (y 0, v, h)
  have term : ∀ (θ : ℝ) (k : Fin s), (θ * h) ^ (k.1 + 1) • v k = h • ∑ j, (β j k * θ ^ (k.1 + 1)) • f (Y j) :=
    fun θ k => by
      simp only [v, smul_sum, smul_smul]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have := hhk k.1
      rw [mul_pow, pow_succ h]; field_simp
  have uθ : ∀ (θ : ℝ) (w : Fin s → ℝ), (∀ j, ∑ k, β j k * θ ^ (k.1 + 1) = w j) →
      u (θ * h, q) = y 0 + h • ∑ j, w j • f (Y j) := fun θ w hw => by
    change y 0 + ∑ k : Fin s, (θ * h) ^ (k.1 + 1) • v k = _
    simp only [term]
    rw [← smul_sum, sum_comm]
    simp only [← sum_smul, hw]
  have uc : ∀ i, u (c i * h, q) = Y i := fun i => (uθ (c i) (a i) (β1 i)).trans (hY i).symm
  have uh : u (h, q) = y 0 + h • ∑ j, b j • f (Y j) := by
    simpa using uθ 1 b (fun j => by simpa using β2 j)
  have u0 : u (0, q) = y 0 := by
    change y 0 + ∑ k : Fin s, (0 : ℝ) ^ (k.1 + 1) • v k = _
    simp
  have u' : ∀ i, HasDerivAt (fun t => u (t, q)) (f (Y i)) (c i * h) := fun i => by
    have h1 : HasDerivAt (fun t => u (t, q)) (∑ k : Fin s, ((k.1 + 1) * (c i * h) ^ k.1 : ℝ) • v k) (c i * h) := by
      refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun k _ => ?_)
      have := (hasDerivAt_pow (k.1 + 1) (c i * h)).smul_const (v k)
      simpa using this
    convert h1 using 1
    have : ∀ k : Fin s, ((k.1 + 1) * (c i * h) ^ k.1 : ℝ) • v k =
        ∑ j, (β j k * ((k.1 + 1) * c i ^ k.1)) • f (Y j) := fun k => by
      simp only [v, smul_sum, smul_smul]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have := hhk k.1
      rw [mul_pow]; field_simp
    simp only [this]
    rw [sum_comm]
    simp only [← sum_smul, β3]
    simp
  have memK : ∀ t ∈ Icc 0 h, (t, q) ∈
      Icc (0 : ℝ) h₀ ×ˢ (closedBall x₀ r ×ˢ (closedBall (0 : Fin s → E) V ×ˢ Icc (0 : ℝ) h₀)) := fun t ht =>
    ⟨⟨ht.1, ht.2.trans hle⟩, hxr', by rwa [mem_closedBall, dist_zero_right], hh.le, hle⟩
  have node : ∀ i, e 1 (c i * h, q) = 0 := fun i => by
    have hi := hm01 (hc01 i)
    have h1 := he 0 (by omega) _ q (hKO₂ (memK _ hi))
    have h2 : HasDerivAt (fun t => m (t, q)) (f (Y i), -1) (c i * h) :=
      (u' i).prodMk (by simpa using (hasDerivAt_id (c i * h)).const_sub h)
    have hmi : m (c i * h, q) = (Y i, h - c i * h) := Prod.ext (uc i) rfl
    have hτ : 0 ≤ h - c i * h := by linarith [hi.2]
    have hτ' : h - c i * h < r₁ := by linarith [hi.1]
    have hYi := sub1 (ball_subset_closedBall (hYr i))
    have h3 : HasFDerivAt Φ (fderiv ℝ Φ (Y i, h - c i * h)) (m (c i * h, q)) := by
      rw [hmi]
      exact ((hΦ _ hYi _ (by rwa [mem_ball, dist_zero_right, Real.norm_of_nonneg hτ])).differentiableAt
        (by exact_mod_cast (by omega : p + 1 ≠ 0))).hasFDerivAt
    have h4 := HasFDerivAt.comp_hasDerivAt (f := fun t => m (t, q)) (c i * h) h3 h2
    rw [hΦf _ hYi _ hτ hτ'] at h4
    rw [he0] at h1
    exact h1.unique h4
  have fin := quadrature_error (w := b) (θ := 1) (q := p) hc01 ⟨zero_le_one, le_rfl⟩
    (fun k hk => by rw [hB k hk, one_pow]) hh.le (d := fun k t => e k (t, q))
    (fun k hk τ hτ => (he k hk τ q (hKO₂ (memK τ hτ))).hasDerivWithinAt) fun τ hτ => hD' _ le_rfl _ (memK τ hτ)
  simp only [node, smul_zero, sum_const_zero, zero_sub, norm_neg, one_mul, he0] at fin
  have g1 : Φ (m (h, q)) = y 0 + h • ∑ i, b i • f (Y i) := by
    have : m (h, q) = (u (h, q), 0) := Prod.ext rfl (sub_self h)
    have hu1 := (hKO₂ (memK h (right_mem_Icc.2 hh.le))).1
    rw [this]
    exact (hΦ0 _ hu1).trans uh
  have g0 : Φ (m (0, q)) = y h := by
    have : m (0, q) = (y 0, h) := Prod.ext u0 (sub_zero h)
    rw [this, yΦ h (right_mem_Icc.2 hh.le)]
  rwa [g1, g0] at fin

/-- The local error `O(hᵖ⁺¹)` of a collocation method along a solution. -/
theorem collocation_localOrder [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {s p : ℕ}
    {a : Fin s → Fin s → ℝ} {b c : Fin s → ℝ} (hc : Function.Injective c)
    (hc01 : ∀ i, c i ∈ Icc (0 : ℝ) 1) (hC : ∀ i, ∀ k < s, ∑ j, a i j * c j ^ k = c i ^ (k + 1) / (k + 1))
    (hB : ∀ k < p, ∑ i, b i * c i ^ k = 1 / (k + 1)) (hsp : s ≤ p) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (p + 1 : ℕ) f U) {y : ℝ → E} {T : ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    LocalOrder p (fun i j => a i j • ContinuousLinearMap.id ℝ E) b f y T := by
  have := FiniteDimensional.completeSpace ℝ E
  have hK : IsCompact (y '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn fun t ht => (hy t ht).continuousWithinAt
  have hKU : y '' Icc 0 T ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht
  obtain ⟨δ₁, hδ₁, M, hM0, L, hL0, -, -, hML, hL⟩ :=
    exists_tube hU hK hKU (hf.of_le (by exact_mod_cast (by omega : 1 ≤ p + 1)))
  -- finitely many balls with one constant
  choose! r hr h₀ hh₀ C hC0 hloc using fun x (hx : x ∈ U) => collocation_local hc hc01 hC hB hsp hU hf hx
  obtain ⟨F, hFK, hF⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x (hKU hx))
  obtain ⟨lam, hlam, hball⟩ := lebesgue_number_lemma_of_metric (c := fun x : F => ball x.1 (r x.1)) hK
    (fun _ => isOpen_ball) (fun x hx => by
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hF hx)
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hxz⟩)
  obtain ⟨η, hη, hηF⟩ : ∃ η > 0, ∀ x ∈ F, η ≤ h₀ x := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmin⟩ := F.exists_min_image h₀ h
      exact ⟨h₀ x, hh₀ x (hKU (hFK x hx)), hmin⟩
  set δ := min δ₁ (lam / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by positivity)
  have hsub : cthickening (2 * δ) (y '' Icc 0 T) ⊆ cthickening (2 * δ₁) (y '' Icc 0 T) :=
    cthickening_mono (by linarith [min_le_left δ₁ (lam / 2)]) _
  refine ⟨δ, hδ0, max M (δ / η), le_max_of_le_left hM0, L, hL0, ∑ x ∈ F, C x,
    sum_nonneg fun x hx => hC0 x (hKU (hFK x hx)), fun u hu => (hML u (hsub hu)).1.trans (le_max_left _ _),
    fun u hu v hv => hL u (hsub hu) v (hsub hv), ?_⟩
  intro t h ht hh hth hMh Y hYb hY
  have htT : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have hhη : h ≤ η := by
    have := (mul_le_mul_of_nonneg_right (le_max_right M (δ / η)) hh.le).trans hMh
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at this
    exact le_of_mul_le_mul_left this hδ0
  have hMh' : M * h ≤ δ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans hMh
  have hsol := solution_shift ht hth hy
  obtain ⟨⟨x, hxF⟩, hx⟩ := hball (y t) ⟨t, htT, rfl⟩
  have hxU : x ∈ U := hKU (hFK x hxF)
  have hin : closedBall (y t) δ ⊆ ball x (r x) := (closedBall_subset_ball (by
    linarith [min_le_right δ₁ (lam / 2)])).trans hx
  have key := hloc x hxU h hh (hhη.trans (hηF x hxF)) (fun τ => y (t + τ)) hsol (fun τ hτ => hin (by
    have := norm_solution_sub_le (S := cthickening (2 * δ₁) (y '' Icc 0 T)) hsol
      (fun σ hσ => self_subset_cthickening _ ⟨t + σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, rfl⟩)
      (fun u hu => (hML u hu).1) hτ
    rw [add_zero] at this
    rw [mem_closedBall, dist_eq_norm]
    exact this.trans ((mul_le_mul_of_nonneg_left hτ.2 hM0).trans hMh'))) Y (fun i => hin (hYb i))
    (fun i => by simpa using hY i)
  simp only [add_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (single_le_sum (f := C) (fun x hx => hC0 x (hKU (hFK x hx))) hxF)
    (by positivity))

/-- **Order of collocation methods.** For `f ∈ Cᵖ⁺¹(U)` the global error on `[0, T]` is `O(hᵖ)`. -/
theorem collocation_convergence [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {s p : ℕ}
    {a : Fin s → Fin s → ℝ} {b c : Fin s → ℝ} (hp : p ≠ 0) (hc : Function.Injective c)
    (hc01 : ∀ i, c i ∈ Icc (0 : ℝ) 1) (hC : ∀ i, ∀ k < s, ∑ j, a i j * c j ^ k = c i ^ (k + 1) / (k + 1))
    (hB : ∀ k < p, ∑ i, b i * c i ^ k = 1 / (k + 1)) (hsp : s ≤ p) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (p + 1 : ℕ) f U) {y : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    ConvergesWithOrder p (fun i j => a i j • ContinuousLinearMap.id ℝ E) b f y T :=
  have := FiniteDimensional.completeSpace ℝ E
  (collocation_localOrder hc hc01 hC hB hsp hU hf hy hyU).converges hp hT

/-! ### Gauss methods with two, three and four stages -/

/-- Nodes `1/2 ∓ √3/6`. -/
noncomputable def gauss2c : Fin 2 → ℝ := ![1 / 2 - √3 / 6, 1 / 2 + √3 / 6]

/-- Coefficients of the two-stage Gauss method. -/
noncomputable def gauss2A : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 1 / 4 - √3 / 6], ![1 / 4 + √3 / 6, 1 / 4]]

/-- Weights `1/2, 1/2`. -/
noncomputable def gauss2b : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem gauss2_conditions : Function.Injective gauss2c ∧ (∀ i, gauss2c i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, ∀ k : ℕ, k < 2 → ∑ j, gauss2A i j * gauss2c j ^ k = gauss2c i ^ (k + 1) / (k + 1)) ∧
    ∀ k : ℕ, k < 4 → ∑ i, gauss2b i * gauss2c i ^ k = 1 / (k + 1) := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h1 : √3 < 3 := by nlinarith
  refine ⟨fun i j => ?_, fun i => ?_, fun i k hk => ?_, fun k hk => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [gauss2c] <;> intro <;> linarith
  · fin_cases i <;> simp [gauss2c] <;> constructor <;> linarith
  · interval_cases k <;> fin_cases i <;> simp [gauss2c, gauss2A, Fin.sum_univ_two] <;> grind
  · interval_cases k <;> simp [gauss2c, gauss2b, Fin.sum_univ_two] <;> grind

/-- Nodes `1/2 ∓ √15/10`, `1/2`. -/
noncomputable def gauss3c : Fin 3 → ℝ := ![1 / 2 - √15 / 10, 1 / 2, 1 / 2 + √15 / 10]

/-- Coefficients of the three-stage Gauss method. -/
noncomputable def gauss3A : Fin 3 → Fin 3 → ℝ :=
  ![![5 / 36, 2 / 9 - √15 / 15, 5 / 36 - √15 / 30], ![5 / 36 + √15 / 24, 2 / 9, 5 / 36 - √15 / 24],
    ![5 / 36 + √15 / 30, 2 / 9 + √15 / 15, 5 / 36]]

/-- Weights `5/18, 4/9, 5/18`. -/
noncomputable def gauss3b : Fin 3 → ℝ := ![5 / 18, 4 / 9, 5 / 18]

theorem gauss3_conditions : Function.Injective gauss3c ∧ (∀ i, gauss3c i ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, ∀ k : ℕ, k < 3 → ∑ j, gauss3A i j * gauss3c j ^ k = gauss3c i ^ (k + 1) / (k + 1)) ∧
    ∀ k : ℕ, k < 6 → ∑ i, gauss3b i * gauss3c i ^ k = 1 / (k + 1) := by
  have h : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √15 := by positivity
  have h1 : √15 < 5 := by nlinarith
  refine ⟨fun i j => ?_, fun i => ?_, fun i k hk => ?_, fun k hk => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [gauss3c] <;> intro <;> linarith
  · fin_cases i <;> simp [gauss3c] <;> constructor! <;> linarith
  · interval_cases k <;> fin_cases i <;> simp [gauss3c, gauss3A, Fin.sum_univ_three] <;> grind
  · interval_cases k <;> simp [gauss3c, gauss3b, Fin.sum_univ_three] <;> grind

/-- Nodes `(1 ∓ ξ)/2`, `(1 ∓ ζ)/2` with `ξ² = (15 + 2√30)/35`, `ζ² = (15 - 2√30)/35`. -/
noncomputable def gauss4c : Fin 4 → ℝ :=
  ![(1 - √((15 + 2 * √30) / 35)) / 2, (1 - √((15 - 2 * √30) / 35)) / 2, (1 + √((15 - 2 * √30) / 35)) / 2,
    (1 + √((15 + 2 * √30) / 35)) / 2]

/-- Weights `1/4 ∓ √30/72`. -/
noncomputable def gauss4b : Fin 4 → ℝ :=
  ![1 / 4 - √30 / 72, 1 / 4 + √30 / 72, 1 / 4 + √30 / 72, 1 / 4 - √30 / 72]

theorem gauss4_conditions : Function.Injective gauss4c ∧ (∀ i, gauss4c i ∈ Icc (0 : ℝ) 1) ∧
    ∀ k : ℕ, k < 8 → ∑ i, gauss4b i * gauss4c i ^ k = 1 / (k + 1) := by
  have h : √30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √30 := by positivity
  have h1 : √30 < 6 := by nlinarith
  have hx : √((15 + 2 * √30) / 35) ^ 2 = (15 + 2 * √30) / 35 := Real.sq_sqrt (by positivity)
  have hz : √((15 - 2 * √30) / 35) ^ 2 = (15 - 2 * √30) / 35 := Real.sq_sqrt (by linarith)
  have z0 : 0 < √((15 - 2 * √30) / 35) := Real.sqrt_pos.2 (by linarith)
  have zx : √((15 - 2 * √30) / 35) < √((15 + 2 * √30) / 35) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  simp only [gauss4c, gauss4b]
  set x := √((15 + 2 * √30) / 35)
  set z := √((15 - 2 * √30) / 35)
  have x1 : x < 1 := by nlinarith
  refine ⟨fun i j => ?_, fun i => ?_, fun k hk => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> intro <;> linarith
  · fin_cases i <;> simp <;> constructor <;> linarith
  · interval_cases k <;> simp [Fin.sum_univ_four] <;> grind

variable [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {y : ℝ → E} {T : ℝ}

/-- **The two-stage Gauss method has order four.** -/
theorem gauss2_convergence (hU : IsOpen U) (hf : ContDiffOn ℝ 5 f U) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    ConvergesWithOrder 4 (fun i j => gauss2A i j • ContinuousLinearMap.id ℝ E) gauss2b f y T :=
  collocation_convergence (by norm_num) gauss2_conditions.1 gauss2_conditions.2.1 gauss2_conditions.2.2.1
    gauss2_conditions.2.2.2 (by norm_num) hU (by exact_mod_cast hf) hT hy hyU

/-- **The three-stage Gauss method has order six.** -/
theorem gauss3_convergence (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    ConvergesWithOrder 6 (fun i j => gauss3A i j • ContinuousLinearMap.id ℝ E) gauss3b f y T :=
  collocation_convergence (by norm_num) gauss3_conditions.1 gauss3_conditions.2.1 gauss3_conditions.2.2.1
    gauss3_conditions.2.2.2 (by norm_num) hU (by exact_mod_cast hf) hT hy hyU

/-- **The four-stage Gauss method has order eight.** The coefficients `a` are fixed by the condition `C(4)`. -/
theorem gauss4_convergence {a : Fin 4 → Fin 4 → ℝ}
    (ha : ∀ i, ∀ k : ℕ, k < 4 → ∑ j, a i j * gauss4c j ^ k = gauss4c i ^ (k + 1) / (k + 1)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 9 f U) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    ConvergesWithOrder 8 (fun i j => a i j • ContinuousLinearMap.id ℝ E) gauss4b f y T :=
  collocation_convergence (by norm_num) gauss4_conditions.1 gauss4_conditions.2.1 ha
    gauss4_conditions.2.2 (by norm_num) hU (by exact_mod_cast hf) hT hy hyU

end Geomnum
