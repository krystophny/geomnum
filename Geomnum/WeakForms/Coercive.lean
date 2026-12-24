/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Operator

/-!
# Coercive weak problems and their Galerkin approximation

`V` is a real Hilbert space, `B` a bounded bilinear form with `c ‖u‖² ≤ B u u`, `c > 0`.

* `exists_unique_solution` (Lax–Milgram): `B u w = ℓ w` for all `w` has exactly one solution,
  and `solution_bound` gives `‖u‖ ≤ ‖ℓ‖ / c`.
* `cea`: a Galerkin solution `u_h ∈ V_h` satisfies `‖u - u_h‖ ≤ (‖B‖/c) ‖u - v‖` for every
  `v ∈ V_h`. `galerkin_tendsto`: it converges if the spaces `V_h` approximate `u`.

For a first-order operator `P`, coefficient fields `N` (on `P u`) and `M` (on `u`) and a closed
subspace `V` of the graph space of `P`, the weak form of `P*(N P u) + M u = f` is

  `∫_Ω ⟨N P u, P w⟩ + ∫_Ω ⟨M u, w⟩ = ∫_Ω ⟨f, w⟩`   for all `w ∈ V`.

* `exists_unique_weak`: exactly one solution if `N` and `M` are bounded and uniformly
  positive definite. `V` may be the full graph space (natural boundary condition),
  `graphZero` (homogeneous essential condition) or a finite element space.
* `exists_unique_weak_of_poincare`: the same with `M = 0` if `‖u‖ ≤ C ‖P u‖` on `V`.
* `kernel_iff`: for `M = 0` the homogeneous solutions are exactly the `u` with `P u = 0`.
* `solvable_iff_of_finiteDimensional`: for `M = 0` and finite-dimensional `V`, a solution
  exists if and only if `∫ ⟨f, w⟩ = 0` for all `w ∈ V` with `P w = 0`.
* `weak_iff_isWeak`: on `graphZero` the weak form is the differential equation
  `P*(N P u) + M u = f` in the sense of weak derivatives.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Geomnum

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Lax–Milgram.** -/
theorem exists_unique_solution [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (ℓ : V →L[ℝ] ℝ) : ∃! u, ∀ w, B u w = ℓ w := by
  set f := (InnerProductSpace.toDual ℝ V).symm ℓ
  have hf : ∀ w, ⟪f, w⟫_ℝ = ℓ w := fun w => InnerProductSpace.toDual_symm_apply
  refine ⟨hB.continuousLinearEquivOfBilin.symm f, fun w => ?_, fun u hu => ?_⟩
  · rw [← hB.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply, hf]
  · rw [ContinuousLinearEquiv.eq_symm_apply]
    exact (hB.unique_continuousLinearEquivOfBilin fun w => by rw [hf, hu]).symm

/-- The a priori bound `c ‖u‖ ≤ ‖ℓ‖`. -/
theorem solution_bound {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hB : ∀ u, c * ‖u‖ * ‖u‖ ≤ B u u)
    {ℓ : V →L[ℝ] ℝ} {u : V} (hu : ∀ w, B u w = ℓ w) : c * ‖u‖ ≤ ‖ℓ‖ := by
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    exact (hB u).trans ((hu u).le.trans ((le_abs_self _).trans (ℓ.le_opNorm u)))

/-- **Céa's lemma.** -/
theorem cea {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ * ‖u‖ ≤ B u u) {Vh : Submodule ℝ V} {ℓ : V → ℝ} {u uh : V}
    (hu : ∀ w ∈ Vh, B u w = ℓ w) (huh : uh ∈ Vh) (hG : ∀ w ∈ Vh, B uh w = ℓ w)
    {v : V} (hv : v ∈ Vh) : ‖u - uh‖ ≤ ‖B‖ / c * ‖u - v‖ := by
  have horth : B (u - uh) (v - uh) = 0 := by
    have hm := Vh.sub_mem hv huh
    rw [map_sub B, _root_.sub_apply, hu _ hm, hG _ hm, sub_self]
  have h1 : c * ‖u - uh‖ * ‖u - uh‖ ≤ ‖B‖ * ‖u - uh‖ * ‖u - v‖ := by
    calc c * ‖u - uh‖ * ‖u - uh‖ ≤ B (u - uh) (u - uh) := hB _
      _ = B (u - uh) (u - v) + B (u - uh) (v - uh) := by rw [← map_add]; congr 1; abel
      _ = B (u - uh) (u - v) := by rw [horth, add_zero]
      _ ≤ ‖B‖ * ‖u - uh‖ * ‖u - v‖ := (le_abs_self _).trans (B.le_opNorm₂ _ _)
  rcases (norm_nonneg (u - uh)).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith

/-- Galerkin solutions converge if the spaces `V_h` approximate the solution. -/
theorem galerkin_tendsto {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ * ‖u‖ ≤ B u u) {Vh : ℕ → Submodule ℝ V} {ℓ : V → ℝ} {u : V}
    {uh v : ℕ → V} (hu : ∀ w, B u w = ℓ w) (huh : ∀ h, uh h ∈ Vh h)
    (hG : ∀ h, ∀ w ∈ Vh h, B (uh h) w = ℓ w) (hv : ∀ h, v h ∈ Vh h)
    (hlim : Tendsto v atTop (𝓝 u)) : Tendsto uh atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_)
    (by simpa using hlim.const_mul (‖B‖ / c))
  rw [norm_sub_rev, norm_sub_rev (v h)]
  exact cea hc hB (fun w _ => hu w) (huh h) (hG h) (hv h)

/-! ### Forms on closed subspaces of a product, such as the graph of an operator -/

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The form `⟨A v, v'⟩ + ⟨C u, u'⟩` on pairs `(u, v)`. -/
noncomputable def pairForm (A : K →L[ℝ] K) (C : H →L[ℝ] H) :
    WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (A.comp (WithLp.sndL 2 ℝ H K)) (WithLp.sndL 2 ℝ H K) +
    (innerSL ℝ).bilinearComp (C.comp (WithLp.fstL 2 ℝ H K)) (WithLp.fstL 2 ℝ H K)

theorem pairForm_apply (A : K →L[ℝ] K) (C : H →L[ℝ] H) (p q : WithLp 2 (H × K)) :
    pairForm A C p q = ⟪A p.snd, q.snd⟫_ℝ + ⟪C p.fst, q.fst⟫_ℝ := rfl

/-- A coercive form on a closed subspace `V` determines a unique solution in `V`. -/
theorem exists_unique_pair {A : K →L[ℝ] K} {C : H →L[ℝ] H} (V : Submodule ℝ (WithLp 2 (H × K)))
    [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hB : ∀ p ∈ V, c * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) ≤ ⟪A p.snd, p.snd⟫_ℝ + ⟪C p.fst, p.fst⟫_ℝ)
    (ℓ : WithLp 2 (H × K) →L[ℝ] ℝ) :
    ∃! p, p ∈ V ∧ ∀ q ∈ V, ⟪A p.snd, q.snd⟫_ℝ + ⟪C p.fst, q.fst⟫_ℝ = ℓ q := by
  have hco : IsCoercive ((pairForm A C).bilinearComp V.subtypeL V.subtypeL) := by
    refine ⟨c, hc, fun u => ?_⟩
    have h2 : ‖u‖ ^ 2 = ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u.1
    rw [mul_assoc, ← sq, h2]
    exact hB u.1 u.2
  obtain ⟨u, hu, huniq⟩ := exists_unique_solution hco (ℓ.comp V.subtypeL)
  exact ⟨u.1, ⟨u.2, fun q hq => hu ⟨q, hq⟩⟩,
    fun p hp => congrArg Subtype.val (huniq ⟨p, hp.1⟩ fun w => hp.2 w.1 w.2)⟩

/-- For a coercive `A` the solutions of `⟨A p.snd, q.snd⟩ = 0`, `q ∈ V`, have `p.snd = 0`. -/
theorem pair_kernel_iff {A : K →L[ℝ] K} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) {V : Submodule ℝ (WithLp 2 (H × K))}
    {p : WithLp 2 (H × K)} (hp : p ∈ V) :
    (∀ q ∈ V, ⟪A p.snd, q.snd⟫_ℝ = 0) ↔ p.snd = 0 := by
  constructor
  · intro h
    have h1 := hA p.snd
    rw [h p hp] at h1
    have h2 : ‖p.snd‖ ^ 2 ≤ 0 := by
      by_contra hlt
      push Not at hlt
      exact absurd h1 (not_le.2 (mul_pos hc hlt))
    simpa using h2.antisymm (sq_nonneg _)
  · intro h q _
    simp [h]

/-- **Solvability of the degenerate problem.** Let `‖u‖ ≤ C ‖v‖` for the `(u, v) ∈ V` with `u`
orthogonal to the kernel `{q ∈ V | q.snd = 0}`. Then `⟨A p.snd, q.snd⟩ = ℓ q` for all `q ∈ V`
has a solution `p ∈ V` if and only if `ℓ` vanishes on the kernel. -/
theorem pair_solvable_iff [CompleteSpace H] [CompleteSpace K] {A : K →L[ℝ] K} {c C : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (V : Submodule ℝ (WithLp 2 (H × K))) [CompleteSpace V]
    (hV : ∀ p ∈ V, (∀ q ∈ V, q.snd = 0 → ⟪q.fst, p.fst⟫_ℝ = 0) → ‖p.fst‖ ≤ C * ‖p.snd‖)
    (ℓ : WithLp 2 (H × K) →L[ℝ] ℝ) :
    (∃ p ∈ V, ∀ q ∈ V, ⟪A p.snd, q.snd⟫_ℝ = ℓ q) ↔ ∀ q ∈ V, q.snd = 0 → ℓ q = 0 := by
  constructor
  · rintro ⟨p, -, h⟩ q hq h0
    rw [← h q hq, h0, inner_zero_right]
  intro h
  have hVc : IsClosed (V : Set (WithLp 2 (H × K))) :=
    (completeSpace_coe_iff_isComplete.1 ‹_›).isClosed
  let W : Submodule ℝ (WithLp 2 (H × K)) :=
    V ⊓ LinearMap.ker (WithLp.sndL 2 ℝ H K : WithLp 2 (H × K) →ₗ[ℝ] K)
  have hWV : W ≤ V := inf_le_left
  have hW0 : ∀ q ∈ W, q.snd = 0 := fun q hq => hq.2
  have hWc : IsClosed (W : Set (WithLp 2 (H × K))) :=
    hVc.inter (ContinuousLinearMap.isClosed_ker (WithLp.sndL 2 ℝ H K))
  have : CompleteSpace W := hWc.completeSpace_coe
  let Z : Submodule ℝ (WithLp 2 (H × K)) := V ⊓ Wᗮ
  have hZc : IsClosed (Z : Set (WithLp 2 (H × K))) := hVc.inter W.isClosed_orthogonal
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hZ : ∀ p ∈ Z, ‖p.fst‖ ≤ C * ‖p.snd‖ := fun p hp => hV p hp.1 fun q hq hq0 => by
    have h1 := hp.2 q ⟨hq, hq0⟩
    rw [WithLp.prod_inner_apply] at h1
    have h2 : ⟪q.snd, p.snd⟫_ℝ = 0 := by rw [hq0, inner_zero_left]
    change ⟪q.fst, p.fst⟫_ℝ + ⟪q.snd, p.snd⟫_ℝ = 0 at h1
    linarith
  have hco : ∀ p ∈ Z, c / (C ^ 2 + 1) * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2) ≤
      ⟪A p.snd, p.snd⟫_ℝ + ⟪(0 : H →L[ℝ] H) p.fst, p.fst⟫_ℝ := fun p hp => by
    have h1 := hA p.snd
    have h3 : ‖p.fst‖ ^ 2 ≤ C ^ 2 * ‖p.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hZ p hp) 2
    rw [_root_.zero_apply, inner_zero_left, add_zero]
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨p, ⟨hp, hs⟩, -⟩ := exists_unique_pair Z (div_pos hc (by positivity)) hco ℓ
  refine ⟨p, hp.1, fun q hq => ?_⟩
  have hP := W.starProjection_apply_mem q
  have hd : q - W.starProjection q ∈ Z :=
    ⟨V.sub_mem hq (hWV hP), W.sub_starProjection_mem_orthogonal q⟩
  have h1 := hs _ hd
  have h2 : (q - W.starProjection q).snd = q.snd := by
    rw [WithLp.sub_snd, hW0 _ hP, sub_zero]
  rw [h2, _root_.zero_apply, inner_zero_left, add_zero, map_sub, h _ (hWV hP) (hW0 _ hP),
    sub_zero] at h1
  exact h1

/-- In finite dimensions, `‖u‖ ≤ C ‖v‖` holds on the complement of the kernel. -/
theorem exists_poincare_of_finiteDimensional (V : Submodule ℝ (WithLp 2 (H × K)))
    [FiniteDimensional ℝ V] :
    ∃ C : ℝ, ∀ p ∈ V, (∀ q ∈ V, q.snd = 0 → ⟪q.fst, p.fst⟫_ℝ = 0) → ‖p.fst‖ ≤ C * ‖p.snd‖ := by
  let W : Submodule ℝ (WithLp 2 (H × K)) :=
    V ⊓ LinearMap.ker (WithLp.sndL 2 ℝ H K : WithLp 2 (H × K) →ₗ[ℝ] K)
  let Z : Submodule ℝ (WithLp 2 (H × K)) := V ⊓ Wᗮ
  have : FiniteDimensional ℝ Z := Submodule.finiteDimensional_of_le (inf_le_left : Z ≤ V)
  let T : Z →L[ℝ] K := (WithLp.sndL 2 ℝ H K).comp Z.subtypeL
  have hT : LinearMap.ker (T : Z →ₗ[ℝ] K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    have h0 : z.1.snd = 0 := hz
    have h1 : ⟪z.1, z.1⟫_ℝ = 0 := z.2.2 z.1 ⟨z.2.1, h0⟩
    exact Subtype.ext (inner_self_eq_zero.1 h1)
  obtain ⟨C, -, hC⟩ := (T : Z →ₗ[ℝ] K).exists_antilipschitzWith hT
  refine ⟨C, fun p hp hz => ?_⟩
  have hpZ : p ∈ Z := ⟨hp, fun q hq => by
    have h2 : ⟪q.snd, p.snd⟫_ℝ = 0 := by rw [show q.snd = 0 from hq.2, inner_zero_left]
    change ⟪q.fst, p.fst⟫_ℝ + ⟪q.snd, p.snd⟫_ℝ = 0
    rw [h2, hz q hq.1 hq.2, add_zero]⟩
  have h1 := hC.le_mul_norm_sub (⟨p, hpZ⟩ : Z) 0
  simp only [map_zero, add_zero, norm_neg] at h1
  refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) h1
  show ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Abstract

section Coefficients

variable {E F G κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [Fintype κ] {e : κ → E} {P : κ → F →L[ℝ] G} {Ω : Set E}

/-- A bounded measurable coefficient field on `Ω`, uniformly positive definite:
`c |v|² ≤ ⟨N(x) v, v⟩` almost everywhere, `c > 0`. No symmetry is required. -/
structure IsElliptic (μ : Measure E) (Ω : Set E) (N : E → F →L[ℝ] F) (c : ℝ) : Prop where
  bounded : MemLp N ∞ (μ.restrict Ω)
  pos : 0 < c
  le : ∀ᵐ x ∂μ.restrict Ω, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪N x v, v⟫_ℝ

/-- Pointwise multiplication by a bounded coefficient field, a bounded map on `L²`. -/
noncomputable def coefOp (N : E → F →L[ℝ] F) (hN : MemLp N ∞ (μ.restrict Ω)) :
    Lp F 2 (μ.restrict Ω) →L[ℝ] Lp F 2 (μ.restrict Ω) :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).holderL (μ.restrict Ω) ∞ 2 2 (hN.toLp N)

theorem coeFn_coefOp {N : E → F →L[ℝ] F} (hN : MemLp N ∞ (μ.restrict Ω))
    (u : Lp F 2 (μ.restrict Ω)) : coefOp N hN u =ᵐ[μ.restrict Ω] fun x => N x (u x) := by
  have h1 := (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).coeFn_holder (r := 2) (hN.toLp N) u
  filter_upwards [h1, hN.coeFn_toLp] with x hx hx'
  rw [show coefOp N hN u x = _ from hx, hx']
  rfl

theorem inner_coefOp {N : E → F →L[ℝ] F} (hN : MemLp N ∞ (μ.restrict Ω))
    (u w : Lp F 2 (μ.restrict Ω)) :
    ⟪coefOp N hN u, w⟫_ℝ = ∫ x in Ω, ⟪N x (u x), w x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coefOp hN u] with x hx
  rw [hx]

theorem IsElliptic.coercive {N : E → F →L[ℝ] F} {c : ℝ} (h : IsElliptic μ Ω N c)
    (u : Lp F 2 (μ.restrict Ω)) : c * ‖u‖ ^ 2 ≤ ⟪coefOp N h.bounded u, u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_coefOp, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner u u).const_mul c) ?_ ?_
  · refine (L2.integrable_inner (𝕜 := ℝ) (coefOp N h.bounded u) u).congr ?_
    filter_upwards [coeFn_coefOp h.bounded u] with x hx
    rw [hx]
  · filter_upwards [h.le] with x hx
    simpa [real_inner_self_eq_norm_sq] using hx (u x)

/-- `L²(Ω; F) × L²(Ω; G)` with the Hilbert norm. -/
local notation "𝓛" => WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))

/-- The load `(u, v) ↦ ∫ ⟨f, u⟩`. -/
noncomputable def load (f : Lp F 2 (μ.restrict Ω)) : 𝓛 →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (WithLp.fstL 2 ℝ _ _)

theorem load_apply (f : Lp F 2 (μ.restrict Ω)) (q : 𝓛) :
    load f q = ∫ x in Ω, ⟪f x, q.fst x⟫_ℝ ∂μ := by
  rw [← L2.inner_def]; rfl

/-- **Unique solvability.** `V` is any closed subspace of `L² × L²`, in particular of the graph
space of an operator `P`, where `p = (u, P u)`. -/
theorem exists_unique_weak {N : E → G →L[ℝ] G} {M : E → F →L[ℝ] F} {cN cM : ℝ}
    (hN : IsElliptic μ Ω N cN) (hM : IsElliptic μ Ω M cM) (V : Submodule ℝ 𝓛) [CompleteSpace V]
    (ℓ : 𝓛 →L[ℝ] ℝ) : ∃! p, p ∈ V ∧ ∀ q ∈ V, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
      ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = ℓ q := by
  simp only [← inner_coefOp hN.bounded, ← inner_coefOp hM.bounded]
  refine exists_unique_pair V (lt_min hN.pos hM.pos) (fun p _ => ?_) ℓ
  have h1 := hN.coercive p.snd
  have h2 := hM.coercive p.fst
  nlinarith [min_le_left cN cM, min_le_right cN cM, sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]

/-- **Unique solvability for `M = 0`** under a Poincaré inequality `‖u‖ ≤ C ‖P u‖` on `V`. -/
theorem exists_unique_weak_of_poincare {N : E → G →L[ℝ] G} {cN C : ℝ}
    (hN : IsElliptic μ Ω N cN) (V : Submodule ℝ 𝓛) [CompleteSpace V]
    (hV : ∀ p ∈ V, ‖p.fst‖ ≤ C * ‖p.snd‖) (ℓ : 𝓛 →L[ℝ] ℝ) :
    ∃! p, p ∈ V ∧ ∀ q ∈ V, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = ℓ q := by
  have key := exists_unique_pair (A := coefOp N hN.bounded) (C := 0) V
    (div_pos hN.pos (by positivity : 0 < C ^ 2 + 1)) (fun p hp => ?_) ℓ
  · simpa only [← inner_coefOp hN.bounded, _root_.zero_apply, inner_zero_left, add_zero]
      using key
  · have h1 := hN.coercive p.snd
    have h3 : ‖p.fst‖ ^ 2 ≤ C ^ 2 * ‖p.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hV p hp) 2
    rw [_root_.zero_apply, inner_zero_left, add_zero]
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hN.pos]

/-- **Kernel for `M = 0`.** The homogeneous solutions in `V` are the `u` with `P u = 0`. -/
theorem kernel_iff {N : E → G →L[ℝ] G} {cN : ℝ} (hN : IsElliptic μ Ω N cN) (V : Submodule ℝ 𝓛)
    {p : 𝓛} (hp : p ∈ V) :
    (∀ q ∈ V, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = 0) ↔ p.snd = 0 := by
  simp only [← inner_coefOp hN.bounded]
  exact pair_kernel_iff hN.pos hN.coercive hp

/-- **Solvability for `M = 0` in finite dimensions.** For a finite element space `V` with load
`ℓ`, a solution exists if and only if `ℓ` vanishes on the `q ∈ V` with `P q = 0`. -/
theorem solvable_iff_of_finiteDimensional {N : E → G →L[ℝ] G} {cN : ℝ}
    (hN : IsElliptic μ Ω N cN) (V : Submodule ℝ 𝓛) [FiniteDimensional ℝ V] (ℓ : 𝓛 →L[ℝ] ℝ) :
    (∃ p ∈ V, ∀ q ∈ V, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = ℓ q) ↔
      ∀ q ∈ V, q.snd = 0 → ℓ q = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨C, hC⟩ := exists_poincare_of_finiteDimensional V
  simp only [← inner_coefOp hN.bounded]
  exact pair_solvable_iff hN.pos hN.coercive V hC ℓ

theorem inner_toLp_smul {φ : E → ℝ} (hφ : MemLp φ 2 (μ.restrict Ω)) (Z : Lp F 2 (μ.restrict Ω))
    (g : F) (hg : MemLp (fun x => φ x • g) 2 (μ.restrict Ω)) :
    ⟪Z, hg.toLp _⟫_ℝ = ⟪testInt φ hφ Z, g⟫_ℝ := by
  have hi : Integrable (fun x => φ x • Z x) (μ.restrict Ω) :=
    memLp_one_iff_integrable.1 (MemLp.smul (r := 1) hφ (Lp.memLp Z))
  rw [testInt_apply, real_inner_comm g, ← integral_inner hi, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, inner_smul_right, inner_smul_right, real_inner_comm]

/-- **Adjoint on `graphZero`.** `∫ ⟨Y, P w⟩ = ∫ ⟨Z, w⟩` for all `(w, P w) ∈ graphZero` holds if
and only if `Z = P* Y` weakly, with `P* Y = -∑ₖ Pₖᵀ ∂ₖ Y`. -/
theorem graphZero_adjoint_iff [FiniteDimensional ℝ F] (Y : Lp G 2 (μ.restrict Ω))
    (Z : Lp F 2 (μ.restrict Ω)) :
    (∀ q ∈ graphZero μ e P Ω, ⟪Y, q.snd⟫_ℝ = ⟪Z, q.fst⟫_ℝ) ↔
      IsWeak e (fun k => -(P k).adjoint) μ Ω Y Z := by
  -- the pairing with an elementary test field `φ g`
  have mem1 : ∀ φ, IsTest Ω φ → ∀ g : F, MemLp (fun x => φ x • g) 2 (μ.restrict Ω) :=
    fun φ hφ g =>
      (ContinuousLinearMap.toSpanSingleton ℝ g).comp_memLp' (hφ.memLp 2)
  have mem2 : ∀ φ, IsTest Ω φ → ∀ g : G, MemLp (fun x => φ x • g) 2 (μ.restrict Ω) :=
    fun φ hφ g =>
      (ContinuousLinearMap.toSpanSingleton ℝ g).comp_memLp' (hφ.memLp 2)
  have hcl : ∀ φ, IsTest Ω φ → ∀ g : F, classical e P (fun x => φ x • g) =
      fun x => ∑ k, fderiv ℝ φ x (e k) • P k g := fun φ hφ g => by
    funext x
    have hd := ((hφ.smooth.differentiable (by simp)) x).hasFDerivAt.smul_const g
    simp only [classical]
    rw [hd.fderiv]
    simp
  have key : ∀ φ (hφ : IsTest Ω φ) (g : F) (q : 𝓛), q.fst =ᵐ[μ.restrict Ω] (fun x => φ x • g) →
      q.snd =ᵐ[μ.restrict Ω] classical e P (fun x => φ x • g) →
      ⟪Y, q.snd⟫_ℝ - ⟪Z, q.fst⟫_ℝ =
        ⟪∑ k, (P k).adjoint (∫ x in Ω, fderiv ℝ φ x (e k) • Y x ∂μ) -
          ∫ x in Ω, φ x • Z x ∂μ, g⟫_ℝ := by
    intro φ hφ g q h1 h2
    have e1 : q.fst = (mem1 φ hφ g).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [h1, (mem1 φ hφ g).coeFn_toLp] with x hx hx'
      rw [hx, hx']
    have e2 : q.snd = ∑ k, (mem2 _ (hφ.deriv (e k)) (P k g)).toLp _ := by
      refine Lp.ext ?_
      have h3 : ∀ᵐ x ∂μ.restrict Ω, ∀ k, (mem2 _ (hφ.deriv (e k)) (P k g)).toLp _ x =
          fderiv ℝ φ x (e k) • P k g :=
        ae_all_iff.2 fun k => (mem2 _ (hφ.deriv (e k)) (P k g)).coeFn_toLp
      filter_upwards [h2, h3, Lp.coeFn_finsetSum (p := 2) (μ := μ.restrict Ω) Finset.univ
        (fun k => (mem2 _ (hφ.deriv (e k)) (P k g)).toLp _)] with x hx hx' hx''
      rw [hx, hx'', hcl φ hφ]
      simp [hx']
    rw [e1, e2, inner_sum, inner_toLp_smul (hφ.memLp 2), inner_sub_left, sum_inner,
      testInt_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_toLp_smul ((hφ.deriv (e k)).memLp 2), testInt_apply,
      ContinuousLinearMap.adjoint_inner_left]
  constructor
  · intro h φ hφ
    have h0 : ∑ k, (P k).adjoint (∫ x in Ω, fderiv ℝ φ x (e k) • Y x ∂μ) -
        ∫ x in Ω, φ x • Z x ∂μ = 0 := by
      refine ext_inner_right ℝ fun g => ?_
      have hs : ContDiff ℝ ∞ (fun x => φ x • g) := hφ.smooth.smul contDiff_const
      have hc : HasCompactSupport (fun x => φ x • g) := hφ.compact.smul_right
      have hsub : tsupport (fun x => φ x • g) ⊆ Ω :=
        (closure_mono (Function.support_smul_subset_left φ fun _ => g)).trans hφ.support
      have m2 : MemLp (classical e P fun x => φ x • g) 2 (μ.restrict Ω) := by
        rw [hcl φ hφ]
        exact memLp_finsetSum _ fun k _ => mem2 _ (hφ.deriv (e k)) (P k g)
      let q : 𝓛 := WithLp.toLp 2 ((mem1 φ hφ g).toLp _, m2.toLp _)
      have hq : q ∈ graphZero μ e P Ω := Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨_, hs, hc, hsub, (mem1 φ hφ g).coeFn_toLp, m2.coeFn_toLp⟩)
      rw [← key φ hφ g q (mem1 φ hφ g).coeFn_toLp m2.coeFn_toLp, h q hq, sub_self,
        inner_zero_left]
    rw [sub_eq_zero] at h0
    rw [← h0]
    simp
  · intro h
    let D : 𝓛 →L[ℝ] ℝ := (innerSL ℝ Y).comp (WithLp.sndL 2 ℝ _ _) -
      (innerSL ℝ Z).comp (WithLp.fstL 2 ℝ _ _)
    have hD : ∀ q, D q = ⟪Y, q.snd⟫_ℝ - ⟪Z, q.fst⟫_ℝ := fun q => rfl
    suffices hle : graphZero μ e P Ω ≤ LinearMap.ker (D : 𝓛 →ₗ[ℝ] ℝ) by
      intro q hq
      have h1 : D q = 0 := hle hq
      rw [hD] at h1
      exact sub_eq_zero.1 h1
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro q ⟨w, hw1, hw2, hw3, hq1, hq2⟩
    let b := stdOrthonormalBasis ℝ F
    have hφ : ∀ i, IsTest Ω fun x => ⟪b i, w x⟫_ℝ := fun i =>
      ⟨contDiff_const.inner ℝ hw1, hw2.comp_left (g := fun v => ⟪b i, v⟫_ℝ) (by simp),
        (closure_mono fun x hx => by
          contrapose hx
          have : w x = 0 := by simpa using hx
          simp [this]).trans hw3⟩
    have m1 := fun i => mem1 _ (hφ i) (b i)
    have m2 : ∀ i, MemLp (classical e P fun x => ⟪b i, w x⟫_ℝ • b i) 2 (μ.restrict Ω) :=
      fun i => by
        rw [hcl _ (hφ i)]
        exact memLp_finsetSum _ fun k _ => mem2 _ ((hφ i).deriv (e k)) (P k (b i))
    let r : Fin (Module.finrank ℝ F) → 𝓛 := fun i => WithLp.toLp 2 ((m1 i).toLp _, (m2 i).toLp _)
    have hr : ∀ i, D (r i) = 0 := fun i => by
      rw [hD, key _ (hφ i) (b i) (r i) (m1 i).coeFn_toLp (m2 i).coeFn_toLp]
      have h1 := h _ (hφ i)
      rw [h1]
      simp
    have hsum : q = ∑ i, r i := by
      have hwsum : w = fun x => ∑ i, ⟪b i, w x⟫_ℝ • b i := funext fun x => (b.sum_repr' (w x)).symm
      have hclsum : ∀ x, classical e P w x =
          ∑ i, classical e P (fun x => ⟪b i, w x⟫_ℝ • b i) x := fun x => by
        have hd : ∀ i, HasFDerivAt (fun x => ⟪b i, w x⟫_ℝ • b i)
            (fderiv ℝ (fun x => ⟪b i, w x⟫_ℝ • b i) x) x := fun i =>
          (((hφ i).smooth.smul contDiff_const).differentiable (by simp) x).hasFDerivAt
        simp only [classical]
        conv_lhs => rw [hwsum]
        rw [(HasFDerivAt.fun_sum fun i _ => hd i).fderiv, Finset.sum_comm]
        simp
      refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
      · show q.fst = (∑ i, r i).fst
        rw [show (∑ i, r i).fst = ∑ i, (r i).fst from map_sum (WithLp.fstL 2 ℝ _ _) r _]
        refine Lp.ext ?_
        filter_upwards [hq1, ae_all_iff.2 fun i => (m1 i).coeFn_toLp,
          Lp.coeFn_finsetSum (p := 2) (μ := μ.restrict Ω) Finset.univ fun i => (r i).fst]
          with x h1 h2 h3
        rw [h1, h3]
        simp only [Finset.sum_apply]
        conv_lhs => rw [hwsum]
        exact Finset.sum_congr rfl fun i _ => (h2 i).symm
      · show q.snd = (∑ i, r i).snd
        rw [show (∑ i, r i).snd = ∑ i, (r i).snd from map_sum (WithLp.sndL 2 ℝ _ _) r _]
        refine Lp.ext ?_
        filter_upwards [hq2, ae_all_iff.2 fun i => (m2 i).coeFn_toLp,
          Lp.coeFn_finsetSum (p := 2) (μ := μ.restrict Ω) Finset.univ fun i => (r i).snd]
          with x h1 h2 h3
        rw [h1, h3, hclsum]
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => (h2 i).symm
    show D q = 0
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ => hr i

/-- **Weak form and differential equation.** For `u` in the graph space of `P`, the weak form
tested with `graphZero` is `P*(N P u) + M u = f` in the sense of weak derivatives, where
`P* w = -∑ₖ Pₖᵀ ∂ₖ w`. -/
theorem weak_iff_isWeak [FiniteDimensional ℝ F] {N : E → G →L[ℝ] G} {M : E → F →L[ℝ] F}
    (hN : MemLp N ∞ (μ.restrict Ω)) (hM : MemLp M ∞ (μ.restrict Ω))
    (f : Lp F 2 (μ.restrict Ω)) (p : 𝓛) :
    (∀ q ∈ graphZero μ e P Ω, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
      ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = ∫ x in Ω, ⟪f x, q.fst x⟫_ℝ ∂μ) ↔
    IsWeak e (fun k => -(P k).adjoint) μ Ω (fun x => N x (p.snd x))
      (fun x => f x - M x (p.fst x)) := by
  have h1 := graphZero_adjoint_iff (e := e) (P := P) (coefOp N hN p.snd) (f - coefOp M hM p.fst)
  have h2 : IsWeak e (fun k => -(P k).adjoint) μ Ω (coefOp N hN p.snd)
      (f - coefOp M hM p.fst : Lp F 2 (μ.restrict Ω)) ↔
      IsWeak e (fun k => -(P k).adjoint) μ Ω (fun x => N x (p.snd x))
        (fun x => f x - M x (p.fst x)) := by
    have e1 := coeFn_coefOp hN p.snd
    have e2 : (f - coefOp M hM p.fst : Lp F 2 (μ.restrict Ω)) =ᵐ[μ.restrict Ω]
        fun x => f x - M x (p.fst x) := by
      filter_upwards [Lp.coeFn_sub f (coefOp M hM p.fst), coeFn_coefOp hM p.fst] with x hx hx'
      rw [hx, Pi.sub_apply, hx']
    exact ⟨fun h => h.congr e1 e2, fun h => h.congr e1.symm e2.symm⟩
  rw [← h2, ← h1]
  refine forall₂_congr fun q _ => ?_
  rw [← inner_coefOp hN, ← inner_coefOp hM, ← L2.inner_def, inner_sub_left, eq_sub_iff_add_eq]

end Coefficients

end Geomnum
