/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Coercive
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Inhomogeneous boundary data

Let `V₀` be a closed subspace of `L² × L²`, such as the pairs `(u, P u)` with zero trace. Two fields
have the same boundary data if their difference lies in `V₀`, so the space of boundary data is the
quotient by `V₀`, and `mkQ` is the trace map. Every element of the quotient is the trace of a field
by definition, and no smoothness of the boundary is needed.

* `exists_unique_affine`: for uniformly positive definite `N` and `M` there is exactly one `p` with
  boundary data `τ` and `∫ ⟨N P p, P q⟩ + ⟨M p, q⟩ = ℓ(q)` for all `q ∈ V₀`.
* `exists_unique_affine_of_poincare`: the same for `M = 0` if `V₀` has a Poincaré inequality.
* `affine_bound`: `‖p‖ ≤ K (‖ℓ‖ + ‖τ‖)` with the quotient norm of `τ`.
* `cea_affine`: Céa's estimate for discrete solutions in `g_h + V_h`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Geomnum

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : H →L[ℝ] H →L[ℝ] ℝ} {c : ℝ}

/-- Céa's estimate for a coercive form on the whole space and `p`, `p_h` that agree on `V_h`. -/
theorem cea_of_eqOn (hc : 0 < c) (hco : ∀ u, c * ‖u‖ ^ 2 ≤ B u u) {Vh : Submodule ℝ H} {p ph : H}
    (h : ∀ q ∈ Vh, B p q = B ph q) {v : H} (hv : v - ph ∈ Vh) : ‖p - ph‖ ≤ ‖B‖ / c * ‖p - v‖ := by
  have horth : B (p - ph) (v - ph) = 0 := by
    rw [map_sub B, _root_.sub_apply, h _ hv, sub_self]
  have h1 : c * ‖p - ph‖ ^ 2 ≤ ‖B‖ * ‖p - ph‖ * ‖p - v‖ := by
    calc c * ‖p - ph‖ ^ 2 ≤ B (p - ph) (p - ph) := hco _
      _ = B (p - ph) (p - v) + B (p - ph) (v - ph) := by rw [← map_add]; congr 1; abel
      _ ≤ _ := by rw [horth, add_zero]; exact (le_abs_self _).trans (B.le_opNorm₂ _ _)
  rcases (norm_nonneg (p - ph)).eq_or_lt with h2 | h2
  · rw [← h2]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ h2
    linarith

/-- The solution is bounded by the load and the class of the solution modulo `V`. -/
theorem norm_le_of_eqOn (hc : 0 < c) (hco : ∀ u, c * ‖u‖ ^ 2 ≤ B u u) {V : Submodule ℝ H}
    {ℓ : H →L[ℝ] ℝ} {p : H} (h : ∀ q ∈ V, B p q = ℓ q) :
    ‖p‖ ≤ (1 / c + ‖B‖ / c + 1) * (‖ℓ‖ + ‖(Submodule.Quotient.mk p : H ⧸ V)‖) := by
  -- the estimate for every representative `g` of the boundary data
  have key : ∀ g : H, p - g ∈ V → ‖p‖ ≤ (1 / c + ‖B‖ / c + 1) * (‖ℓ‖ + ‖g‖) := fun g hg => by
    have h1 : c * ‖p - g‖ ^ 2 ≤ (‖ℓ‖ + ‖B‖ * ‖g‖) * ‖p - g‖ := by
      calc c * ‖p - g‖ ^ 2 ≤ B (p - g) (p - g) := hco _
        _ = ℓ (p - g) - B g (p - g) := by rw [map_sub B, _root_.sub_apply, h _ hg]
        _ ≤ ‖ℓ‖ * ‖p - g‖ + ‖B‖ * ‖g‖ * ‖p - g‖ := by
          have e1 := (le_abs_self _).trans (ℓ.le_opNorm (p - g))
          have e2 := (neg_abs_le _).trans' (neg_le_neg (B.le_opNorm₂ g (p - g)))
          linarith
        _ = _ := by ring
    have h2 : ‖p - g‖ ≤ (‖ℓ‖ + ‖B‖ * ‖g‖) / c := by
      rcases (norm_nonneg (p - g)).eq_or_lt with h3 | h3
      · rw [← h3]; positivity
      · rw [le_div_iff₀ hc]
        refine le_of_mul_le_mul_right ?_ h3
        linarith
    have h3 : ‖p‖ ≤ ‖p - g‖ + ‖g‖ := by simpa using norm_add_le (p - g) g
    have h4 : (‖ℓ‖ + ‖B‖ * ‖g‖) / c + ‖g‖ ≤ (1 / c + ‖B‖ / c + 1) * (‖ℓ‖ + ‖g‖) := by
      have e : (1 / c + ‖B‖ / c + 1) * (‖ℓ‖ + ‖g‖) = (‖ℓ‖ + ‖B‖ * ‖g‖) / c + ‖g‖ +
          (‖g‖ / c + ‖B‖ * ‖ℓ‖ / c + ‖ℓ‖) := by ring
      rw [e]
      have : 0 ≤ ‖g‖ / c + ‖B‖ * ‖ℓ‖ / c + ‖ℓ‖ := by positivity
      linarith
    linarith
  -- infimum over the representatives
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := 1 / c + ‖B‖ / c + 1
  have hK : 0 < K := by positivity
  obtain ⟨g, hg, hgn⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk p : H ⧸ V)
    (div_pos hε hK)
  have h5 := key g ((Submodule.Quotient.eq V).1 hg.symm)
  calc ‖p‖ ≤ K * (‖ℓ‖ + ‖g‖) := h5
    _ ≤ K * (‖ℓ‖ + (‖(Submodule.Quotient.mk p : H ⧸ V)‖ + ε / K)) := by gcongr
    _ = _ := by field_simp; ring

theorem exists_cea (hc : 0 < c) (hco : ∀ u, c * ‖u‖ ^ 2 ≤ B u u) :
    ∃ K, 0 ≤ K ∧ ∀ (Vh : Submodule ℝ H) (p ph : H), (∀ q ∈ Vh, B p q = B ph q) →
      ∀ v, v - ph ∈ Vh → ‖p - ph‖ ≤ K * ‖p - v‖ :=
  ⟨_, div_nonneg (norm_nonneg B) hc.le, fun _ _ _ h _ hv => cea_of_eqOn hc hco h hv⟩

theorem exists_bound (hc : 0 < c) (hco : ∀ u, c * ‖u‖ ^ 2 ≤ B u u) :
    ∃ K, 0 ≤ K ∧ ∀ (V : Submodule ℝ H) (ℓ : H →L[ℝ] ℝ) (p : H), (∀ q ∈ V, B p q = ℓ q) →
      ‖p‖ ≤ K * (‖ℓ‖ + ‖(Submodule.Quotient.mk p : H ⧸ V)‖) :=
  ⟨_, add_nonneg (add_nonneg (one_div_nonneg.2 hc.le) (div_nonneg (norm_nonneg B) hc.le))
    zero_le_one, fun _ _ _ h => norm_le_of_eqOn hc hco h⟩

end Abstract

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {Ω : Set E}
  {N : E → G →L[ℝ] G} {M : E → F →L[ℝ] F} {cN cM : ℝ}

local notation "𝓛" => WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))

theorem mkQ_eq_iff_sub_mem (V : Submodule ℝ 𝓛) (p g : 𝓛) : V.mkQ p = V.mkQ g ↔ p - g ∈ V :=
  Submodule.Quotient.eq V

/-- **Unique solvability with boundary data `τ`.** -/
theorem exists_unique_affine (hN : IsElliptic μ Ω N cN) (hM : IsElliptic μ Ω M cM)
    (V : Submodule ℝ 𝓛) [CompleteSpace V] (τ : 𝓛 ⧸ V) (ℓ : 𝓛 →L[ℝ] ℝ) :
    ∃! p, V.mkQ p = τ ∧ ∀ q ∈ V, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
      ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = ℓ q := by
  obtain ⟨g, rfl⟩ := V.mkQ_surjective τ
  set B := pairForm (coefOp N hN.bounded) (coefOp M hM.bounded) with hBdef
  have hB : ∀ p q : 𝓛, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
      ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = B p q := fun p q => by
    rw [hBdef, pairForm_apply, inner_coefOp, inner_coefOp]
  simp only [hB, mkQ_eq_iff_sub_mem]
  obtain ⟨p₀, ⟨h1, h2⟩, h3⟩ := exists_unique_weak hN hM V (ℓ - B g)
  simp only [hB, _root_.sub_apply] at h2 h3
  refine ⟨g + p₀, ⟨by simpa using h1, fun q hq => ?_⟩, fun p hp => ?_⟩
  · rw [map_add, _root_.add_apply, h2 q hq]; ring
  · rw [← h3 (p - g) ⟨hp.1, fun q hq => by rw [map_sub, _root_.sub_apply, hp.2 q hq]⟩]
    abel

/-- **Unique solvability with boundary data `τ`** for a form in the derivatives only. -/
theorem exists_unique_affine_of_poincare {C : ℝ} (hN : IsElliptic μ Ω N cN) (V : Submodule ℝ 𝓛)
    [CompleteSpace V] (hV : ∀ p ∈ V, ‖p.fst‖ ≤ C * ‖p.snd‖) (τ : 𝓛 ⧸ V) (ℓ : 𝓛 →L[ℝ] ℝ) :
    ∃! p, V.mkQ p = τ ∧ ∀ q ∈ V, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = ℓ q := by
  obtain ⟨g, rfl⟩ := V.mkQ_surjective τ
  set B : 𝓛 →L[ℝ] 𝓛 →L[ℝ] ℝ := pairForm (coefOp N hN.bounded) 0 with hBdef
  have hB : ∀ p q : 𝓛, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = B p q := fun p q => by
    rw [hBdef, pairForm_apply, inner_coefOp]; simp
  simp only [hB, mkQ_eq_iff_sub_mem]
  obtain ⟨p₀, ⟨h1, h2⟩, h3⟩ := exists_unique_weak_of_poincare hN V hV (ℓ - B g)
  simp only [hB, _root_.sub_apply] at h2 h3
  refine ⟨g + p₀, ⟨by simpa using h1, fun q hq => ?_⟩, fun p hp => ?_⟩
  · rw [map_add, _root_.add_apply, h2 q hq]; ring
  · rw [← h3 (p - g) ⟨hp.1, fun q hq => by rw [map_sub, _root_.sub_apply, hp.2 q hq]⟩]
    abel

/-- The form of two uniformly positive definite coefficients as a bounded coercive form. -/
theorem exists_coercive_form (hN : IsElliptic μ Ω N cN) (hM : IsElliptic μ Ω M cM) :
    ∃ (B : 𝓛 →L[ℝ] 𝓛 →L[ℝ] ℝ) (c : ℝ), 0 < c ∧ (∀ u, c * ‖u‖ ^ 2 ≤ B u u) ∧
      ∀ p q : 𝓛, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
        ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = B p q := by
  refine ⟨pairForm (coefOp N hN.bounded) (coefOp M hM.bounded), min cN cM,
    lt_min hN.pos hM.pos, fun u => ?_, fun p q => by
      rw [pairForm_apply, inner_coefOp, inner_coefOp]⟩
  have h1 := hN.coercive u.snd
  have h2 := hM.coercive u.fst
  rw [pairForm_apply, WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [min_le_left cN cM, min_le_right cN cM, sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]

/-- **Céa's estimate and stability** in one form. The constant depends only on `N` and `M`. If `p`
and `p_h` satisfy the same equations on `V_h`, then `p_h` is as close to `p` as any element of
`p_h + V_h`, up to the constant. -/
theorem cea_affine (hN : IsElliptic μ Ω N cN) (hM : IsElliptic μ Ω M cM) :
    ∃ K, 0 ≤ K ∧ ∀ (Vh : Submodule ℝ 𝓛) (p ph : 𝓛),
      (∀ q ∈ Vh, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
          ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ =
        (∫ x in Ω, ⟪N x (ph.snd x), q.snd x⟫_ℝ ∂μ) +
          ∫ x in Ω, ⟪M x (ph.fst x), q.fst x⟫_ℝ ∂μ) →
      ∀ v, Vh.mkQ v = Vh.mkQ ph → ‖p - ph‖ ≤ K * ‖p - v‖ := by
  obtain ⟨B, c, hc, hco, hB⟩ := exists_coercive_form hN hM
  simp only [hB, mkQ_eq_iff_sub_mem]
  exact exists_cea hc hco

/-- **Céa's estimate with boundary data** for a form in the derivatives only, on a space `V_h` with
a Poincaré inequality. The constant depends only on `N` and the Poincaré constant. If `p` and `p_h`
satisfy the same equations on `V_h`, then `p_h` is as close to `p` as any element of `p_h + V_h`, up
to the constant. -/
theorem cea_affine_of_poincare (hN : IsElliptic μ Ω N cN) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (Vh : Submodule ℝ 𝓛), (∀ q ∈ Vh, ‖q.fst‖ ≤ C * ‖q.snd‖) → ∀ p ph : 𝓛,
      (∀ q ∈ Vh, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ =
        ∫ x in Ω, ⟪N x (ph.snd x), q.snd x⟫_ℝ ∂μ) →
      ∀ v, Vh.mkQ v = Vh.mkQ ph → ‖p - ph‖ ≤ K * ‖p - v‖ := by
  set A := coefOp N hN.bounded
  have hcN := hN.pos
  refine ⟨1 + (|C| + 1) * (‖A‖ / cN), by positivity, fun Vh hV p ph h v hv => ?_⟩
  simp only [← inner_coefOp hN.bounded] at h
  have hm := (mkQ_eq_iff_sub_mem Vh v ph).1 hv
  set e := v - ph with he
  have hsnd : ‖(p - v).snd‖ ≤ ‖p - v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖(p - v).fst‖]
  have h1 : ⟪A e.snd, e.snd⟫_ℝ = -⟪A (p - v).snd, e.snd⟫_ℝ := by
    have h2 := h e hm
    rw [he, WithLp.sub_snd v, WithLp.sub_snd p, map_sub, map_sub, inner_sub_left, inner_sub_left,
      ← WithLp.sub_snd v, ← he, ← h2]
    ring
  have h3 : cN * ‖e.snd‖ ^ 2 ≤ ‖A‖ * ‖p - v‖ * ‖e.snd‖ := by
    calc cN * ‖e.snd‖ ^ 2 ≤ ⟪A e.snd, e.snd⟫_ℝ := hN.coercive _
      _ ≤ ‖A (p - v).snd‖ * ‖e.snd‖ := by
        rw [h1]; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))) (norm_nonneg _)
  have h4 : ‖e.snd‖ ≤ ‖A‖ / cN * ‖p - v‖ := by
    rcases (norm_nonneg e.snd).eq_or_lt with h5 | h5
    · rw [← h5]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hcN]
      refine le_of_mul_le_mul_right ?_ h5
      linarith
  have h5 : ‖e.fst‖ ≤ |C| * ‖e.snd‖ :=
    (hV _ hm).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have h6 : ‖e‖ ≤ ‖e.fst‖ + ‖e.snd‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg e.fst, norm_nonneg e.snd]
  calc ‖p - ph‖ = ‖(p - v) + e‖ := by rw [he]; congr 1; abel
    _ ≤ ‖p - v‖ + ‖e‖ := norm_add_le _ _
    _ ≤ ‖p - v‖ + (|C| + 1) * ‖e.snd‖ := by linarith
    _ ≤ ‖p - v‖ + (|C| + 1) * (‖A‖ / cN * ‖p - v‖) := by gcongr
    _ = _ := by ring

/-- **Continuous dependence** on the load and on the boundary data in the quotient norm. -/
theorem affine_bound (hN : IsElliptic μ Ω N cN) (hM : IsElliptic μ Ω M cM) :
    ∃ K, 0 ≤ K ∧ ∀ (V : Submodule ℝ 𝓛) (ℓ : 𝓛 →L[ℝ] ℝ) (p : 𝓛),
      (∀ q ∈ V, (∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ) +
        ∫ x in Ω, ⟪M x (p.fst x), q.fst x⟫_ℝ ∂μ = ℓ q) →
      ‖p‖ ≤ K * (‖ℓ‖ + ‖(Submodule.Quotient.mk p : 𝓛 ⧸ V)‖) := by
  obtain ⟨B, c, hc, hco, hB⟩ := exists_coercive_form hN hM
  simp only [hB]
  exact exists_bound hc hco

end Geomnum
