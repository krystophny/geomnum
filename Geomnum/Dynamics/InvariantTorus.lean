/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.Cohomological
import Geomnum.Dynamics.Reversible

/-!
# Orbit sums on an invariant torus with Diophantine rotation

Let `θ : (ℝ/ℤ)^d → X` carry the rotation by a Diophantine `ω` into a map `T`,
`T (θ y) = θ (y + ω)`, and let `f ∘ θ` be `C^n` with `n > ν + d` and `n`-th derivative
bounded by `M`. With `K` from `cohomologicalConst`:

* `abs_sum_invariantTorus_le`: `|∑_{j<N} f(T^j (θ y)) - N ⟨f ∘ θ⟩| ≤ 2 M K / γ`.
* `torusMean_odd_eq_zero`: if `T` is reversible under `ρ`, `ρ` maps the torus into itself
  and `f` is odd, then `⟨f ∘ θ⟩ = 0`, so the sums of `f` stay bounded.

The second statement follows from the mirror identity: the sum over `N` steps from
`ρ (T^N z)` is minus the sum over `N` steps from `T z`, and both equal
`N ⟨f ∘ θ⟩ + O(1)`.
-/

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : UnitAddTorus ι} {γ ν : ℝ}
  {X : Type*} {T ρ : X → X} {θ : UnitAddTorus ι → X} {f : X → ℝ} {n : ℕ} {M : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma iterate_invariantTorus (hθ : ∀ y, T (θ y) = θ (y + ω)) (j : ℕ) (y : UnitAddTorus ι) :
    T^[j] (θ y) = θ ((· + ω)^[j] y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, hθ, Function.iterate_succ_apply']

/-- Sums along an invariant Diophantine torus deviate from `N` times the mean by a bounded
amount. -/
theorem abs_sum_invariantTorus_le (hω : Diophantine ω γ ν) (hθ : ∀ y, T (θ y) = θ (y + ω))
    (hn : ν + Fintype.card ι < n) (hf : ContDiff ℝ n fun x : ι → ℝ => f (θ (toTorus x)))
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => f (θ (toTorus x))) x‖ ≤ M) (N : ℕ)
    (y : UnitAddTorus ι) :
    |birkhoffSum T f N (θ y) - N * torusMean (f ∘ θ)| ≤
      2 * (M / γ * cohomologicalConst ι n ν) := by
  have h := hω.abs_birkhoffSum_sub_le (g := f ∘ θ) hn hf hM N y
  have e : birkhoffSum T f N (θ y) = birkhoffSum (· + ω) (f ∘ θ) N y := by
    simp only [birkhoffSum, iterate_invariantTorus hθ, Function.comp_apply]
  rwa [e]

/-- An odd observable of a reversible map has zero mean on a `ρ`-symmetric invariant torus. -/
theorem torusMean_odd_eq_zero (hω : Diophantine ω γ ν) (hθ : ∀ y, T (θ y) = θ (y + ω))
    (hn : ν + Fintype.card ι < n) (hf : ContDiff ℝ n fun x : ι → ℝ => f (θ (toTorus x)))
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => f (θ (toTorus x))) x‖ ≤ M)
    (h : Reversible T ρ) (hρθ : ∀ y, ∃ y', ρ (θ y) = θ y') (hodd : ∀ z, f (ρ z) = -f z) :
    torusMean (f ∘ θ) = 0 := by
  set c := torusMean (f ∘ θ)
  set C := 2 * (M / γ * cohomologicalConst ι n ν)
  have hb : ∀ (N : ℕ) y, |birkhoffSum T f N (θ y) - N * c| ≤ C :=
    abs_sum_invariantTorus_le hω hθ hn hf hM
  have key : ∀ N : ℕ, (N : ℝ) * |2 * c| ≤ 2 * C := by
    intro N
    obtain ⟨y', hy'⟩ := hρθ ((· + ω)^[N] 0)
    have h1 := h.birkhoffSum_mirror hodd N (θ 0)
    rw [iterate_invariantTorus hθ, hy', hθ] at h1
    have h2 := abs_le.1 (hb N y')
    have h3 := abs_le.1 (hb N (0 + ω))
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  by_contra hc
  have hpos : 0 < |2 * c| := abs_pos.2 (mul_ne_zero two_ne_zero hc)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / |2 * c|)
  rw [div_lt_iff₀ hpos] at hN
  exact absurd (key N) (not_le.2 hN)

/-- **Bounded drift sums.** The sums of an odd observable along an orbit on a `ρ`-symmetric
invariant Diophantine torus stay bounded for all times. -/
theorem abs_sum_odd_invariantTorus_le (hω : Diophantine ω γ ν)
    (hθ : ∀ y, T (θ y) = θ (y + ω)) (hn : ν + Fintype.card ι < n)
    (hf : ContDiff ℝ n fun x : ι → ℝ => f (θ (toTorus x)))
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => f (θ (toTorus x))) x‖ ≤ M)
    (h : Reversible T ρ) (hρθ : ∀ y, ∃ y', ρ (θ y) = θ y') (hodd : ∀ z, f (ρ z) = -f z)
    (N : ℕ) (y : UnitAddTorus ι) :
    |birkhoffSum T f N (θ y)| ≤ 2 * (M / γ * cohomologicalConst ι n ν) := by
  have h1 := abs_sum_invariantTorus_le hω hθ hn hf hM N y
  rwa [torusMean_odd_eq_zero hω hθ hn hf hM h hρθ hodd, mul_zero, sub_zero] at h1

end Geomnum
