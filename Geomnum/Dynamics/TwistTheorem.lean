/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.TwistNewton
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Invariant curves of exact symplectic maps near an approximately invariant curve

`F` is a real-analytic exact symplectic map with `|DF - 1| ≤ h M` on an open set `V ⊆ ℂ²`, and
`K₀ = (X₀, Y₀)` is a holomorphic curve on the strip `S_ρ` with `F(K₀(θ)) = K₀(θ + τ) + O(h ε)`.

`exists_invariant_curve`: if `|τ| ≤ h M`, `|e^{2πikτ} - 1| ≥ (h/M) |k|^{-ν}` and the mean shear per
step of `K₀` is at least `h/M`, then for `ε ≤ ε₀` there is a curve `K` on `S_{ρ/2}` with

  `F(K(θ)) = K(θ + τ)`,  `|K - K₀| + |K' - K₀'| ≤ C ε`.

`ε₀` and `C` depend on `M`, `ν`, `ρ` and the distance `r` of `K₀` to the boundary of `V`, not on `h`.
`exists_invariant_circle` is the case `K₀(θ) = (θ, y₀)` of a perturbed twist map of the annulus.

The proof iterates `newton_step` on strips of width `ρ/2 + (ρ/2) 2^{-n}`.
-/

open Set Filter Topology Complex

namespace Geomnum

variable {V : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ × ℂ} {F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ} {P : ℂ × ℂ → ℂ}
  {e : ℂ} {h M ρ τ η : ℝ} {X Y X₀ Y₀ : ℂ → ℂ}

theorem ExactMap.mono (hF : ExactMap V F F' P e h M) (hh : 0 ≤ h) {M' : ℝ} (hM : M ≤ M') :
    ExactMap V F F' P e h M' :=
  { hF with
    near := fun z hz => (hF.near z hz).trans (by gcongr)
    lip := fun z hz w hw => (hF.lip z hz w hw).trans (by gcongr) }

theorem norm_square_sub_le {u u₀ : ℂ × ℂ} (h1 : ‖u‖ ≤ M) (h0 : ‖u₀‖ ≤ M) (hη : ‖u - u₀‖ ≤ η) :
    ‖(u.1 ^ 2 + u.2 ^ 2) - (u₀.1 ^ 2 + u₀.2 ^ 2)‖ ≤ 4 * M * η := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h1
  have e : (u.1 ^ 2 + u.2 ^ 2) - (u₀.1 ^ 2 + u₀.2 ^ 2) =
      (u - u₀).1 * (u.1 + u₀.1) + (u - u₀).2 * (u.2 + u₀.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have a1 := (norm_fst_le (u - u₀)).trans hη
  have a2 := (norm_snd_le (u - u₀)).trans hη
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have b1 : ‖u.1 + u₀.1‖ ≤ 2 * M := (norm_add_le _ _).trans (by
    linarith [(norm_fst_le u).trans h1, (norm_fst_le u₀).trans h0])
  have b2 : ‖u.2 + u₀.2‖ ≤ 2 * M := (norm_add_le _ _).trans (by
    linarith [(norm_snd_le u).trans h1, (norm_snd_le u₀).trans h0])
  rw [e]
  calc _ ≤ η * (2 * M) + η * (2 * M) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]; gcongr
    _ = _ := by ring

theorem norm_conormal_sub_le (hM : 1 ≤ M) {z : ℂ} (h1 : ‖tangent X Y z‖ ≤ M)
    (h0 : ‖tangent X₀ Y₀ z‖ ≤ M) (hη : ‖tangent X Y z - tangent X₀ Y₀ z‖ ≤ η)
    (d1 : M⁻¹ ≤ ‖deriv X z ^ 2 + deriv Y z ^ 2‖) (d0 : M⁻¹ ≤ ‖deriv X₀ z ^ 2 + deriv Y₀ z ^ 2‖) :
    ‖conormal X Y z - conormal X₀ Y₀ z‖ ≤ 5 * M ^ 4 * η := by
  have hM0 : 0 < M := by linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hd := norm_square_sub_le h1 h0 hη
  simp only [tangent] at h1 h0 hη hd
  obtain ⟨d, hd'⟩ : ∃ d, d = deriv X z ^ 2 + deriv Y z ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = deriv X₀ z ^ 2 + deriv Y₀ z ^ 2 := ⟨_, rfl⟩
  rw [← hd'] at d1 hd
  rw [← hc'] at d0 hd
  have hd0 : d ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) d1)
  have hc0 : c ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) d0)
  have i1 : ‖d⁻¹‖ ≤ M := by rw [norm_inv]; exact inv_le_of_inv_le₀ hM0 d1
  have i0 : ‖c⁻¹‖ ≤ M := by rw [norm_inv]; exact inv_le_of_inv_le₀ hM0 d0
  have i2 : ‖d⁻¹ - c⁻¹‖ ≤ 4 * M ^ 3 * η := by
    have : d⁻¹ - c⁻¹ = -(d - c) * d⁻¹ * c⁻¹ := by field_simp; ring
    rw [this, norm_mul, norm_mul, norm_neg]
    calc _ ≤ 4 * M * η * M * M := by gcongr
      _ = _ := by ring
  have key : ∀ a b : ℂ, ‖b‖ ≤ M → ‖a - b‖ ≤ η → ‖a * d⁻¹ - b * c⁻¹‖ ≤ 5 * M ^ 4 * η :=
    fun a b hb hab => by
      have : a * d⁻¹ - b * c⁻¹ = (a - b) * d⁻¹ + b * (d⁻¹ - c⁻¹) := by ring
      rw [this]
      calc _ ≤ η * M + M * (4 * M ^ 3 * η) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]; gcongr
        _ = M ^ 1 * η + 4 * M ^ 4 * η := by ring
        _ ≤ M ^ 4 * η + 4 * M ^ 4 * η := by gcongr; norm_num [hM]
        _ = _ := by ring
  have a1 := (norm_fst_le _).trans hη
  have a2 := (norm_snd_le _).trans hη
  simp only [Prod.fst_sub, Prod.snd_sub] at a1 a2
  simp only [conormal, ← hd', ← hc', Prod.mk_sub_mk]
  refine norm_mk_le (key _ _ ?_ ?_) (key _ _ ((norm_fst_le _).trans h0) a1)
  · rw [norm_neg]; exact (norm_snd_le _).trans h0
  · rw [show -deriv Y z - -deriv Y₀ z = -(deriv Y z - deriv Y₀ z) by ring, norm_neg]; exact a2

/-- The bounds of `K₀` persist for `C¹`-close curves. -/
theorem nondeg_of_close (hF : ExactMap V F F' P e h M) (hK₀ : CurveOn ρ e X₀ Y₀)
    (hK : CurveOn ρ e X Y) (hG : Nondeg F' ρ h (M / 2) τ X₀ Y₀) (hM : 1 ≤ M) (hh : 0 < h)
    (hτ : |τ| ≤ h * M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδρ : δ < ρ)
    (hV₀ : ∀ z ∈ strip ρ, (X₀ z, Y₀ z) ∈ V) (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V)
    (c0 : ∀ z ∈ strip ρ, ‖((X z, Y z) : ℂ × ℂ) - (X₀ z, Y₀ z)‖ ≤ η)
    (c1 : ∀ z ∈ strip ρ, ‖tangent X Y z - tangent X₀ Y₀ z‖ ≤ η) (hη : 42 * M ^ 8 * η ≤ δ) :
    Nondeg F' ρ h M τ X Y := by
  have hρ : 0 < ρ := hδ.trans hδρ
  have hM0 : 0 < M := by linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (c0 0 (by simpa [strip] using hρ))
  have q1 : 42 * (M ^ 2 * η) ≤ 1 := by
    have : M ^ 2 * η ≤ M ^ 8 * η := by gcongr; norm_num [hM]
    linarith
  have q2 : η ≤ M ^ 2 * η := le_mul_of_one_le_left hη0 (one_le_pow₀ hM)
  have t0 : ∀ z ∈ strip ρ, ‖tangent X₀ Y₀ z‖ ≤ M := fun z hz => (hG.tan z hz).trans (by linarith)
  have t1 : ∀ z ∈ strip ρ, ‖tangent X Y z‖ ≤ M := fun z hz => by
    have := norm_sub_norm_le (tangent X Y z) (tangent X₀ Y₀ z)
    linarith [c1 z hz, hG.tan z hz]
  have eM : (M / 2)⁻¹ = M⁻¹ + M⁻¹ := by field_simp; norm_num
  have hMi : 0 < M⁻¹ := by positivity
  have d0 : ∀ z ∈ strip ρ, M⁻¹ ≤ ‖deriv X₀ z ^ 2 + deriv Y₀ z ^ 2‖ := fun z hz => by
    have := hG.inv z hz
    rw [eM] at this; linarith
  have q3 : 4 * M * η ≤ M⁻¹ := by
    rw [← one_div, le_div_iff₀ hM0]; nlinarith
  have d1 : ∀ z ∈ strip ρ, M⁻¹ ≤ ‖deriv X z ^ 2 + deriv Y z ^ 2‖ := fun z hz => by
    have a1 := hG.inv z hz
    have a2 := norm_square_sub_le (t1 z hz) (t0 z hz) (c1 z hz)
    simp only [tangent] at a2
    have a3 := norm_sub_norm_le (deriv X₀ z ^ 2 + deriv Y₀ z ^ 2) (deriv X z ^ 2 + deriv Y z ^ 2)
    rw [norm_sub_rev] at a3
    rw [eM] at a1; linarith
  refine ⟨t1, d1, ?_⟩
  -- the shear
  have G0 : Nondeg F' ρ h M τ X₀ Y₀ := ⟨t0, d0, le_trans (by gcongr; linarith) hG.shear⟩
  have hn0 : ∀ z ∈ strip ρ, ‖conormal X₀ Y₀ z‖ ≤ M ^ 2 := G0.norm_conormal hM
  have hne : ∀ z ∈ strip ρ, deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hMi.trans_le (d1 z hz))
  have hn1 : ∀ z ∈ strip ρ, ‖conormal X Y z‖ ≤ M ^ 2 := fun z hz => by
    have h2 : ‖(deriv X z ^ 2 + deriv Y z ^ 2)⁻¹‖ ≤ M := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ hM0 (d1 z hz)
    have h3 : ‖deriv X z‖ ≤ M := (norm_fst_le (tangent X Y z)).trans (t1 z hz)
    have h4 : ‖deriv Y z‖ ≤ M := (norm_snd_le (tangent X Y z)).trans (t1 z hz)
    rw [sq]
    refine norm_mk_le ?_ ?_
    · rw [norm_mul, norm_neg]; gcongr
    · rw [norm_mul]; gcongr
  have hnd : ∀ z ∈ strip ρ, ‖conormal X Y z - conormal X₀ Y₀ z‖ ≤ 5 * M ^ 4 * η := fun z hz =>
    norm_conormal_sub_le hM (t1 z hz) (t0 z hz) (c1 z hz) (d1 z hz) (d0 z hz)
  have pN := periodic_conormal hK hne
  have pN0 := periodic_conormal hK₀ (G0.ne hM)
  have sh : ∀ (f : ℂ → ℂ × ℂ) (A : ℝ), PeriodicOn₂ ρ f → (∀ z ∈ strip ρ, ‖f z‖ ≤ A) →
      ∀ x : ℝ, ‖f (x + τ) - f x‖ ≤ A / δ * |τ| := fun f A pf bf x => by
    have hx := ofReal_mem_strip (show 0 < ρ - δ by linarith) x
    exact norm_mk_le (pf.1.norm_shift_sub_le hδ (fun w hw => (norm_fst_le _).trans (bf w hw)) τ x hx)
      (pf.2.norm_shift_sub_le hδ (fun w hw => (norm_snd_le _).trans (bf w hw)) τ x hx)
  have pS : PeriodicOn ρ (shear F' τ X Y) := (periodic_push hF hK hV hne).area (pN.shift τ)
  have pS0 : PeriodicOn ρ (shear F' τ X₀ Y₀) :=
    (periodic_push hF hK₀ hV₀ (G0.ne hM)).area (pN0.shift τ)
  have key : ∀ x : ℝ, ‖shear F' τ X₀ Y₀ x - shear F' τ X Y x‖ ≤ h / M := fun x => by
    have hx := ofReal_mem_strip hρ x
    have hxt := (add_ofReal_mem_strip τ).2 hx
    have s1 := sh _ _ pN hn1 x
    have s2 := sh (fun z => conormal X Y z - conormal X₀ Y₀ z) _
      ⟨pN.1.sub pN0.1, pN.2.sub pN0.2⟩ hnd x
    have o1 := (F' (X x, Y x) - F' (X₀ x, Y₀ x)).le_of_opNorm_le
      ((hF.lip _ (hV x hx) _ (hV₀ x hx)).trans
        (mul_le_mul_of_nonneg_left (c0 x hx) (by positivity))) (conormal X Y x)
    have o2 := (F' (X₀ x, Y₀ x) - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_of_opNorm_le
      (hF.near _ (hV₀ x hx)) (conormal X Y x - conormal X₀ Y₀ x)
    have o3 := (F' (X₀ x, Y₀ x) - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_of_opNorm_le
      (hF.near _ (hV₀ x hx)) (conormal X₀ Y₀ x)
    have n1 := hn1 x hx
    have n0 := hn0 x hx
    have nd := hnd x hx
    have n1' := hn1 _ hxt
    have nd' := hnd _ hxt
    generalize hA : F' (X x, Y x) = A at *
    generalize hB : F' (X₀ x, Y₀ x) = B at *
    have es : shear F' τ X₀ Y₀ x - shear F' τ X Y x =
        -(area ((A - B) (conormal X Y x)) (conormal X Y (x + τ)) +
          area ((B - ContinuousLinearMap.id ℂ (ℂ × ℂ)) (conormal X Y x - conormal X₀ Y₀ x))
            (conormal X Y (x + τ)) +
          area ((B - ContinuousLinearMap.id ℂ (ℂ × ℂ)) (conormal X₀ Y₀ x))
            (conormal X Y (x + τ) - conormal X₀ Y₀ (x + τ)) +
          area (conormal X Y x - conormal X₀ Y₀ x) (conormal X Y (x + τ) - conormal X Y x) +
          area (conormal X₀ Y₀ x) ((conormal X Y (x + τ) - conormal X₀ Y₀ (x + τ)) -
            (conormal X Y x - conormal X₀ Y₀ x))) := by
      simp only [shear, pushNormal, area, hA, hB, sub_apply, map_sub, ContinuousLinearMap.id_apply,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hD : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have r1 := (norm_area_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (o1.trans (mul_le_mul_of_nonneg_left n1 (by positivity))) zero_le_two) n1' (norm_nonneg _)
      (by positivity))
    have r2 := (norm_area_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (o2.trans (mul_le_mul_of_nonneg_left nd (by positivity))) zero_le_two) n1' (norm_nonneg _)
      (by positivity))
    have r3 := (norm_area_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (o3.trans (mul_le_mul_of_nonneg_left n0 (by positivity))) zero_le_two) nd' (norm_nonneg _)
      (by positivity))
    have r4 := (norm_area_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left nd zero_le_two)
      (s1.trans (mul_le_mul_of_nonneg_left hτ (by positivity))) (norm_nonneg _) (by positivity))
    have r5 := (norm_area_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left n0 zero_le_two)
      (s2.trans (mul_le_mul_of_nonneg_left hτ (by positivity))) (norm_nonneg _) (by positivity))
    rw [es, norm_neg]
    have hw : 0 ≤ h * η := by positivity
    have m1 : h * η * M ^ 5 ≤ h * η * M ^ 7 * (1 / δ) := by
      calc _ = h * η * M ^ 5 * 1 := by ring
        _ ≤ _ := by gcongr; norm_num [hM]
    have m2 : h * η * M ^ 7 ≤ h * η * M ^ 7 * (1 / δ) := le_mul_of_one_le_right (by positivity) hD
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add r1 r2)) r3))
          r4)) r5)
      _ = 2 * (h * η * M ^ 5) + 20 * (h * η * M ^ 7) + 20 * (h * η * M ^ 7 * (1 / δ)) := by ring
      _ ≤ 42 * (h * η * M ^ 7 * (1 / δ)) := by linarith
      _ = h / M * ((42 * M ^ 8 * η) / δ) := by field_simp
      _ ≤ h / M * 1 := by gcongr; rw [div_le_iff₀ hδ]; linarith
      _ = _ := mul_one _
  have b1 := norm_mean_le (f := fun z => shear F' τ X₀ Y₀ z - shear F' τ X Y z) key
  rw [pS0.mean_sub pS hρ] at b1
  have b2 := norm_sub_norm_le (mean (shear F' τ X₀ Y₀)) (mean (shear F' τ X Y))
  have b3 := hG.shear
  rw [show h / (M / 2) = h / M + h / M by field_simp; norm_num] at b3
  linarith

/-- The curve after `n` Newton steps. -/
structure Stage (F : ℂ × ℂ → ℂ × ℂ) (e : ℂ) (h ρ τ η ε σ : ℝ) (X₀ Y₀ : ℂ → ℂ) (n : ℕ)
    (K : (ℂ → ℂ) × (ℂ → ℂ)) : Prop where
  curve : CurveOn (ρ / 2 + ρ / 2 * (1 / 2) ^ n) e K.1 K.2
  close : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n),
    ‖((K.1 z, K.2 z) : ℂ × ℂ) - (X₀ z, Y₀ z)‖ ≤ η * (1 - (1 / 2) ^ n)
  close' : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n),
    ‖tangent K.1 K.2 z - tangent X₀ Y₀ z‖ ≤ η * (1 - (1 / 2) ^ n)
  error : ∀ z ∈ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n), ‖curveError F τ K.1 K.2 z‖ ≤ h * (ε * σ ^ n)

theorem stage_step {ν : ℕ} {ε r : ℝ} (hF : ExactMap V F F' P e h M) (hK₀ : CurveOn ρ e X₀ Y₀)
    (hG : Nondeg F' ρ h (M / 2) τ X₀ Y₀) (hM : 1 ≤ M) (hh : 0 < h) (hhM : h * M ≤ 1)
    (hτ : |τ| ≤ h * M) (hdio : ∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : ∀ z ∈ strip ρ, Metric.closedBall (X₀ z, Y₀ z) r ⊆ V)
    (hε : 0 ≤ ε) (hη : η = 2 * newtonConst ν M * ε / (ρ / 12) ^ (2 * ν + 5))
    (hη1 : 84 * M ^ 8 * η ≤ ρ) (hη2 : 2 * η ≤ r)
    (hσ : 4 * M * newtonConst ν M ^ 2 * ε / (ρ / 12) ^ (2 * (2 * ν + 4)) ≤ (1 / 2) ^ (4 * ν + 9))
    (n : ℕ) (K : (ℂ → ℂ) × (ℂ → ℂ)) (hK : Stage F e h ρ τ η ε ((1 / 2) ^ (4 * ν + 9)) X₀ Y₀ n K) :
    ∃ K', Stage F e h ρ τ η ε ((1 / 2) ^ (4 * ν + 9)) X₀ Y₀ (n + 1) K' ∧
      ∀ z ∈ strip (ρ / 2), dist (K.1 z, K.2 z) (K'.1 z, K'.2 z) ≤ η / 2 * (1 / 2) ^ n := by
  obtain ⟨X, Y⟩ := K
  obtain ⟨kc, k0, k1, kE⟩ := hK
  simp only at kc k0 k1 kE
  have hQ0 : 0 ≤ newtonConst ν M := by unfold newtonConst; positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hs : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
  have hσn : ((1 / 2 : ℝ) ^ (4 * ν + 9)) ^ n = ((1 / 2) ^ n) ^ (4 * ν + 9) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hσn1 : ((1 / 2 : ℝ) ^ (4 * ν + 9)) ^ (n + 1) =
      ((1 / 2) ^ n) ^ (4 * ν + 9) * (1 / 2) ^ (4 * ν + 9) := by rw [pow_succ, hσn]
  rw [hσn] at kE
  have ht0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have ht1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  generalize (1 / 2 : ℝ) ^ n = t at *
  obtain ⟨d, hd⟩ : ∃ d, d = ρ / 12 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  rw [← hd] at hη hσ
  have hδ : 0 < d * t := by positivity
  have hδ1 : d * t ≤ 1 := by nlinarith
  have hρt : ρ * t ≤ ρ := by nlinarith
  have hρt0 : 0 < ρ * t := by positivity
  have hδe : d * t = ρ * t / 12 := by rw [hd]; ring
  have hsub : strip (ρ / 2 + ρ / 2 * t) ⊆ strip ρ := strip_mono (by linarith)
  have hηt : η * (1 - t) ≤ η := by nlinarith
  have hr' : ∀ z ∈ strip (ρ / 2 + ρ / 2 * t), Metric.closedBall (X z, Y z) (r / 2) ⊆ V :=
    fun z hz => (Metric.closedBall_subset_closedBall' (by
      rw [dist_eq_norm]; linarith [k0 z hz])).trans (hr z (hsub hz))
  have hr0 : 0 ≤ r := by linarith
  have hG' : Nondeg F' (ρ / 2 + ρ / 2 * t) h M τ X Y := by
    refine nondeg_of_close hF (hK₀.mono (by linarith)) kc
      ⟨fun z hz => hG.tan z (hsub hz), fun z hz => hG.inv z (hsub hz), hG.shear⟩ hM hh hτ
      (show 0 < ρ / 2 by positivity) (by linarith) (by linarith)
      (fun z hz => hr z (hsub hz) (Metric.mem_closedBall_self hr0))
      (fun z hz => hr' z hz (Metric.mem_closedBall_self (by linarith)))
      (fun z hz => (k0 z hz).trans hηt) (fun z hz => (k1 z hz).trans hηt) (by linarith)
  -- size of the correction
  have c1 : newtonConst ν M * (ε * t ^ (4 * ν + 9)) / (d * t) ^ (2 * ν + 4) =
      η / 2 * d * t ^ (2 * ν + 5) := by
    rw [hη, mul_pow, show 4 * ν + 9 = (2 * ν + 5) + (2 * ν + 4) by ring, pow_add t (2 * ν + 5),
      show 2 * ν + 5 = (2 * ν + 4) + 1 by ring, pow_succ d]
    field_simp
    ring
  have c2 : newtonConst ν M * (ε * t ^ (4 * ν + 9)) / (d * t) ^ (2 * ν + 4) ≤ η / 2 * t * (d * t) := by
    rw [c1]
    have : t ^ (2 * ν + 5) ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    calc _ ≤ η / 2 * d * t ^ 2 := by gcongr
      _ = _ := by ring
  have c3 : η / 2 * t * (d * t) ≤ η / 2 * t := mul_le_of_le_one_right (by positivity) hδ1
  have c4 : η / 2 * t ≤ η / 2 := mul_le_of_le_one_right (by positivity) ht1
  obtain ⟨A, B, pA, pB, rA, rB, bAB, bE⟩ := newton_step (ν := ν) hF kc hG' hM hh hhM hτ hdio hδ hδ1
    (by linarith) hr' kE (by positivity) (by linarith)
  have w1 : ρ / 2 + ρ / 2 * (t / 2) = ρ / 2 + ρ / 2 * t - 2 * (d * t) - d * t := by linarith
  have w2 : strip (ρ / 2 + ρ / 2 * (t / 2)) ⊆ strip (ρ / 2 + ρ / 2 * t - 2 * (d * t)) :=
    strip_mono (by linarith)
  have w3 : strip (ρ / 2 + ρ / 2 * t - 2 * (d * t)) ⊆ strip (ρ / 2 + ρ / 2 * t) :=
    strip_mono (by linarith)
  refine ⟨(fun z => X z + A z, fun z => Y z + B z), ⟨?_, ?_, ?_, ?_⟩, fun z hz => ?_⟩
  · rw [hs]
    exact ((kc.mono (by linarith)).add pA pB rA rB).mono (by linarith)
  · rw [hs]
    intro z hz
    have e : ((X z + A z, Y z + B z) : ℂ × ℂ) - (X₀ z, Y₀ z) = ((X z, Y z) - (X₀ z, Y₀ z)) + (A z, B z) := by
      ext <;> simp <;> ring
    simp only
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [k0 z (w3 (w2 hz)), bAB z (w2 hz)]
  · rw [hs]
    intro z hz
    have hz3 := w3 (w2 hz)
    have hz2 := w2 hz
    rw [w1] at hz
    have a1 := pA.norm_deriv_le hδ (fun w hw => ((norm_fst_le _).trans (bAB w hw)).trans c2) z hz
    have a2 := pB.norm_deriv_le hδ (fun w hw => ((norm_snd_le _).trans (bAB w hw)).trans c2) z hz
    rw [mul_div_cancel_right₀ _ hδ.ne'] at a1 a2
    have e1 : deriv (fun z => X z + A z) z = deriv X z + deriv A z :=
      deriv_fun_add (kc.diffX.differentiableAt ((isOpen_strip _).mem_nhds hz3))
        (pA.hasDerivAt hz2).differentiableAt
    have e2 : deriv (fun z => Y z + B z) z = deriv Y z + deriv B z :=
      deriv_fun_add (kc.perY.hasDerivAt hz3).differentiableAt (pB.hasDerivAt hz2).differentiableAt
    have e : tangent (fun z => X z + A z) (fun z => Y z + B z) z - tangent X₀ Y₀ z =
        (tangent X Y z - tangent X₀ Y₀ z) + (deriv A z, deriv B z) := by
      simp only [tangent, e1, e2]
      ext <;> simp <;> ring
    simp only
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [k1 z hz3, norm_mk_le a1 a2]
  · rw [hs, hσn1]
    intro z hz
    refine (bE z (w2 hz)).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
    have ht2 : t ^ (2 * (2 * ν + 4)) ≠ 0 := by positivity
    have hd2 : d ^ (2 * (2 * ν + 4)) ≠ 0 := by positivity
    calc _ = 4 * M * newtonConst ν M ^ 2 * ε / d ^ (2 * (2 * ν + 4)) * (ε * t ^ (4 * ν + 9)) * t := by
          rw [mul_pow d t, show 4 * ν + 9 = 2 * (2 * ν + 4) + 1 by ring, pow_succ t]
          field_simp
      _ ≤ (1 / 2) ^ (4 * ν + 9) * (ε * t ^ (4 * ν + 9)) * 1 := by gcongr
      _ = _ := by ring
  · have hz2 : z ∈ strip (ρ / 2 + ρ / 2 * t - 2 * (d * t)) := strip_mono (by linarith) hz
    rw [dist_comm, dist_eq_norm]
    have e : ((X z + A z, Y z + B z) : ℂ × ℂ) - (X z, Y z) = (A z, B z) := by ext <;> simp
    simp only
    rw [e]
    linarith [bAB z hz2]

/-- **Invariant curves** (Moser's twist theorem in a posteriori form, uniform in the step `h`). -/
theorem exists_invariant_curve (ν : ℕ) {M ρ r : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r) : ∃ ε₀ > 0, ∃ C > 0, ∀ (V : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ × ℂ)
      (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (P : ℂ × ℂ → ℂ) (e : ℂ) (h τ ε : ℝ) (X₀ Y₀ : ℂ → ℂ),
      ExactMap V F F' P e h M → 0 < h → h * (2 * M) ≤ 1 → |τ| ≤ h * M →
      (∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) →
      CurveOn ρ e X₀ Y₀ → Nondeg F' ρ h M τ X₀ Y₀ →
      (∀ z ∈ strip ρ, Metric.closedBall (X₀ z, Y₀ z) r ⊆ V) →
      0 ≤ ε → ε ≤ ε₀ → (∀ z ∈ strip ρ, ‖curveError F τ X₀ Y₀ z‖ ≤ h * ε) →
      ∃ X Y : ℂ → ℂ, CurveOn (ρ / 2) e X Y ∧
        (∀ z ∈ strip (ρ / 2), F (X z, Y z) = (X (z + τ), Y (z + τ))) ∧
        (∀ z ∈ strip (ρ / 2), ‖((X z, Y z) : ℂ × ℂ) - (X₀ z, Y₀ z)‖ ≤ C * ε) ∧
        (∀ z ∈ strip (ρ / 2), ‖tangent X Y z - tangent X₀ Y₀ z‖ ≤ C * ε) ∧
        ∀ z ∈ strip (ρ / 2), tangent X Y z ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by linarith
  have hQ : 0 < newtonConst ν m := by unfold newtonConst; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * newtonConst ν m / (ρ / 12) ^ (2 * ν + 5) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * m * newtonConst ν m ^ 2 / (ρ / 12) ^ (2 * (2 * ν + 4)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨min (ρ / (84 * m ^ 8 * C)) (min (r / (2 * C)) ((1 / 2) ^ (4 * ν + 9) / c)), by positivity,
    C, hC0, ?_⟩
  intro V F F' P e h τ ε X₀ Y₀ hF hh hhM hτ hdio hK₀ hG hr hε hε0 hE
  have l1 := (le_div_iff₀ (by positivity)).1 (hε0.trans (min_le_left _ _))
  have l2 := (le_div_iff₀ (by positivity)).1 (hε0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l3 := (le_div_iff₀ (by positivity)).1 (hε0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [← hm] at hhM
  have hMm : M ≤ m := by linarith
  have hF' := hF.mono hh.le hMm
  have hG' : Nondeg F' ρ h (m / 2) τ X₀ Y₀ := by rwa [hm, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (1 / 2) ^ (4 * ν + 9) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by rw [hσ]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have step := stage_step (ν := ν) (ε := ε) (η := C * ε) hF' hK₀ hG' hm1 hh hhM
    (hτ.trans (by gcongr)) (fun k hk => le_trans (by gcongr) (hdio k hk)) hρ hρ1 hr hε
    (by rw [hC]; ring) (by linarith) (by linarith)
    (by rw [show 4 * m * newtonConst ν m ^ 2 * ε / (ρ / 12) ^ (2 * (2 * ν + 4)) = ε * c by
      rw [hc]; ring]; exact l3)
  rw [← hσ] at step
  have base : Stage F e h ρ τ (C * ε) ε σ X₀ Y₀ 0 (X₀, Y₀) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pow_zero, mul_one, add_halves]
    · exact hK₀
    · intro z _; simp
    · intro z _; simp
    · intro z hz; simpa using hE z hz
  let s : ∀ n, {K : (ℂ → ℂ) × (ℂ → ℂ) // Stage F e h ρ τ (C * ε) ε σ X₀ Y₀ n K} := fun n =>
    Nat.rec ⟨(X₀, Y₀), base⟩ (fun n K => ⟨(step n K.1 K.2).choose, (step n K.1 K.2).choose_spec.1⟩) n
  have hs : ∀ n, ∀ z ∈ strip (ρ / 2), dist (((s n).1.1 z, (s n).1.2 z) : ℂ × ℂ)
      ((s (n + 1)).1.1 z, (s (n + 1)).1.2 z) ≤ C * ε / 2 * (1 / 2) ^ n :=
    fun n => (step n (s n).1 (s n).2).choose_spec.2
  have hst := fun n => (s n).2
  generalize hx : (fun n => (s n).1.1) = x at *
  generalize hy : (fun n => (s n).1.2) = y at *
  have ex : ∀ n, (s n).1.1 = x n := fun n => congrFun hx n
  have ey : ∀ n, (s n).1.2 = y n := fun n => congrFun hy n
  simp only [ex, ey] at hs
  have ρn : ∀ n : ℕ, strip (ρ / 2) ⊆ strip (ρ / 2 + ρ / 2 * (1 / 2) ^ n) := fun n =>
    strip_mono (by have : 0 < ρ / 2 * (1 / 2) ^ n := by positivity
                   linarith)
  have kc : ∀ n, CurveOn (ρ / 2) e (x n) (y n) := fun n => by
    have := (hst n).curve.mono (show ρ / 2 ≤ _ from by
      have : 0 < ρ / 2 * (1 / 2) ^ n := by positivity
      linarith)
    rwa [ex, ey] at this
  have h1n : ∀ n : ℕ, C * ε * (1 - (1 / 2) ^ n) ≤ C * ε := fun n =>
    mul_le_of_le_one_right (by positivity) (by
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith)
  have k0 : ∀ n, ∀ z ∈ strip (ρ / 2), ‖((x n z, y n z) : ℂ × ℂ) - (X₀ z, Y₀ z)‖ ≤ C * ε :=
    fun n z hz => by
      have := ((hst n).close z (ρn n hz)).trans (h1n n)
      rwa [ex, ey] at this
  have k1 : ∀ n, ∀ z ∈ strip (ρ / 2), ‖tangent (x n) (y n) z - tangent X₀ Y₀ z‖ ≤ C * ε :=
    fun n z hz => by
      have := ((hst n).close' z (ρn n hz)).trans (h1n n)
      rwa [ex, ey] at this
  have kE : ∀ n, ∀ z ∈ strip (ρ / 2), ‖curveError F τ (x n) (y n) z‖ ≤ h * (ε * σ ^ n) :=
    fun n z hz => by
      have := (hst n).error z (ρn n hz)
      rwa [ex, ey] at this
  clear hst ex ey hx hy
  -- the limit
  have hlim : ∀ z, ∃ l : ℂ × ℂ, z ∈ strip (ρ / 2) →
      Tendsto (fun n => ((x n z, y n z) : ℂ × ℂ)) atTop (𝓝 l) := fun z => by
    by_cases hz : z ∈ strip (ρ / 2)
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1 / 2) (C * ε / 2) (by norm_num) fun n => hs n z hz)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose l hl using hlim
  have hrate : ∀ n, ∀ z ∈ strip (ρ / 2), dist ((x n z, y n z) : ℂ × ℂ) (l z) ≤
      C * ε / 2 * (1 / 2) ^ n / (1 - 1 / 2) := fun n z hz =>
    dist_le_of_le_geometric_of_tendsto (1 / 2) (C * ε / 2) (by norm_num) (fun n => hs n z hz)
      (hl z hz) n
  have hg : Tendsto (fun n : ℕ => C * ε / 2 * (1 / 2) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (C * ε / 2)).div_const (1 - 1 / 2)
    simpa using this
  have ux : TendstoLocallyUniformlyOn x (fun z => (l z).1) atTop (strip (ρ / 2)) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    filter_upwards [hg.eventually (gt_mem_nhds hδ)] with n hn z hz
    rw [dist_comm]
    exact lt_of_le_of_lt ((le_max_left _ _).trans (hrate n z hz)) hn
  have uy : TendstoLocallyUniformlyOn y (fun z => (l z).2) atTop (strip (ρ / 2)) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    filter_upwards [hg.eventually (gt_mem_nhds hδ)] with n hn z hz
    rw [dist_comm]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (hrate n z hz)) hn
  have hS := isOpen_strip (ρ / 2)
  have hρ2 : 0 < ρ / 2 := by positivity
  have h1mem : ∀ z ∈ strip (ρ / 2), z + 1 ∈ strip (ρ / 2) := fun z hz => by
    simpa using (add_ofReal_mem_strip (ρ := ρ / 2) (z := z) 1).2 hz
  have lx := fun z hz => (continuous_fst.tendsto _).comp (hl z hz)
  have ly := fun z hz => (continuous_snd.tendsto _).comp (hl z hz)
  have hcurve : CurveOn (ρ / 2) e (fun z => (l z).1) fun z => (l z).2 := by
    refine ⟨ux.differentiableOn (Eventually.of_forall fun n => (kc n).diffX) hS, fun z hz => ?_,
      ⟨uy.differentiableOn (Eventually.of_forall fun n => (kc n).perY.diff) hS, fun z hz => ?_⟩,
      fun t => ?_, fun t => ?_⟩
    · refine tendsto_nhds_unique (lx _ (h1mem z hz)) (((lx z hz).add_const e).congr fun n => ?_)
      exact ((kc n).perX z hz).symm
    · refine tendsto_nhds_unique (ly _ (h1mem z hz)) ((ly z hz).congr fun n => ?_)
      exact ((kc n).perY.per z hz).symm
    · have ht := ofReal_mem_strip hρ2 t
      refine tendsto_nhds_unique ((continuous_conj.tendsto _).comp (lx _ ht)) ((lx _ ht).congr
        fun n => ?_)
      exact ((kc n).realX t).symm
    · have ht := ofReal_mem_strip hρ2 t
      refine tendsto_nhds_unique ((continuous_conj.tendsto _).comp (ly _ ht)) ((ly _ ht).congr
        fun n => ?_)
      exact ((kc n).realY t).symm
  have c0 : ∀ z ∈ strip (ρ / 2), ‖l z - (X₀ z, Y₀ z)‖ ≤ C * ε := fun z hz =>
    le_of_tendsto ((hl z hz).sub_const _).norm (Eventually.of_forall fun n => k0 n z hz)
  have c1 : ∀ z ∈ strip (ρ / 2),
      ‖tangent (fun z => (l z).1) (fun z => (l z).2) z - tangent X₀ Y₀ z‖ ≤ C * ε := fun z hz => by
    have d1 := (ux.deriv (Eventually.of_forall fun n => (kc n).diffX) hS).tendsto_at hz
    have d2 := (uy.deriv (Eventually.of_forall fun n => (kc n).perY.diff) hS).tendsto_at hz
    exact le_of_tendsto ((d1.prodMk_nhds d2).sub_const _).norm (Eventually.of_forall fun n => k1 n z hz)
  have hsub : strip (ρ / 2) ⊆ strip ρ := strip_mono (by linarith)
  refine ⟨_, _, hcurve, fun z hz => ?_, c0, c1, fun z hz h0 => ?_⟩
  · have hzV : l z ∈ V := hr z (hsub hz) (by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [c0 z hz])
    have hzt := (add_ofReal_mem_strip τ).2 hz
    have e1 : Tendsto (fun n => curveError F τ (x n) (y n) z) atTop (𝓝 (F (l z) - l (z + τ))) :=
      ((hF.deriv _ hzV).continuousAt.tendsto.comp (hl z hz)).sub (hl _ hzt)
    have e2 : Tendsto (fun n => curveError F τ (x n) (y n) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => kE n z hz) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ0 hσ1).const_mul ε).const_mul h
    exact sub_eq_zero.1 (tendsto_nhds_unique e1 e2)
  · have a1 := hG'.inv z (hsub hz)
    have a2 := c1 z hz
    rw [h0, zero_sub, norm_neg] at a2
    have b1 : ‖deriv X₀ z‖ ≤ C * ε := (norm_fst_le _).trans a2
    have b2 : ‖deriv Y₀ z‖ ≤ C * ε := (norm_snd_le _).trans a2
    have b0 : 0 ≤ C * ε := by positivity
    have q0 : 84 * (C * ε) ≤ 84 * m ^ 8 * (C * ε) := by
      have : 1 ≤ m ^ 8 := one_le_pow₀ hm1
      nlinarith
    have q1 : 84 * (m * (C * ε)) ≤ 1 := by
      have : m ≤ m ^ 8 := le_self_pow₀ hm1 (by norm_num)
      have : m * (C * ε) ≤ m ^ 8 * (C * ε) := by gcongr
      linarith
    have a3 : ‖deriv X₀ z ^ 2 + deriv Y₀ z ^ 2‖ ≤ (C * ε) ^ 2 + (C * ε) ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow]; gcongr
    have a4 : (m / 2)⁻¹ * m = 2 := by field_simp
    have a5 := mul_le_mul_of_nonneg_right (a1.trans a3) (show 0 ≤ m by linarith)
    rw [a4] at a5
    have : C * ε ≤ 1 := by linarith
    nlinarith

/-- **Moser's twist theorem** near the circle `y = y₀` of the annulus: `F(x, y₀) = (x + τ, y₀) + O(h ε)`
and mean twist `∂F₁/∂y` at least `h/M`. The invariant circle is `C¹`-close to `y = y₀`. -/
theorem exists_invariant_circle (ν : ℕ) {M ρ r : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r) : ∃ ε₀ > 0, ∃ C > 0, ∀ (V : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ × ℂ)
      (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (P : ℂ × ℂ → ℂ) (h τ ε y₀ : ℝ),
      ExactMap V F F' P 1 h M → 0 < h → h * (2 * M) ≤ 1 → |τ| ≤ h * M →
      (∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) →
      h / M ≤ ‖mean fun z => (F' (z, y₀) (0, 1)).1‖ →
      (∀ z ∈ strip ρ, Metric.closedBall (z, (y₀ : ℂ)) r ⊆ V) →
      0 ≤ ε → ε ≤ ε₀ → (∀ z ∈ strip ρ, ‖F (z, y₀) - (z + τ, (y₀ : ℂ))‖ ≤ h * ε) →
      ∃ X Y : ℂ → ℂ, CurveOn (ρ / 2) 1 X Y ∧
        (∀ z ∈ strip (ρ / 2), F (X z, Y z) = (X (z + τ), Y (z + τ))) ∧
        (∀ z ∈ strip (ρ / 2), ‖((X z, Y z) : ℂ × ℂ) - (z, (y₀ : ℂ))‖ ≤ C * ε) ∧
        ∀ z ∈ strip (ρ / 2), ‖tangent X Y z - (1, 0)‖ ≤ C * ε := by
  obtain ⟨ε₀, h1, C, h2, H⟩ := exists_invariant_curve ν hM hρ hρ1 hr0
  refine ⟨ε₀, h1, C, h2, fun V F F' P h τ ε y₀ hF hh hhM hτ hdio htw hr hε hε0 hE => ?_⟩
  have ht : ∀ z, tangent (fun z => z) (fun _ => (y₀ : ℂ)) z = (1, 0) := fun z => by simp [tangent]
  have hN : ∀ z, conormal (fun z => z) (fun _ => (y₀ : ℂ)) z = (0, 1) := fun z => by simp [conormal]
  have hS : shear F' τ (fun z => z) (fun _ => (y₀ : ℂ)) = fun z => (F' (z, y₀) (0, 1)).1 := by
    funext z; simp [shear, pushNormal, hN, area]
  obtain ⟨X, Y, a1, a2, a3, a4, -⟩ := H V F F' P 1 h τ ε (fun z => z) (fun _ => y₀) hF hh hhM hτ hdio
    ⟨differentiableOn_id, fun _ _ => rfl, PeriodicOn.const _, fun x => conj_ofReal x,
      fun _ => conj_ofReal y₀⟩
    ⟨fun z _ => by rw [ht]; simpa [Prod.norm_def] using hM,
      fun z _ => by simpa using inv_le_one_of_one_le₀ hM, by rwa [hS]⟩ hr hε hε0 hE
  exact ⟨X, Y, a1, a2, a3, fun z hz => ht z ▸ a4 z hz⟩

end Geomnum
