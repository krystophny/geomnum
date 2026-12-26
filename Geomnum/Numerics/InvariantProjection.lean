/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.Convergence

/-!
# Projection onto an invariant after each step

Let `y` solve `ẏ = f(y)` on `[0, T]` and let `I` be constant along `y`. A step of a method of order `p` leads from
`u n` to `v`. The next value `u (n+1)` is either `v` or a projected value with

  `I(u (n+1)) = I(y 0)`,  `‖u (n+1) - v‖ ≤ c |I(v) - I(y 0)|`   (`ProjectedStep`).

The choice is free in every step, so the projection may be switched off wherever its constant `c` would be large. The
order stays `p` (`projected_convergence`), with a constant that does not depend on the choice.

Proof. The projection enlarges the error `‖u - y‖` by at most `c |I(v) - I(y 0)|` and removes the defect of the
invariant. The sum `‖u n - y(n h)‖ + c |I(u n) - I(y 0)|` therefore does not grow by a projection, and it grows by
the factor `1 + O(h)` and the local error `O(hᵖ⁺¹)` in a step (`increment_comp`, `projected_error`).
-/

open Set Metric

namespace Geomnum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Increments under a smooth map.** If two short steps `x → v` and `x' → v'` have increments that differ by at
most `a`, then so do their images under `G` up to `K a + N (‖v' - x'‖ + a) ‖x - x'‖`. -/
theorem increment_comp {G : E → F} {G' : E → E →L[ℝ] F} {S : Set E} {K N a : ℝ} (hS : Convex ℝ S)
    (hG : ∀ u ∈ S, HasFDerivAt G (G' u) u) (hK : ∀ u ∈ S, ‖G' u‖ ≤ K) (hN0 : 0 ≤ N)
    (hN : ∀ u ∈ S, ∀ w ∈ S, ‖G' u - G' w‖ ≤ N * ‖u - w‖) {x x' v v' : E} (hx : x ∈ S) (hx' : x' ∈ S)
    (hv : v ∈ S) (hv' : v' ∈ S) (ha : ‖v - v' - (x - x')‖ ≤ a) :
    ‖G v - G v' - (G x - G x')‖ ≤ K * a + N * (‖v' - x'‖ + a) * ‖x - x'‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have line : ∀ {p q : E}, p ∈ S → q ∈ S → ∀ s ∈ Icc (0 : ℝ) 1, q + s • (p - q) ∈ S := fun hp hq s hs => by
    have := hS.add_smul_sub_mem hq hp hs
    exact this
  have der : ∀ {p q : E}, p ∈ S → q ∈ S → ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => G (q + s • (p - q))) (G' (q + s • (p - q)) (p - q)) (Icc 0 1) s :=
    fun {p q} hp hq s hs => by
      have h1 : HasDerivAt (fun s : ℝ => q + s • (p - q)) (p - q) s := by
        simpa using ((hasDerivAt_id s).smul_const (p - q)).const_add q
      exact ((hG _ (line hp hq s hs)).comp_hasDerivAt s h1).hasDerivWithinAt
  have key := norm_le_of_deriv_bound (h := 1) (c := K * a + N * (‖v' - x'‖ + a) * ‖x - x'‖)
    (r := fun s : ℝ => G (v' + s • (v - v')) - G (x' + s • (x - x')) - (G v' - G x')) zero_le_one
    (fun s hs => ((der hv hv' s hs).sub (der hx hx' s hs)).sub_const _) (by simp) (fun s hs => by
      have m1 := line hv hv' s hs
      have m2 := line hx hx' s hs
      have e : G' (v' + s • (v - v')) (v - v') - G' (x' + s • (x - x')) (x - x') =
          G' (v' + s • (v - v')) (v - v' - (x - x')) +
            (G' (v' + s • (v - v')) - G' (x' + s • (x - x'))) (x - x') := by
        simp only [map_sub, sub_apply]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK _ m1) ha (norm_nonneg _) hK0)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (hN _ m1 _ m2).trans (mul_le_mul_of_nonneg_left ?_ hN0)
        have e2 : v' + s • (v - v') - (x' + s • (x - x')) = (v' - x') + s • (v - v' - (x - x')) := by module
        rw [e2]
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ha)
  simp only [one_smul, add_sub_cancel, mul_one] at key
  have e : G v - G v' - (G x - G x') = G v - G x - (G v' - G x') := by abel
  rwa [e]

omit [NormedSpace ℝ E] in
/-- **Error with projections.** `v` is the raw step from `u n`. The error and the weighted defect of the invariant
grow together. -/
theorem projected_error {p : ℕ} {I : E → ℝ} {I₀ : ℝ} {y : ℝ → E} {u : ℕ → E} {T κ κ' C C' c δ h : ℝ}
    (hh : 0 < h) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hc : 0 ≤ c) (h0 : u 0 = y 0)
    (hI0 : I (y 0) = I₀)
    (hδ : (C + c * C') * T * Real.exp ((κ + c * κ') * T) * h ^ p ≤ δ)
    (hstep : ∀ n : ℕ, (n + 1) * h ≤ T → ‖u n - y (n * h)‖ ≤ δ → ∃ v,
      ‖v - y ((n + 1) * h)‖ ≤ (1 + κ * h) * ‖u n - y (n * h)‖ + C * h ^ (p + 1) ∧
      |I v - I₀| ≤ |I (u n) - I₀| + κ' * h * ‖u n - y (n * h)‖ + C' * h ^ (p + 1) ∧
      (u (n + 1) = v ∨ I (u (n + 1)) = I₀ ∧ ‖u (n + 1) - v‖ ≤ c * |I v - I₀|)) (n : ℕ) (hn : n * h ≤ T) :
    ‖u n - y (n * h)‖ + c * |I (u n) - I₀| ≤ (C + c * C') * T * Real.exp ((κ + c * κ') * T) * h ^ p := by
  set a : ℕ → ℝ := fun n => ‖u n - y (n * h)‖ + c * |I (u n) - I₀| with ha
  have a0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have key := global_error (y := fun _ => (0 : ℝ)) (u := a) (δ := δ) (κ := κ + c * κ') (C := C + c * C') hh
    (by positivity) (by positivity) (by simp [ha, h0, hI0]) hδ (fun n hn hle => by
      simp only [sub_zero, Real.norm_of_nonneg (a0 _)] at hle ⊢
      have hd : 0 ≤ c * |I (u n) - I₀| := by positivity
      obtain ⟨v, h1, h2, h3⟩ := hstep n hn (by simp only [ha] at hle; linarith)
      have h4 : a (n + 1) ≤ ‖v - y ((n + 1) * h)‖ + c * |I v - I₀| := by
        simp only [ha]; push_cast
        rcases h3 with rfl | ⟨h3, h5⟩
        · exact le_rfl
        · rw [h3, sub_self, abs_zero, mul_zero, add_zero]
          have := norm_sub_le_norm_sub_add_norm_sub (u (n + 1)) v (y ((n + 1) * h))
          linarith
      have h5 := mul_le_mul_of_nonneg_left h2 hc
      have h6 : 0 ≤ (κ + c * κ') * h * (c * |I (u n) - I₀|) := by positivity
      simp only [ha] at h4 ⊢
      linarith) n hn
  simpa [Real.norm_of_nonneg (a0 n)] using key

variable {s : ℕ} {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} {f : E → E} {U : Set E} {y : ℝ → E} {T : ℝ}

/-- A step from `u` to `v` with stages within `δ`, and then nothing or, for `v ∈ K`, a move to the level `I = I₀` by
at most `c |I(v) - I₀|`. -/
def ProjectedStep (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (I : E → ℝ) (I₀ c : ℝ) (K : Set E)
    (δ h : ℝ) (u w : E) : Prop :=
  ∃ v, IsStep A b f (closedBall u δ) h u v ∧ (w = v ∨ (v ∈ K → I w = I₀ ∧ ‖w - v‖ ≤ c * |I v - I₀|))

/-- **A projection onto an invariant keeps the order**, whichever steps are projected. The set `K`, on which the
projection obeys its bound, contains a neighbourhood of the orbit. -/
theorem projected_convergence [FiniteDimensional ℝ E] {p : ℕ} (hp : p ≠ 0) (hT : 0 ≤ T)
    (H : LocalOrder p A b f y T) (hU : IsOpen U) (hy : ContinuousOn y (Icc 0 T)) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U)
    {I : E → ℝ} (hI : ContDiffOn ℝ 2 I U) (hconst : ∀ t ∈ Icc 0 T, I (y t) = I (y 0)) {c : ℝ} (hc : 0 ≤ c)
    {K : Set E} {r : ℝ} (hr : 0 < r) (hrK : cthickening r (y '' Icc 0 T) ⊆ K) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ h₀ > 0, ∃ C, ∀ h, 0 < h → h ≤ h₀ →
      (∀ u : ℕ → E, u 0 = y 0 →
        (∀ n : ℕ, (n + 1) * h ≤ T → ProjectedStep A b f I (I (y 0)) c K δ h (u n) (u (n + 1))) →
        ∀ n : ℕ, n * h ≤ T → ‖u n - y (n * h)‖ ≤ C * h ^ p) ∧
      ∀ t ∈ Icc 0 T, ∀ w, ‖w - y t‖ ≤ δ → ∃ v, IsStep A b f (closedBall w δ) h w v := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨δ₁, hδ₁, M, hM0, L, hL0, C, hC, hM, hL, hloc⟩ := H
  have hKc : IsCompact (y '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hy
  have hKU : y '' Icc 0 T ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht
  obtain ⟨r₂, hr₂, hsubr⟩ := hKc.exists_cthickening_subset_open hU hKU
  obtain ⟨δ₂, hδ₂, rfl⟩ : ∃ δ₂ > 0, r₂ = 2 * δ₂ := ⟨r₂ / 2, by positivity, by ring⟩
  have hsubU := hsubr
  have hcp : IsCompact (cthickening (2 * δ₂) (y '' Icc 0 T)) := hKc.cthickening
  obtain ⟨KI, hKI0, hKI⟩ : ∃ KI ≥ 0, ∀ u ∈ cthickening (2 * δ₂) (y '' Icc 0 T), ‖fderiv ℝ I u‖ ≤ KI := by
    obtain ⟨k, hk⟩ := hcp.exists_bound_of_continuousOn
      ((hI.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hsubU)
    exact ⟨max k 0, le_max_right _ _, fun u hu => (hk u hu).trans (le_max_left _ _)⟩
  have hloc' : LocallyLipschitzOn (cthickening (2 * δ₂) (y '' Icc 0 T)) (fderiv ℝ I) := fun u hu => by
    obtain ⟨C, t, ht, hC⟩ := ((hI.fderiv_of_isOpen (m := 1) hU (by norm_num)).contDiffAt
      (hU.mem_nhds (hsubU hu))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨N, hN⟩ := hloc'.exists_lipschitzOnWith_of_compact hcp
  refine ⟨min (min δ₁ δ₂) (r / 2), lt_min (lt_min hδ₁ hδ₂) (by positivity), fun δ hδ hδle' => ?_⟩
  have hδle : δ ≤ min δ₁ δ₂ := hδle'.trans (min_le_left _ _)
  have hδr : 2 * δ ≤ r := by linarith [hδle'.trans (min_le_right _ _)]
  have hsub1 : cthickening (2 * δ) (y '' Icc 0 T) ⊆ cthickening (2 * δ₁) (y '' Icc 0 T) :=
    cthickening_mono (by linarith [min_le_left δ₁ δ₂]) _
  have hsub2 : cthickening (2 * δ) (y '' Icc 0 T) ⊆ cthickening (2 * δ₂) (y '' Icc 0 T) :=
    cthickening_mono (by linarith [min_le_right δ₁ δ₂]) _
  set α : ℝ := ∑ i, ∑ j, ‖A i j‖
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ α := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  set β : ℝ := ∑ i, |b i|
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ => abs_nonneg _
  set κ : ℝ := 2 * β * L
  have hκ : 0 ≤ κ := by positivity
  set κ' : ℝ := KI * κ + N * (β * M + κ * δ)
  have hN0 : (0 : ℝ) ≤ N := N.2
  have hκ' : 0 ≤ κ' := by positivity
  set B : ℝ := (C + c * (KI * C)) * T * Real.exp ((κ + c * κ') * T)
  have hB0 : 0 ≤ B := by positivity
  set q : ℝ := M / δ + α * M / δ + β * M / δ + κ + 2 * α * L + B / δ + C / δ + 1 with hq
  have t1 : 0 ≤ M / δ := by positivity
  have t2 : 0 ≤ α * M / δ := by positivity
  have t3 : 0 ≤ β * M / δ := by positivity
  have t4 : 0 ≤ 2 * α * L := by positivity
  have t5 : 0 ≤ B / δ := by positivity
  have t6 : 0 ≤ C / δ := by positivity
  have hq0 : 0 < q := by positivity
  have small : ∀ {h a : ℝ}, 0 < h → h ≤ q⁻¹ → a ≤ q → h * a ≤ 1 := fun {h a} hh hle ha => by
    calc h * a ≤ h * q := by gcongr
      _ ≤ q⁻¹ * q := by gcongr
      _ = 1 := inv_mul_cancel₀ hq0.ne'
  have scale : ∀ {h a : ℝ}, h * (a / δ) ≤ 1 → h * a ≤ δ := fun {h a} hle => by
    have : h * a = h * (a / δ) * δ := by field_simp
    rw [this]; nlinarith
  refine ⟨q⁻¹, by positivity, B, fun h hh hle => ?_⟩
  have hMh : M * h ≤ δ := by rw [mul_comm]; exact scale (small hh hle (by linarith))
  have hAM : h * (α * M) ≤ δ := scale (small hh hle (by linarith))
  have hβM : h * (β * M) ≤ δ := scale (small hh hle (by linarith))
  have hAL : h * (2 * α * L) ≤ 1 := small hh hle (by linarith)
  have hκh : h * κ ≤ 1 := small hh hle (by linarith)
  have hAL' : h * α * L ≤ 1 / 2 := by linarith
  have hh1 : h ≤ 1 := by simpa using small hh hle (by linarith : (1 : ℝ) ≤ q)
  have hBh : B * h ^ p ≤ δ := by
    calc B * h ^ p ≤ B * h := by gcongr; exact pow_le_of_le_one hh.le hh1 hp
      _ = h * B := mul_comm _ _
      _ ≤ δ := scale (small hh hle (by linarith))
  have hCh : C * h ^ (p + 1) ≤ δ := by
    calc C * h ^ (p + 1) ≤ C * h := by gcongr; exact pow_le_of_le_one hh.le hh1 p.succ_ne_zero
      _ = h * C := mul_comm _ _
      _ ≤ δ := scale (small hh hle (by linarith))
  have tube : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {w v : E}, ‖w - y t‖ ≤ δ → ‖v - w‖ ≤ δ →
      v ∈ cthickening (2 * δ) (y '' Icc 0 T) := fun {t} ht {w v} hw hv => by
    refine mem_cthickening_of_dist_le v (y t) _ _ ⟨t, ht, rfl⟩ ?_
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub v w (y t)]
  have tubeB : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {w : E}, ‖w - y t‖ ≤ δ → closedBall w δ ⊆
      cthickening (2 * δ) (y '' Icc 0 T) := fun {t} ht {w} hw v hv =>
    tube ht hw (by rwa [mem_closedBall, dist_eq_norm] at hv)
  have ex : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ {w : E}, ‖w - y t‖ ≤ δ →
      ∃ Y : Fin s → E, (∀ i, Y i ∈ closedBall w δ) ∧ ∀ i, Y i = w + h • ∑ j, A i j (f (Y j)) :=
    fun {t} ht {w} hw => by
      have hs := (tubeB ht hw).trans hsub1
      refine exists_stages_ball hδ.le (fun u hu => hM u (hs hu)) (fun u hu v hv => hL u (hs hu) v (hs hv)) hL0 hα0
        hA ?_ ?_
      · rwa [abs_of_pos hh, mul_assoc]
      · rw [abs_of_pos hh]; linarith
  refine ⟨fun u h0 hu n hn => ?_, fun t ht w hw => ?_⟩
  · have key := projected_error (p := p) (I := I) (u := u) (T := T) (κ := κ) (κ' := κ') (C := C) (C' := KI * C)
      (δ := δ) hh hκ hκ' hC (by positivity) hc h0 rfl hBh (fun n hn hle => by
        obtain ⟨v, ⟨Y, hYb, hY, hv⟩, hw⟩ := hu n hn
        have ht0 : (0 : ℝ) ≤ n * h := by positivity
        have ht : (n * h : ℝ) ∈ Icc 0 T := ⟨ht0, by nlinarith⟩
        have ht' : ((n + 1) * h : ℝ) ∈ Icc 0 T := ⟨by positivity, hn⟩
        have hself : ‖y (n * h) - y (n * h)‖ ≤ δ := by simpa using hδ.le
        obtain ⟨Z, hZb, hZ⟩ := ex ht hself
        have inc := step_increment (b := b) hL0 hL hA le_rfl hh.le hAL'
          (fun i => hsub1 (tubeB ht hle (hYb i))) (fun i => hsub1 (tubeB ht hself (hZb i))) hY hZ
        have loc := hloc (n * h) h ht0 hh (by linarith) (hMh.trans (hδle.trans (min_le_left _ _))) Z
          (fun i => closedBall_subset_closedBall (hδle.trans (min_le_left _ _)) (hZb i)) hZ
        have e : (n : ℝ) * h + h = (n + 1) * h := by ring
        rw [e] at loc
        rw [← hv] at inc
        set v' := y (n * h) + h • ∑ i, b i • f (Z i) with hv'
        set x := u n
        set x' := y (n * h) with hx'
        have short : ∀ {w : E}, ‖w - y (n * h)‖ ≤ δ → ∀ {Y : Fin s → E}, (∀ i, Y i ∈ closedBall w δ) →
            ‖h • ∑ i, b i • f (Y i)‖ ≤ h * (β * M) := fun {w} hw {Y} hY => by
          rw [norm_smul, Real.norm_of_nonneg hh.le]
          exact mul_le_mul_of_nonneg_left (norm_weighted_le le_rfl hM0 fun i => hM _ (hsub1 (tubeB ht hw (hY i))))
            hh.le
        have s1 : ‖v' - x'‖ ≤ h * (β * M) := by rw [hv', add_sub_cancel_left]; exact short hself hZb
        have s2 : ‖v - x‖ ≤ h * (β * M) := by rw [hv, add_sub_cancel_left]; exact short hle hYb
        refine ⟨v, ?_, ?_, hw.imp_right fun hw => hw (hrK (cthickening_mono hδr _ (tube ht hle (by linarith))))⟩
        · have := norm_le_norm_sub_add (v - v') (x - x')
          have := norm_sub_le_norm_sub_add_norm_sub v v' (y ((n + 1) * h))
          linarith
        · -- all points lie in the convex ball of radius `2 δ` around `x'`
          have hball : closedBall x' (2 * δ) ⊆ cthickening (2 * δ₂) (y '' Icc 0 T) := fun w hw =>
            hsub2 (mem_cthickening_of_dist_le w x' _ _ ⟨_, ht, rfl⟩ hw)
          have mem : ∀ {w}, ‖w - x'‖ ≤ 2 * δ → w ∈ closedBall x' (2 * δ) := fun hw => by
            rwa [mem_closedBall, dist_eq_norm]
          have gi := increment_comp (G := I) (G' := fderiv ℝ I) (N := N) (convex_closedBall x' (2 * δ))
            (fun w hw => ((hI.contDiffAt (hU.mem_nhds (hsubU (hball hw)))).differentiableAt two_ne_zero).hasFDerivAt)
            (fun w hw => hKI w (hball hw)) hN0 (fun w hw z hz => by
              have := hN.dist_le_mul w (hball hw) z (hball hz)
              rwa [dist_eq_norm, dist_eq_norm] at this)
            (mem (by linarith)) (mem (by simpa using hδ.le)) (mem (by
              linarith [norm_sub_le_norm_sub_add_norm_sub v x x'])) (mem (by linarith)) inc
          have li : |I v' - I (y ((n + 1) * h))| ≤ KI * (C * h ^ (p + 1)) := by
            have hy' : ‖y ((n + 1) * h) - x'‖ ≤ 2 * δ := by
              have := norm_sub_le_norm_sub_add_norm_sub (y ((n + 1) * h)) v' x'
              rw [norm_sub_rev (y ((n + 1) * h)) v'] at this
              linarith
            have := (convex_closedBall x' (2 * δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
              (f := I) (f' := fderiv ℝ I) (C := KI) (fun w hw => ((hI.contDiffAt (hU.mem_nhds
                (hsubU (hball hw)))).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
              (fun w hw => hKI w (hball hw)) (mem hy') (mem (by linarith : ‖v' - x'‖ ≤ 2 * δ))
            exact this.trans (mul_le_mul_of_nonneg_left loc hKI0)
          rw [hconst _ ht'] at li
          rw [hconst _ ht, Real.norm_eq_abs] at gi
          have e2 : I v - I (y 0) = (I v - I v' - (I x - I (y 0))) + (I v' - I (y 0)) + (I x - I (y 0)) := by
            ring
          have d0 := norm_nonneg (x - x')
          have b1 : N * (‖v' - x'‖ + 2 * β * L * h * ‖x - x'‖) * ‖x - x'‖ ≤
              N * (h * (β * M) + 2 * β * L * h * δ) * ‖x - x'‖ := by gcongr
          rw [e2]
          refine (abs_add_three _ _ _).trans ?_
          have b2 : KI * (2 * β * L * h * ‖x - x'‖) + N * (h * (β * M) + 2 * β * L * h * δ) * ‖x - x'‖ =
              κ' * h * ‖x - x'‖ := by simp only [κ', κ]; ring
          linarith) n hn
    have : 0 ≤ c * |I (u n) - I (y 0)| := by positivity
    linarith
  · obtain ⟨Y, hYb, hY⟩ := ex ht hw
    exact ⟨_, Y, hYb, hY, rfl⟩

end Geomnum
