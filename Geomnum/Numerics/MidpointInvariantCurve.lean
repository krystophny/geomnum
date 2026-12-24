/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.TwistTheorem
import Geomnum.Numerics.MidpointExactMap

/-!
# Invariant curves of the implicit midpoint rule near a closed orbit

`K₀(θ)` is a closed orbit of period `T` of a real-analytic Hamiltonian field `f` of one degree of
freedom, holomorphic on the strip `S_ρ`: `K₀' = T f(K₀)`, `K₀(θ + 1) = K₀(θ) + (e, 0)`. The rule with
step `h` maps `K₀(θ)` to `K₀(θ + h/T) + O(h³)` (`norm_curveError_le`), and its shear per step is
`h s + O(h²)` (`norm_shear_sub_le`) with

  `s = Ω(Df(K₀) N, N) + Ω(N, N')/T`,  `N = (-u₂, u₁)/(u₁² + u₂²)`,  `u = K₀'`.

`exists_midpoint_invariant_curve`: if `⟨s⟩ ≠ 0`, then for every step `0 < h < h₀` with
`|e^{2πikh/T} - 1| ≥ h γ |k|^{-ν}`, `k ≠ 0`, the rule has a closed invariant curve within `C h²` of the
orbit, on which it is the rotation by `h/T`. No action-angle coordinates are needed.

`mean_twist`: `⟨s⟩ = -T'(E)/T³` for a family of closed orbits `K(θ, E)` with the energy `E` as
parameter. Its derivative `w = ∂K/∂E` solves `w' = T' f(K) + T Df(K) w` and `Ω(f(K), w) = dH(w) = 1`.
-/

open Set Metric Filter Topology

namespace Geomnum

/-! ### Taylor remainders along the real direction -/

theorem norm_le_of_deriv_pow {φ φ' : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (hb : ∀ t, ‖φ' t‖ ≤ C * |t| ^ k) (h0 : φ 0 = 0) (s : ℝ) :
    ‖φ s‖ ≤ C * |s| ^ (k + 1) := by
  have := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ')
    (C := C * |s| ^ k) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => (hb t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg t) (abs_le_of_mem_uIcc ht) k) hC)) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  rwa [pow_succ, ← mul_assoc]

theorem hasDerivAt_line {ρ : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip ρ)) {z : ℂ}
    (hz : z ∈ strip ρ) (t : ℝ) : HasDerivAt (fun t : ℝ => g (z + t)) (deriv g (z + t)) t := by
  have h1 := (hg.differentiableAt ((isOpen_strip ρ).mem_nhds
    ((add_ofReal_mem_strip t).2 hz))).hasDerivAt
  exact (HasDerivAt.comp_const_add z (t : ℂ) h1).comp_ofReal

theorem taylor_one {ρ A : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip ρ)) (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ strip ρ, ‖deriv (deriv g) z‖ ≤ A) {z : ℂ} (hz : z ∈ strip ρ) (s : ℝ) :
    ‖g (z + s) - g z - s * deriv g z‖ ≤ A * |s| ^ 2 := by
  have hg' := hg.deriv (isOpen_strip ρ)
  have h1 : ∀ t : ℝ, ‖deriv g (z + t) - deriv g z‖ ≤ A * |t| ^ 1 := fun t => by
    refine norm_le_of_deriv_pow (φ := fun t : ℝ => deriv g (z + t) - deriv g z)
      (φ' := fun t => deriv (deriv g) (z + t)) hA0 0
      (fun t => (hasDerivAt_line hg' hz t).sub_const _) (fun t => ?_) (by simp) t
    simpa using hA _ ((add_ofReal_mem_strip t).2 hz)
  refine norm_le_of_deriv_pow (φ := fun t : ℝ => g (z + t) - g z - t * deriv g z)
    (φ' := fun t => deriv g (z + t) - deriv g z) hA0 1 (fun t => ?_) h1 (by simp) s
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * deriv g z) (deriv g z) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv g z)
  exact HasDerivAt.sub ((hasDerivAt_line hg hz t).sub_const _) h2

theorem taylor_mean {ρ A : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip ρ)) (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ strip ρ, ‖deriv (deriv g) z‖ ≤ A) {z : ℂ} (hz : z ∈ strip ρ) (s : ℝ) :
    ‖g (z + s) + g (z + (-s : ℝ)) - 2 * g z‖ ≤ 2 * A * |s| ^ 2 := by
  have h1 := taylor_one hg hA0 hA hz s
  have h2 := taylor_one hg hA0 hA hz (-s)
  rw [abs_neg] at h2
  have e : g (z + s) + g (z + (-s : ℝ)) - 2 * g z = (g (z + s) - g z - s * deriv g z) +
      (g (z + (-s : ℝ)) - g z - ((-s : ℝ) : ℂ) * deriv g z) := by push_cast; ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

theorem taylor_centred {ρ A : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip ρ)) (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ strip ρ, ‖deriv (deriv (deriv g)) z‖ ≤ A) {z : ℂ} (hz : z ∈ strip ρ) (s : ℝ) :
    ‖g (z + s) - g (z + (-s : ℝ)) - 2 * s * deriv g z‖ ≤ 2 * A * |s| ^ 3 := by
  have hg' := hg.deriv (isOpen_strip ρ)
  refine norm_le_of_deriv_pow (φ := fun t : ℝ => g (z + t) - g (z + (-t : ℝ)) - 2 * t * deriv g z)
    (φ' := fun t => deriv g (z + t) + deriv g (z + (-t : ℝ)) - 2 * deriv g z) (by positivity) 2
    (fun t => ?_) (fun t => taylor_mean hg' hA0 hA hz t) (by simp) s
  have h1 := hasDerivAt_line hg hz t
  have h2 : HasDerivAt (fun t : ℝ => g (z + (-t : ℝ))) (-deriv g (z + (-t : ℝ))) t := by
    have := HasDerivAt.scomp t (hasDerivAt_line hg hz (-t)) (hasDerivAt_neg t)
    exact this.congr_deriv (by simp)
  have h3 : HasDerivAt (fun t : ℝ => 2 * (t : ℂ) * deriv g z) (2 * deriv g z) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul 2).mul_const (deriv g z)
  exact (HasDerivAt.sub (HasDerivAt.sub h1 h2) h3).congr_deriv (by ring)

/-! ### The orbit under one step -/

variable {W : Set (ℂ × ℂ)} {H : ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ × ℂ} {f' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ}
  {F : ℂ × ℂ → ℂ × ℂ} {F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ}
  {e : ℂ} {B R h ρ T A₂ A₃ : ℝ} {X Y : ℂ → ℂ}

theorem norm_half_smul (v : ℂ × ℂ) : ‖(1 / 2 : ℝ) • v‖ = 1 / 2 * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- **Consistency.** The rule maps `K₀(θ)` to `K₀(θ + h/T) + O(h³)`. -/
theorem norm_curveError_le (Tb : HamTube W H f f' e B) (hB : 0 < B) (hT : 0 < T) (hh : 0 < h)
    (hB1 : h * B ≤ 1) (hK : CurveOn ρ e X Y)
    (horb : ∀ z ∈ strip ρ, tangent X Y z = (T : ℂ) • f (X z, Y z))
    (hW : ∀ z ∈ strip ρ, closedBall (X z, Y z) R ⊆ W) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃)
    (x2 : ∀ z ∈ strip ρ, ‖deriv (deriv X) z‖ ≤ A₂) (y2 : ∀ z ∈ strip ρ, ‖deriv (deriv Y) z‖ ≤ A₂)
    (x3 : ∀ z ∈ strip ρ, ‖deriv (deriv (deriv X)) z‖ ≤ A₃)
    (y3 : ∀ z ∈ strip ρ, ‖deriv (deriv (deriv Y)) z‖ ≤ A₃)
    (hs : A₂ * (h / T / 2) ^ 2 ≤ R) {z : ℂ} (hz : z ∈ strip ρ)
    (hF : IsMidpointStep f h (X z, Y z) (F (X z, Y z)))
    (hFW : (1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z)) ∈ W) :
    ‖curveError F (h / T) X Y z‖ ≤ h * ((A₃ / (2 * T ^ 3) + B * A₂ / (2 * T ^ 2)) * h ^ 2) := by
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = h / T / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsd]; positivity
  have hsT : 2 * s * T = h := by rw [hsd]; field_simp
  rw [← hsd] at hs
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = z + s := ⟨_, rfl⟩
  have hcm : c ∈ strip ρ := hc ▸ (add_ofReal_mem_strip s).2 hz
  have e0 : c + ((-s : ℝ) : ℂ) = z := by rw [hc]; push_cast; ring
  have e1 : z + ((h / T : ℝ) : ℂ) = c + s := by rw [hc, hsd]; push_cast; ring
  have as : |s| = s := abs_of_pos hs0
  have m1 := taylor_mean hK.diffX h2 x2 hcm s
  have m2 := taylor_mean hK.perY.diff h2 y2 hcm s
  have d1 := taylor_centred hK.diffX h3 x3 hcm s
  have d2 := taylor_centred hK.perY.diff h3 y3 hcm s
  rw [e0, as] at m1 m2 d1 d2
  have ho := horb c hcm
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℂ × ℂ, x0 = (X z, Y z) := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℂ × ℂ, x1 = (X (c + s), Y (c + s)) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℂ × ℂ, k = (X c, Y c) := ⟨_, rfl⟩
  have av : ‖(1 / 2 : ℝ) • (x0 + x1) - k‖ ≤ A₂ * s ^ 2 := by
    have : (1 / 2 : ℝ) • (x0 + x1) - k = (1 / 2 : ℝ) • (x1 + x0 - (2 : ℂ) • k) := by
      ext <;> simp <;> ring
    rw [this, norm_half_smul]
    have : ‖x1 + x0 - (2 : ℂ) • k‖ ≤ 2 * A₂ * s ^ 2 := by
      rw [hx0, hx1, hk]; exact norm_mk_le m1 m2
    linarith
  have ct : ‖x1 - x0 - h • f k‖ ≤ 2 * A₃ * s ^ 3 := by
    have : h • f k = (2 * s : ℂ) • tangent X Y c := by
      rw [ho, ← hk, smul_smul, ← Complex.coe_smul, ← hsT]; push_cast; rfl
    rw [this, hx0, hx1]
    exact norm_mk_le d1 d2
  have hkW : k ∈ W := hk ▸ hW c hcm (mem_closedBall_self (le_trans (by positivity) hs))
  have haW : (1 / 2 : ℝ) • (x0 + x1) ∈ W := hW c hcm (by
    rw [mem_closedBall, dist_eq_norm, ← hk]; exact av.trans hs)
  have g1 := (Tb.lip _ haW _ hkW).trans (mul_le_mul_of_nonneg_left av hB.le)
  have hce : curveError F (h / T) X Y z = F x0 - x1 := by
    rw [curveError, e1, ← hx0, ← hx1]
  rw [← hx0] at hF hFW
  rw [hce]
  have g2 := Tb.lip _ hFW _ haW
  have q1 : F x0 - x1 = h • (f ((1 / 2 : ℝ) • (x0 + F x0)) - f ((1 / 2 : ℝ) • (x0 + x1))) +
      (h • (f ((1 / 2 : ℝ) • (x0 + x1)) - f k) - (x1 - x0 - h • f k)) := by
    nth_rewrite 1 [show F x0 = x0 + h • f ((1 / 2 : ℝ) • (x0 + F x0)) from hF]
    module
  have q2 : (1 / 2 : ℝ) • (x0 + F x0) - (1 / 2 : ℝ) • (x0 + x1) = (1 / 2 : ℝ) • (F x0 - x1) := by module
  rw [q2, norm_half_smul] at g2
  have nh : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hh]
  have q3 : ‖F x0 - x1‖ ≤ h * (B * (1 / 2 * ‖F x0 - x1‖)) + (h * (B * (A₂ * s ^ 2)) + 2 * A₃ * s ^ 3) := by
    nth_rewrite 1 [q1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ct)))
    · rw [norm_smul, nh]; gcongr
    · rw [norm_smul, nh]; gcongr
  have q4 : h * B * ‖F x0 - x1‖ ≤ 1 * ‖F x0 - x1‖ := by gcongr
  have q5 : 2 * (h * (B * (A₂ * s ^ 2)) + 2 * A₃ * s ^ 3) =
      h * ((A₃ / (2 * T ^ 3) + B * A₂ / (2 * T ^ 2)) * h ^ 2) := by
    rw [hsd]; field_simp; ring
  rw [← q5]
  linarith

/-- The shear density `s = Ω(Df(K₀) N, N) + Ω(N, N')/T`. -/
noncomputable def twistDensity (f' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (T : ℝ) (X Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  area (f' (X z, Y z) (conormal X Y z)) (conormal X Y z) +
    area (conormal X Y z)
      (deriv (fun z => (conormal X Y z).1) z, deriv (fun z => (conormal X Y z).2) z) / T

/-- **Shear per step.** `S = h s + O(h²)`. -/
theorem norm_shear_sub_le (Tb : HamTube W H f f' e B) (hB : 0 < B) (hT : 0 < T) (hh : 0 < h)
    {n n₁ n₂ : ℝ} (pN : PeriodicOn₂ ρ (conormal X Y)) (n0 : 0 ≤ n) (n20 : 0 ≤ n₂)
    (b0 : ∀ z ∈ strip ρ, ‖conormal X Y z‖ ≤ n)
    (b1 : ∀ z ∈ strip ρ, ∀ s : ℝ, ‖conormal X Y (z + s) - conormal X Y z‖ ≤ n₁ * |s|)
    (b2 : ∀ z ∈ strip ρ, ‖deriv (deriv fun z => (conormal X Y z).1) z‖ ≤ n₂)
    (b2' : ∀ z ∈ strip ρ, ‖deriv (deriv fun z => (conormal X Y z).2) z‖ ≤ n₂)
    {z : ℂ} (hz : z ∈ strip ρ) (hzW : (X z, Y z) ∈ W)
    (hFW : (1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z)) ∈ W)
    (hFb : ‖F (X z, Y z) - (X z, Y z)‖ ≤ h * B)
    (hF' : ‖F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ h * (8 * B))
    (cay : ∀ a, F' (X z, Y z) a = a + h • f' ((1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z)))
      ((1 / 2 : ℝ) • (a + F' (X z, Y z) a))) :
    ‖shear F' (h / T) X Y z - h * twistDensity f' T X Y z‖ ≤
      (10 * B ^ 2 * n ^ 2 + 2 * B * n * n₁ / T + 2 * n * n₂ / T ^ 2) * h ^ 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = h / T := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have aτ : |τ| = τ := abs_of_pos hτ0
  have nh : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hh]
  rw [← hτ]
  have a0 := b0 z hz
  have ap := b0 _ ((add_ofReal_mem_strip τ).2 hz)
  have a1 := b1 z hz τ
  have t1 := taylor_one pN.1.diff n20 b2 hz τ
  have t2 := taylor_one pN.2.diff n20 b2' hz τ
  rw [aτ] at a1 t1 t2
  have lA := Tb.lip' _ hFW _ hzW
  have nA := Tb.norm_deriv_le hB.le hFW
  have nA0 := Tb.norm_deriv_le hB.le hzW
  have cN := cay (conormal X Y z)
  unfold shear twistDensity pushNormal
  obtain ⟨N', hN'⟩ : ∃ N' : ℂ × ℂ, N' = (deriv (fun z => (conormal X Y z).1) z,
    deriv (fun z => (conormal X Y z).2) z) := ⟨_, rfl⟩
  have t : ‖conormal X Y (z + τ) - conormal X Y z - (τ : ℂ) • N'‖ ≤ n₂ * τ ^ 2 := by
    rw [hN']; exact norm_mk_le t1 t2
  rw [← hN']
  have hd := (F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_of_opNorm_le hF' (conormal X Y z)
  rw [sub_apply, ContinuousLinearMap.id_apply] at hd
  have hm : ‖(1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z)) - (X z, Y z)‖ ≤ 1 / 2 * (h * B) := by
    have : (1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z)) - (X z, Y z) =
        (1 / 2 : ℝ) • (F (X z, Y z) - (X z, Y z)) := by module
    rw [this, norm_half_smul]; gcongr
  have lA' := lA.trans (mul_le_mul_of_nonneg_left hm hB.le)
  clear t1 t2 lA hm hFb hF' cay b0 b1 b2 b2' hN'
  generalize f' ((1 / 2 : ℝ) • ((X z, Y z) + F (X z, Y z))) = A at *
  generalize f' (X z, Y z) = A0 at *
  generalize conormal X Y (z + τ) = Np at *
  generalize conormal X Y z = N at *
  generalize F' (X z, Y z) N = x at *
  have r1 : ‖x - N - h • A0 N‖ ≤ 5 * B ^ 2 * h ^ 2 * n := by
    have : x - N - h • A0 N = h • ((A - A0) N + A ((1 / 2 : ℝ) • (x - N))) := by
      have e2 : (1 / 2 : ℝ) • (x - N) = (1 / 2 : ℝ) • (N + x) - N := by module
      rw [e2, map_sub, sub_apply]
      nth_rewrite 1 [cN]
      module
    rw [this, norm_smul, nh]
    calc _ ≤ h * (B * (1 / 2 * (h * B)) * n + B * (1 / 2 * (h * (8 * B) * n))) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact ((A - A0).le_of_opNorm_le lA' N).trans (by gcongr)
          · refine (A.le_of_opNorm_le nA _).trans ?_
            rw [norm_half_smul]; gcongr
            exact hd.trans (by gcongr)
      _ = 9 / 2 * (B ^ 2 * h ^ 2 * n) := by ring
      _ ≤ _ := by
          have : 0 ≤ B ^ 2 * h ^ 2 * n := by positivity
          linarith
  have key : area x Np - (h : ℂ) * (area (A0 N) N + area N N' / T) =
      area (x - N - h • A0 N) Np + (h : ℂ) * area (A0 N) (Np - N) +
        area N (Np - N - (τ : ℂ) • N') := by
    have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have : (h : ℂ) = τ * T := by rw [hτ]; push_cast; field_simp
    simp only [area, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
      smul_eq_mul]
    rw [this]
    field_simp
    ring
  rw [key]
  calc _ ≤ 2 * (5 * B ^ 2 * h ^ 2 * n) * n + h * (2 * (B * n) * (n₁ * τ)) + 2 * n * (n₂ * τ ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (norm_area_le _ _).trans (by gcongr)
        · rw [norm_mul, Complex.norm_real, nh]
          gcongr
          refine (norm_area_le _ _).trans ?_
          gcongr
          exact (A0.le_of_opNorm_le nA0 N).trans (by gcongr)
        · exact (norm_area_le _ _).trans (by gcongr)
    _ = _ := by rw [hτ]; field_simp; ring

/-- A periodic function without real zeros is bounded below on a thin strip. -/
theorem PeriodicOn.exists_lower {g : ℂ → ℂ} {A : ℝ} (hg : PeriodicOn ρ g) (hρ : 0 < ρ)
    (hA : ∀ z ∈ strip ρ, ‖g z‖ ≤ A) (h0 : ∀ x : ℝ, g x ≠ 0) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∃ c > 0, ∀ z ∈ strip ρ', c ≤ ‖g z‖ := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa [strip] using hρ))
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (hg.continuous hρ).norm.continuousOn
  have hp : Function.Periodic (fun x : ℝ => g x) 1 := fun x => by
    have := hg.per x (ofReal_mem_strip hρ x)
    push_cast; exact this
  have hmin : ∀ x : ℝ, ‖g x₀‖ ≤ ‖g x‖ := fun x => by
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ one_pos x
    have hxy : g x = g y := hxy
    rw [hxy]
    exact hx₀ ⟨hy.1, hy.2.le⟩
  have hc : 0 < ‖g x₀‖ := norm_pos_iff.2 (h0 x₀)
  generalize ‖g x₀‖ = c at *
  obtain ⟨L, hL⟩ : ∃ L, L = A / (ρ / 2) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨min (ρ / 2) (c / (2 * (L + 1))), by positivity, (min_le_left _ _).trans (by linarith),
    c / 2, by positivity, fun z hz => ?_⟩
  have hz1 : z ∈ strip (ρ - ρ / 2) := strip_mono ((min_le_left _ _).trans (by linarith)) hz
  have hz2 : |z.im| < c / (2 * (L + 1)) := lt_of_lt_of_le hz (min_le_right _ _)
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (C := L)
    (fun w hw => (hg.hasDerivAt (strip_mono (by linarith) hw)).differentiableAt)
    (hL ▸ hg.norm_deriv_le (half_pos hρ) hA) (convex_strip (ρ - ρ / 2)) hz1
    (ofReal_mem_strip (show 0 < ρ - ρ / 2 by linarith) z.re)
  have h2 : ‖(z.re : ℂ) - z‖ = |z.im| := by
    have : (z.re : ℂ) - z = -(z.im * Complex.I) := by
      nth_rewrite 2 [← Complex.re_add_im z]; ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [h2] at h1
  rw [lt_div_iff₀ (by positivity)] at hz2
  have h3 := norm_sub_norm_le (g z.re) (g z)
  have h4 := hmin z.re
  have h5 : L * |z.im| ≤ c / 2 := by nlinarith [abs_nonneg z.im]
  linarith

theorem periodicOn_twistDensity (Tb : HamTube W H f f' e B) (hK : CurveOn ρ e X Y)
    (kW : ∀ z ∈ strip ρ, (X z, Y z) ∈ W) (pN : PeriodicOn₂ ρ (conormal X Y)) :
    PeriodicOn ρ (twistDensity f' T X Y) := by
  have q1 : PeriodicOn₂ ρ fun z => f' (X z, Y z) (conormal X Y z) := by
    have hd : DifferentiableOn ℂ (fun z => f' (X z, Y z) (conormal X Y z)) (strip ρ) := by
      have hf' : DifferentiableOn ℂ f' W := fun w hw => by
        have a1 := ((Tb.smooth.contDiffAt (Tb.isOpen.mem_nhds hw)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
        refine (a1.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [Tb.isOpen.mem_nhds hw] with y hy using (Tb.deriv y hy).fderiv.symm
      exact (hf'.comp (hK.diffX.prodMk hK.perY.diff) fun z hz => kW z hz).clm_apply
        (pN.1.diff.prodMk pN.2.diff)
    have hp : ∀ z ∈ strip ρ, f' (X (z + 1), Y (z + 1)) (conormal X Y (z + 1)) =
        f' (X z, Y z) (conormal X Y z) := fun z hz => by
      have e1 : conormal X Y (z + 1) = conormal X Y z := Prod.ext (pN.1.per z hz) (pN.2.per z hz)
      have e2 : ((X (z + 1), Y (z + 1)) : ℂ × ℂ) = (X z, Y z) + (e, 0) := by
        rw [hK.perX z hz, hK.perY.per z hz]; simp
      have hw := kW z hz
      have e3 : f' ((X z, Y z) + (e, 0)) = f' (X z, Y z) := by
        have a1 : HasFDerivAt (fun w => f (w + (e, 0))) (f' ((X z, Y z) + (e, 0))) (X z, Y z) := by
          simpa using! HasFDerivAt.comp (X z, Y z) (Tb.deriv _ (Tb.mem _ hw))
            ((hasFDerivAt_id (X z, Y z)).add_const (e, 0))
        exact a1.unique ((Tb.deriv _ hw).congr_of_eventuallyEq (by
          filter_upwards [Tb.isOpen.mem_nhds hw] with y hy using Tb.per y hy))
      rw [e1, e2, e3]
    exact ⟨⟨hd.fst, fun z hz => congrArg Prod.fst (hp z hz)⟩,
      ⟨hd.snd, fun z hz => congrArg Prod.snd (hp z hz)⟩⟩
  have q2 : PeriodicOn₂ ρ fun z => (deriv (fun z => (conormal X Y z).1) z,
      deriv (fun z => (conormal X Y z).2) z) := ⟨pN.1.deriv, pN.2.deriv⟩
  have q3 := (q1.area pN).add ((pN.area q2).mul (PeriodicOn.const (T : ℂ)⁻¹))
  exact ⟨q3.diff.congr fun z _ => by simp only [twistDensity, div_eq_mul_inv], fun z hz => by
    have := q3.per z hz
    simpa only [twistDensity, div_eq_mul_inv] using this⟩

/-- Bounds of the orbit, its frame and their derivatives on a thin strip. -/
theorem exists_orbit_bounds (Tb : HamTube W H f f' e B) (hB : 0 < B)
    (hT : 0 < T) (hρ : 0 < ρ) (hK : CurveOn ρ e X Y)
    (horb : ∀ z ∈ strip ρ, tangent X Y z = (T : ℂ) • f (X z, Y z))
    (kW : ∀ z ∈ strip ρ, (X z, Y z) ∈ W) (hreg : ∀ x : ℝ, f (X x, Y x) ≠ 0) :
    ∃ ρ₃ > 0, ρ₃ ≤ ρ ∧ ρ₃ ≤ 1 ∧ ∃ b > 0, ∃ c > 0, ∃ n > 0, ∃ δ > 0,
      PeriodicOn₂ ρ₃ (conormal X Y) ∧ ∀ z ∈ strip ρ₃, ‖tangent X Y z‖ ≤ b ∧
        c ≤ ‖deriv X z ^ 2 + deriv Y z ^ 2‖ ∧ ‖conormal X Y z‖ ≤ n ∧
        (‖deriv (deriv X) z‖ ≤ b / δ ∧ ‖deriv (deriv Y) z‖ ≤ b / δ) ∧
        (‖deriv (deriv (deriv X)) z‖ ≤ b / δ / δ ∧ ‖deriv (deriv (deriv Y)) z‖ ≤ b / δ / δ) ∧
        (‖deriv (deriv fun z => (conormal X Y z).1) z‖ ≤ n / δ / δ ∧
          ‖deriv (deriv fun z => (conormal X Y z).2) z‖ ≤ n / δ / δ) ∧
        ∀ s : ℝ, ‖conormal X Y (z + s) - conormal X Y z‖ ≤ n / δ * |s| := by
  obtain ⟨b, hb⟩ : ∃ b, b = T * B := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have ub : ∀ z ∈ strip ρ, ‖tangent X Y z‖ ≤ b := fun z hz => by
    rw [horb z hz, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, hb]
    gcongr; exact Tb.bdd _ (kW z hz)
  have pD : PeriodicOn ρ fun z => deriv X z ^ 2 + deriv Y z ^ 2 := by
    simpa only [sq] using (hK.derivX.mul hK.derivX).add (hK.perY.deriv.mul hK.perY.deriv)
  have bX : ∀ z ∈ strip ρ, ‖deriv X z‖ ≤ b := fun z hz => (norm_fst_le _).trans (ub z hz)
  have bY : ∀ z ∈ strip ρ, ‖deriv Y z‖ ≤ b := fun z hz => (norm_snd_le _).trans (ub z hz)
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, c, hc, hcb⟩ := pD.exists_lower hρ (A := b ^ 2 + b ^ 2) (fun z hz => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow]; gcongr
      · exact bX z hz
      · exact bY z hz) (fun x h0 => by
      have hx := ofReal_mem_strip hρ x
      obtain ⟨r1, r2⟩ := isReal_tangent hK hρ x
      have e1 := Complex.conj_eq_iff_re.1 r1
      have e2 := Complex.conj_eq_iff_re.1 r2
      simp only [tangent] at e1 e2
      rw [← e1, ← e2] at h0
      have h1 : (deriv X x).re ^ 2 + (deriv Y x).re ^ 2 = 0 := by exact_mod_cast h0
      have h2 : (deriv X x).re = 0 := by nlinarith [sq_nonneg (deriv X x).re, sq_nonneg (deriv Y x).re]
      have h3 : (deriv Y x).re = 0 := by nlinarith [sq_nonneg (deriv X x).re, sq_nonneg (deriv Y x).re]
      rw [h2] at e1
      rw [h3] at e2
      have h4 := horb x hx
      have h5 : tangent X Y x = 0 := Prod.ext (by simpa [tangent] using e1.symm)
        (by simpa [tangent] using e2.symm)
      rw [h5] at h4
      exact hreg x ((smul_eq_zero.1 h4.symm).resolve_left (by exact_mod_cast hT.ne')))
  obtain ⟨ρ₂, hρ₂, h21, h2ρ, h2o⟩ : ∃ ρ₂ > 0, ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ ρ ∧ ρ₂ ≤ 1 :=
    ⟨min ρ₁ 1, by positivity, min_le_left _ _, (min_le_left _ _).trans hρ₁ρ, min_le_right _ _⟩
  have s2 : strip ρ₂ ⊆ strip ρ := strip_mono h2ρ
  have hK2 := hK.mono h2ρ
  have dlow : ∀ z ∈ strip ρ₂, c ≤ ‖deriv X z ^ 2 + deriv Y z ^ 2‖ := fun z hz =>
    hcb z (strip_mono h21 hz)
  have pN := periodic_conormal hK2 fun z hz => norm_pos_iff.1 (hc.trans_le (dlow z hz))
  obtain ⟨n, hn⟩ : ∃ n, n = b * c⁻¹ := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have bN : ∀ z ∈ strip ρ₂, ‖conormal X Y z‖ ≤ n := fun z hz => by
    have h1 : ‖(deriv X z ^ 2 + deriv Y z ^ 2)⁻¹‖ ≤ c⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hc (dlow z hz)
    rw [hn]
    refine norm_mk_le ?_ ?_
    · rw [norm_mul, norm_neg]; gcongr; exact bY z (s2 hz)
    · rw [norm_mul]; gcongr; exact bX z (s2 hz)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ρ₂ / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨ρ₃, hρ₃⟩ : ∃ ρ₃, ρ₃ = ρ₂ - δ - δ := ⟨_, rfl⟩
  have hρ₃0 : 0 < ρ₃ := by rw [hρ₃]; linarith
  have s32 : strip ρ₃ ⊆ strip (ρ₂ - δ) := strip_mono (by linarith)
  have s3 : strip ρ₃ ⊆ strip ρ := strip_mono (by linarith)
  have two : ∀ g : ℂ → ℂ, ∀ A, PeriodicOn ρ₂ g → (∀ z ∈ strip ρ₂, ‖g z‖ ≤ A) →
      (∀ z ∈ strip ρ₃, ‖deriv g z‖ ≤ A / δ) ∧ ∀ z ∈ strip ρ₃, ‖deriv (deriv g) z‖ ≤ A / δ / δ :=
    fun g A pg bg => by
      have h1 := pg.norm_deriv_le hδ0 bg
      exact ⟨fun z hz => h1 z (s32 hz),
        hρ₃ ▸ (pg.deriv.mono (show ρ₂ - δ ≤ ρ₂ by linarith)).norm_deriv_le hδ0 h1⟩
  obtain ⟨x2, x3⟩ := two _ b hK2.derivX fun z hz => bX z (s2 hz)
  obtain ⟨y2, y3⟩ := two _ b hK2.perY.deriv fun z hz => bY z (s2 hz)
  obtain ⟨-, n2⟩ := two _ n pN.1 fun z hz => (norm_fst_le _).trans (bN z hz)
  obtain ⟨-, n2'⟩ := two _ n pN.2 fun z hz => (norm_snd_le _).trans (bN z hz)
  have n1 : ∀ z ∈ strip ρ₃, ∀ s : ℝ, ‖conormal X Y (z + s) - conormal X Y z‖ ≤ n / δ * |s| :=
    fun z hz s => norm_mk_le
      (pN.1.norm_shift_sub_le hδ0 (fun w hw => (norm_fst_le _).trans (bN w hw)) s z (s32 hz))
      (pN.2.norm_shift_sub_le hδ0 (fun w hw => (norm_snd_le _).trans (bN w hw)) s z (s32 hz))
  have s4 : strip ρ₃ ⊆ strip ρ₂ := strip_mono (by linarith)
  exact ⟨ρ₃, hρ₃0, by linarith, by linarith, b, hb0, c, hc, n, hn0, δ, hδ0, pN.mono (by linarith),
    fun z hz => ⟨ub z (s3 hz), dlow z (s4 hz), bN z (s4 hz), ⟨x2 z hz, y2 z hz⟩, ⟨x3 z hz, y3 z hz⟩,
      ⟨n2 z hz, n2' z hz⟩, n1 z hz⟩⟩

theorem exists_curve_nbhd (hR : 0 < R) (hK : CurveOn ρ e X Y)
    (hW : ∀ z ∈ strip ρ, closedBall (X z, Y z) R ⊆ W) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ (∀ w ∈ V, closedBall w (R / 2) ⊆ W) ∧ (∀ w ∈ V, w + (e, 0) ∈ V) ∧
      ∀ z ∈ strip ρ, closedBall (X z, Y z) (R / 4) ⊆ V := by
  obtain ⟨V, hV⟩ : ∃ V : Set (ℂ × ℂ), V = ⋃ z ∈ strip ρ, ball (X z, Y z) (R / 2) := ⟨_, rfl⟩
  have hVo : IsOpen V := by rw [hV]; exact isOpen_biUnion fun _ _ => isOpen_ball
  have hVW : ∀ w ∈ V, closedBall w (R / 2) ⊆ W := fun w hw => by
    rw [hV, mem_iUnion₂] at hw
    obtain ⟨z, hz, hw⟩ := hw
    refine (closedBall_subset_closedBall' ?_).trans (hW z hz)
    have := mem_ball.1 hw
    linarith
  have hVe : ∀ w ∈ V, w + (e, 0) ∈ V := fun w hw => by
    rw [hV, mem_iUnion₂] at hw ⊢
    obtain ⟨z, hz, hw⟩ := hw
    refine ⟨z + 1, by simpa using (add_ofReal_mem_strip (ρ := ρ) (z := z) 1).2 hz, ?_⟩
    have : ((X (z + 1), Y (z + 1)) : ℂ × ℂ) = (X z, Y z) + (e, 0) := by
      rw [hK.perX z hz, hK.perY.per z hz]; simp
    rw [this, mem_ball, dist_add_right]; exact hw
  have hVb : ∀ z ∈ strip ρ, closedBall (X z, Y z) (R / 4) ⊆ V := fun z hz => by
    rw [hV]
    exact (closedBall_subset_ball (by linarith)).trans
      (subset_biUnion_of_mem (u := fun z => ball (X z, Y z) (R / 2)) hz)
  exact ⟨V, hVo, hVW, hVe, hVb⟩

theorem exists_small (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ p ∈ l, p.1 * h₀ ≤ p.2 := by
  have : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ l, p.1 * t ≤ p.2 := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have h1 : Tendsto (fun t : ℝ => p.1 * t) (𝓝 0) (𝓝 (p.1 * 0)) := (continuous_const_mul p.1).tendsto 0
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds (hl p (by simp))),
        ih fun q hq => hl q (by simp [hq])] with t a1 a2 q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact a1.le
      · exact a2 q hq
  obtain ⟨t, h1, h2⟩ :=
    ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨t, h2, h1⟩

/-- From `‖S - h s‖ ≤ Q h²` on the real line and `Q h ≤ |⟨s⟩|/2`: `|⟨S⟩| ≥ h |⟨s⟩|/2`. -/
theorem mean_lower {S s : ℂ → ℂ} {Q : ℝ} (hρ : 0 < ρ) (pS : PeriodicOn ρ S) (ps : PeriodicOn ρ s)
    (hh : 0 < h) (hb : ∀ x : ℝ, ‖S x - h * s x‖ ≤ Q * h ^ 2) (hQ : Q * h ≤ ‖mean s‖ / 2) :
    ‖mean s‖ / 2 * h ≤ ‖mean S‖ := by
  have hm := norm_mean_le (f := fun z => S z - s z * h) (A := Q * h ^ 2) fun x => by
    rw [mul_comm _ (h : ℂ)]; exact hb x
  rw [pS.mean_sub (ps.mul (PeriodicOn.const (h : ℂ))) hρ, mean_mul_const] at hm
  have t1 := norm_sub_norm_le (mean s * h) (mean S)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at t1
  have t2 : Q * h ^ 2 ≤ ‖mean s‖ / 2 * h := by nlinarith
  linarith

/-- **Invariant curves of the implicit midpoint rule.** -/
theorem exists_midpoint_invariant_curve (ν : ℕ) (Tb : HamTube W H f f' e B) (hB : 0 < B)
    (hT : 0 < T) (hρ : 0 < ρ) (hR : 0 < R) (hK : CurveOn ρ e X Y)
    (horb : ∀ z ∈ strip ρ, tangent X Y z = (T : ℂ) • f (X z, Y z))
    (hW : ∀ z ∈ strip ρ, closedBall (X z, Y z) R ⊆ W) (hreg : ∀ x : ℝ, f (X x, Y x) ≠ 0)
    (htw : mean (twistDensity f' T X Y) ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ h₀ > 0, ∃ ρ' > 0, ∃ C > 0, ∀ h, 0 < h → h < h₀ →
      (∀ k : ℤ, k ≠ 0 → h * γ / |(k : ℝ)| ^ ν ≤ ‖harmonic k (h / T : ℝ) - 1‖) →
      ∃ X' Y' : ℂ → ℂ, CurveOn ρ' e X' Y' ∧
        (∀ z ∈ strip ρ', IsMidpointStep f h (X' z, Y' z) (X' (z + (h / T : ℝ)), Y' (z + (h / T : ℝ))) ∧
          (1 / 2 : ℝ) • ((X' z, Y' z) + (X' (z + (h / T : ℝ)), Y' (z + (h / T : ℝ)))) ∈ W) ∧
        (∀ z ∈ strip ρ', ‖((X' z, Y' z) : ℂ × ℂ) - (X z, Y z)‖ ≤ C * h ^ 2) ∧
        (∀ z ∈ strip ρ', ‖tangent X' Y' z - tangent X Y z‖ ≤ C * h ^ 2) ∧
        (∀ z ∈ strip ρ', tangent X' Y' z ≠ 0) ∧
        ∀ z ∈ strip ρ', (X' z, Y' z) ∈ W ∧ ‖H (X' z, Y' z) - H (X z, Y z)‖ ≤ 2 * B * (C * h ^ 2) := by
  have kW : ∀ z ∈ strip ρ, (X z, Y z) ∈ W := fun z hz => hW z hz (mem_closedBall_self hR.le)
  obtain ⟨ρ₃, hρ₃, h3ρ, h31, b, hb, c, hc, n, hn, δ, hδ, pN, bd⟩ :=
    exists_orbit_bounds Tb hB hT hρ hK horb kW hreg
  obtain ⟨V, hVo, hVW, hVe, hVb⟩ := exists_curve_nbhd hR hK hW
  have s3 : strip ρ₃ ⊆ strip ρ := strip_mono h3ρ
  have hK3 := hK.mono h3ρ
  have pT := periodicOn_twistDensity (T := T) Tb hK3 (fun z hz => kW z (s3 hz)) pN
  obtain ⟨E, hE⟩ : ∃ E, E = b / δ / δ / (2 * T ^ 3) + B * (b / δ) / (2 * T ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 10 * B ^ 2 * n ^ 2 + 2 * B * n * (n / δ) / T +
    2 * n * (n / δ / δ) / T ^ 2 := ⟨_, rfl⟩
  have hσ0 : 0 < ‖mean (twistDensity f' T X Y)‖ := norm_pos_iff.2 htw
  generalize hσ : ‖mean (twistDensity f' T X Y)‖ = σ at hσ0
  obtain ⟨M, M1, m1, m2, m3, m4, m5, m6⟩ : ∃ M : ℝ, 1 ≤ M ∧ 8 * B ≤ M ∧ 1 / T ≤ M ∧ 1 / γ ≤ M ∧ b ≤ M ∧
      c⁻¹ ≤ M ∧ 2 / σ ≤ M := by
    have i1 : 0 < 1 / T := by positivity
    have i2 : 0 < 1 / γ := by positivity
    have i3 : 0 < c⁻¹ := by positivity
    have i4 : 0 < 2 / σ := by positivity
    refine ⟨1 + 8 * B + 1 / T + 1 / γ + b + c⁻¹ + 2 / σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have M0 : 0 < M := by linarith
  obtain ⟨ε₀, hε₀, C, hC, main⟩ := exists_invariant_curve ν (M := M) (ρ := ρ₃) (r := R / 4) M1 hρ₃
    h31 (by positivity)
  obtain ⟨h₀, hh₀, hl⟩ := exists_small [(2 * M, 1), (B, R / 2), (E, ε₀), (b / δ, R * T ^ 2), (Q, σ / 2),
    (C * E, R / 4)] (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> positivity)
  have k1 := hl (2 * M, 1) (by simp)
  have k2 := hl (B, R / 2) (by simp)
  have k3 := hl (E, ε₀) (by simp)
  have k4 := hl (b / δ, R * T ^ 2) (by simp)
  have k5 := hl (Q, σ / 2) (by simp)
  have k6 := hl (C * E, R / 4) (by simp)
  simp only at k1 k2 k3 k4 k5 k6
  clear hl
  refine ⟨h₀, hh₀, ρ₃ / 2, by positivity, C * E, by positivity, fun h hh hlt hdio => ?_⟩
  have hM2 : h * (2 * M) ≤ 1 := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans k1
  have h1 : h ≤ 1 := (le_mul_of_one_le_right hh.le (by linarith)).trans hM2
  have hhh : h ^ 2 ≤ h₀ := by rw [sq]; exact (mul_le_of_le_one_left hh.le h1).trans hlt.le
  have hB1 : h * B ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hh.le).trans hM2
  have hBR : h * B ≤ R / 2 := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hlt.le hB.le).trans k2
  obtain ⟨F, F', P, hF8, hFp⟩ := Tb.exists_midpoint_exactMap hB hVo hVW hVe hh hB1 hBR
  have hF := hF8.mono hh.le m1
  have kV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V := fun z hz => hVb z hz (mem_closedBall_self (by positivity))
  have hs : b / δ * (h / T / 2) ^ 2 ≤ R := by
    have e1 : b / δ * (h / T / 2) ^ 2 = (b / δ * h) * (h / (4 * T ^ 2)) := by field_simp; norm_num
    have e2 : b / δ * h ≤ R * T ^ 2 :=
      (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans k4
    rw [e1]
    calc _ ≤ (R * T ^ 2) * (1 / (4 * T ^ 2)) := by gcongr
      _ = R / 4 := by field_simp
      _ ≤ R := by linarith
  have err : ∀ z ∈ strip ρ₃, ‖curveError F (h / T) X Y z‖ ≤ h * (E * h ^ 2) := fun z hz => by
    obtain ⟨p1, p2, -, -⟩ := hFp _ (kV z (s3 hz))
    rw [hE]
    exact norm_curveError_le Tb hB hT hh hB1 hK3 (fun w hw => horb w (s3 hw))
      (fun w hw => hW w (s3 hw)) (by positivity) (by positivity)
      (fun w hw => (bd w hw).2.2.2.1.1) (fun w hw => (bd w hw).2.2.2.1.2)
      (fun w hw => (bd w hw).2.2.2.2.1.1) (fun w hw => (bd w hw).2.2.2.2.1.2) hs hz p1 p2
  have shr : h / M ≤ ‖mean (shear F' (h / T : ℝ) X Y)‖ := by
    have pS : PeriodicOn ρ₃ (shear F' (h / T : ℝ) X Y) :=
      (periodic_push hF hK3 (fun z hz => kV z (s3 hz)) fun z hz =>
        norm_pos_iff.1 (hc.trans_le (bd z hz).2.1)).area (pN.shift _)
    have hlow := mean_lower (Q := Q) hρ₃ pS pT hh (fun x => by
        have hx := ofReal_mem_strip hρ₃ x
        obtain ⟨-, p2, p3, p4⟩ := hFp _ (kV _ (s3 hx))
        rw [hQ]
        exact norm_shear_sub_le Tb hB hT hh pN hn.le (by positivity) (fun w hw => (bd w hw).2.2.1)
          (fun w hw => (bd w hw).2.2.2.2.2.2) (fun w hw => (bd w hw).2.2.2.2.2.1.1)
          (fun w hw => (bd w hw).2.2.2.2.2.1.2) hx (kW _ (s3 hx)) p2 p3
          (hF8.near _ (kV _ (s3 hx))) p4) (by
      rw [hσ]
      exact (mul_le_mul_of_nonneg_left hlt.le (by rw [hQ]; positivity)).trans k5)
    rw [hσ] at hlow
    refine le_trans ?_ hlow
    rw [div_le_iff₀ M0]
    have e1 : σ / 2 * (2 / σ) = 1 := by field_simp
    calc h = h * (σ / 2 * (2 / σ)) := by rw [e1, mul_one]
      _ ≤ h * (σ / 2 * M) := by gcongr
      _ = _ := by ring
  obtain ⟨X', Y', g1, g2, g3, g4, g5⟩ := main V F F' P e h (h / T) (E * h ^ 2) X Y hF hh hM2
    (by rw [abs_of_pos (by positivity), div_eq_mul_one_div]; gcongr)
    (fun k hk => le_trans (by
      gcongr
      rw [div_le_iff₀ M0]
      have e1 : γ * (1 / γ) = 1 := by field_simp
      calc h = h * (γ * (1 / γ)) := by rw [e1, mul_one]
        _ ≤ h * (γ * M) := by gcongr
        _ = _ := by ring) (hdio k hk)) hK3
    ⟨fun z hz => (bd z hz).1.trans m4, fun z hz => ((inv_le_comm₀ M0 hc).2 m5).trans (bd z hz).2.1, shr⟩
    (fun z hz => hVb z (s3 hz)) (by positivity)
    ((mul_le_mul_of_nonneg_left hhh hE0.le).trans k3) err
  have g3' : ∀ z ∈ strip (ρ₃ / 2), ‖((X' z, Y' z) : ℂ × ℂ) - (X z, Y z)‖ ≤ C * E * h ^ 2 :=
    fun z hz => by rw [mul_assoc]; exact g3 z hz
  have g6 : ∀ z ∈ strip (ρ₃ / 2), z ∈ strip ρ ∧ (X' z, Y' z) ∈ closedBall (X z, Y z) (R / 4) :=
    fun z hz => ⟨s3 (strip_mono (by linarith) hz), by
      rw [mem_closedBall, dist_eq_norm]
      refine (g3' z hz).trans (le_trans ?_ k6)
      gcongr⟩
  refine ⟨X', Y', g1, fun z hz => ?_, g3', fun z hz => ?_, g5, fun z hz => ?_⟩
  · obtain ⟨hz', hb'⟩ := g6 z hz
    rw [← g2 z hz]
    exact ⟨(hFp _ (hVb z hz' hb')).1, (hFp _ (hVb z hz' hb')).2.1⟩
  · rw [mul_assoc]; exact g4 z hz
  · obtain ⟨hz', hb'⟩ := g6 z hz
    have hbW : closedBall (X z, Y z) (R / 4) ⊆ W :=
      (closedBall_subset_closedBall (by linarith)).trans (hW z hz')
    refine ⟨hbW hb', ?_⟩
    refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℂ)
      (fun w hw => (Tb.ham w (hbW hw)).hasFDerivWithinAt) (C := 2 * B) (fun w hw => ?_)
      (mem_closedBall_self (by positivity)) hb').trans (by gcongr; exact g3' z hz)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 := norm_area_le (f w) v
    simp only [area] at h1
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    exact h1.trans (by gcongr; exact Tb.bdd _ (hbW hw))

/-- **The twist is the derivative of the period.** -/
theorem mean_twist (Tb : HamTube W H f f' e B) (hT : 0 < T) (hρ : 0 < ρ) (hK : CurveOn ρ e X Y)
    (horb : ∀ z ∈ strip ρ, tangent X Y z = (T : ℂ) • f (X z, Y z))
    (kW : ∀ z ∈ strip ρ, (X z, Y z) ∈ W)
    (h0 : ∀ z ∈ strip ρ, deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0) {w : ℝ → ℂ × ℂ} {T' : ℝ}
    (hw : ∀ x : ℝ, HasDerivAt w ((T' : ℂ) • f (X x, Y x) + (T : ℂ) • f' (X x, Y x) (w x)) x)
    (hE : ∀ x : ℝ, area (f (X x, Y x)) (w x) = 1) (hp : w 1 = w 0) :
    mean (twistDensity f' T X Y) = -T' / T ^ 3 := by
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have pN := periodic_conormal hK h0
  have pT := periodicOn_twistDensity (T := T) Tb hK kW pN
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => area (w x) (conormal X Y x))
      (T' / T + T ^ 2 * twistDensity f' T X Y x) x := fun x => by
    have hx := ofReal_mem_strip hρ x
    have n1 := (pN.1.hasDerivAt hx).comp_ofReal
    have n2 := (pN.2.hasDerivAt hx).comp_ofReal
    have w1 := (hw x).fst
    have w2 := (hw x).snd
    have hA := HasDerivAt.sub (HasDerivAt.mul w1 n2) (HasDerivAt.mul w2 n1)
    refine hA.congr_deriv ?_
    -- `Ω(u, N) = 1` along the orbit
    have ux := hK.derivX.hasDerivAt hx
    have uy := hK.perY.deriv.hasDerivAt hx
    have hu : HasDerivAt (tangent X Y) ((T : ℂ) • f' (X x, Y x) (tangent X Y x)) x := by
      refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.fun_const_smul (T : ℂ)
        ((Tb.deriv _ (kW x hx)).comp_hasDerivAt (x : ℂ) (hK.hasDerivAt hx))) ?_
      filter_upwards [(isOpen_strip ρ).mem_nhds hx] with y hy using horb y hy
    have u1 := ux.unique hu.fst
    have u2 := uy.unique hu.snd
    have hone : HasDerivAt (fun z => area (tangent X Y z) (conormal X Y z)) 0 (x : ℂ) := by
      refine (hasDerivAt_const (x : ℂ) (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_strip ρ).mem_nhds hx] with y hy using area_tangent_conormal (h0 y hy)
    have hone' := hone.unique (HasDerivAt.sub (HasDerivAt.mul ux (pN.2.hasDerivAt hx))
      (HasDerivAt.mul uy (pN.1.hasDerivAt hx)))
    rw [u1, u2] at hone'
    have a1 := area_tangent_conormal (h0 x hx)
    have a2 := area_decomp a1 (w x)
    have a3 := hE x
    have a4 := horb x hx
    have a5 : area (tangent X Y x) (w x) = T := by
      rw [a4]; simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a3 ⊢
      linear_combination (T : ℂ) * a3
    rw [a5] at a2
    have a6 : area (f (X x, Y x)) (conormal X Y x) = 1 / T := by
      rw [a4] at a1; simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 ⊢
      rw [eq_div_iff hTc]; linear_combination a1
    have a7 : f' (X x, Y x) (w x) = area (w x) (conormal X Y x) • f' (X x, Y x) (tangent X Y x) +
        (T : ℂ) • f' (X x, Y x) (conormal X Y x) := by
      nth_rewrite 1 [a2]; rw [map_add, map_smul, map_smul]
    have b1 := congrArg Prod.fst a2
    have b2 := congrArg Prod.snd a2
    rw [a7]
    unfold twistDensity
    generalize f' (X x, Y x) (tangent X Y x) = Au at *
    generalize f' (X x, Y x) (conormal X Y x) = AN at *
    generalize area (w x) (conormal X Y x) = a at *
    generalize deriv (fun z => (conormal X Y z).1) (x : ℂ) = N1' at *
    generalize deriv (fun z => (conormal X Y z).2) (x : ℂ) = N2' at *
    generalize f (X x, Y x) = φ at *
    simp only [area, tangent, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at b1 b2 a6 hone' ⊢
    rw [b1, b2]
    generalize conormal X Y x = N at *
    field_simp at a6 ⊢
    linear_combination (T' : ℂ) * a6 - (T : ℂ) * a * hone'
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hd x)
    ((intervalIntegrable_const).add ((pT.intervalIntegrable hρ).const_mul _))
  have h2 : conormal X Y (1 : ℝ) = conormal X Y (0 : ℝ) := by
    have hz := ofReal_mem_strip hρ 0
    have a1 := pN.1.per _ hz
    have a2 := pN.2.per _ hz
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one] at a1 a2 ⊢
    exact Prod.ext a1 a2
  rw [hp, h2, sub_self, intervalIntegral.integral_add intervalIntegrable_const
    ((pT.intervalIntegrable hρ).const_mul _), intervalIntegral.integral_const_mul] at h1
  have h3 : (T' / T : ℂ) + T ^ 2 * mean (twistDensity f' T X Y) = 0 := by simpa [mean] using h1
  rw [eq_div_iff (by positivity)]
  field_simp at h3
  linear_combination h3

end Geomnum
