# Invariant circles of reversible maps

## Question

Let $F$ be a holomorphic map and $R$ a linear involution with $F\circ R\circ F = R$. Let $K$ parametrize a
closed curve with $RK(\theta)=K(-\theta)$ and $F(K(\theta))\approx K(\theta+\omega)$. Is there an exactly
invariant curve near $K$ if $F$ preserves no symplectic form? The theorem below says yes, for one angle and any
number of actions. Its formal proof is `exists_reversible_circle` in `Geomnum/Dynamics/ReversibleCircle.lean`.

| Part of the proof | Lean |
|---|---|
| cohomological equation, parity of its solution | `exists_vector_solution`, `solution_parity` (`StripVector.lean`) |
| symmetry identities (5) to (9) | `error_reflect`, `transfer_reflect` (`ReversibleFrame.lean`), `reflect_normal`, `reflect_twist`, `reflect_defect` (`ReversibleStep.lean`) |
| step 1 and step 2 | `newton_curve`, `newton_frame` (`ReversibleNewton.lean`), `newton_circle_step` (`ReversibleCircle.lean`) |
| iteration and limit | `circle_stage_step`, `circle_limit` (`ReversibleCircle.lean`) |

In the Lean statement the constant $\sigma$ of the Diophantine condition is separate from $M$, and $\varepsilon$ also
bounds the defect $D$.

## Theorem

`W = ℂ^k`, `E` a complex normed space with `dim E = 1 + k`, a conjugation, and a real linear involution `R`,
`|R| ≤ 1`. `S_ρ = {|Im θ| < ρ}`, `J = diag(−1, 1)` on `ℂ × W`, `u⁺(θ) = u(θ + ω)`. Real means: real on ℝ. Constants:
`M ≥ 1`, `ν ∈ ℕ`, `0 < ρ ≤ 1`, `r > 0`.

`ℂ × W` carries the maximum norm.

(H1) `F` is holomorphic on the open set `V ⊂ E`, maps real points to real points, `|DF| ≤ M`, `|DF(z) − DF(z')| ≤ M|z − z'|` on
balls in `V`, and `F(RF(z)) = Rz` whenever `z, RF(z) ∈ V`.

(H2) `|e^{2πikω} − 1| ≥ M^{−1}|k|^{−ν}` for `k ≠ 0`, `ω` real.

(H3) `K: S_ρ → E` and `N: S_ρ → L(W, E)` are holomorphic, 1-periodic, real, the ball of radius `r` about
each `K(θ)` lies in `V`, and `RK(θ) = K(−θ)`, `RN(θ) = N(−θ)`. The frame
`P(θ)(a, w) = aK'(θ) + N(θ)w` is invertible with `|P|, |P^{−1}| ≤ M`.

With `P⁺G = DF(K)P`, `G = [[1 + e₁, λ], [e₂, 1 + D]]` in the blocks of `ℂ × W`:

(H4) `|⟨λ⟩ w₀| ≥ 1/M` for a real `w₀ ∈ W`, `|w₀| ≤ 1`, `⟨·⟩` the mean over a period.

(H5) `|F∘K − K⁺| ≤ ε`, `|D| ≤ ε` on `S_ρ`.

There are `ε₀ > 0` and `C`, depending on `M, ν, ρ, r, k` only, such that `ε ≤ ε₀` gives a real holomorphic
1-periodic `K̂` on `S_{ρ/2}` with

    F(K̂(θ)) = K̂(θ + ω),   RK̂(θ) = K̂(−θ),   |K̂ − K| ≤ Cε.

No symplectic form and no preserved volume enters. In the symplectic theorem exactness gives the
vanishing mean of the normal error. Here (7) and (9) give it.

## Proof

`C` denotes constants that depend on `M, ν, k`, and `0 < δ ≤ 1`. `ū(θ) = u(−θ − ω)`. The mean satisfies
`⟨ū⟩ = ⟨u⟩`, and `(ū)‾ = u`.

**Cohomological equation.** For `u` on `S_ρ` with `⟨u⟩ = 0`, `g⁺ − g = u` has one solution with `⟨g⟩ = 0`, and
`|g| ≤ Cδ^{−ν−1}|u|` on `S_{ρ−δ}`. If `ū = −u`, then `g(−θ) = g(θ)`. If `ū = u`, then `g(−θ) = −g(θ)`:

    σ(θ) = g(−θ):  σ⁺ − σ = g(−θ − ω) − g(−θ) = −u(−θ − ω) = −ū

so `±σ` solves the equation of `g`, and has mean zero.

**Symmetry identities.** `E = F∘K − K⁺`, `Ê = (P⁺)^{−1}E = (Ê₁, Ê₂)`, `|E| ≤ ε`.

    DF(K)K' = K'⁺ + E'                                    derivative of E
    |e₁|, |e₂| ≤ Cε/δ on S_{ρ−δ}                            (e₁, e₂) = (P⁺)^{−1}E', Cauchy
    RK'(θ) = −K'(−θ),  so  RP(θ) = P(−θ)J                                              (5)
    F(K(−θ − ω) + RE(θ)) = K(−θ)                           F∘R∘F = R at K(θ)
    E(−θ − ω) = −DF(K(−θ − ω)) RE(θ) + O(Cε²)               Taylor
    Ê(−θ − ω) = −G(−θ − ω) J Ê(θ) + O(Cε²)                  (5), E(−θ − ω) = P(−θ)Ê(−θ − ω)
    DF(RF(z)) R DF(z) = R                                  derivative of F∘R∘F = R
    G(−θ − ω) J G(θ) = J + O(C|E|)                          z = K(θ), (5)

Blocks of the last two identities:

    \bar λ = λ + O(Cε/δ)          if |D| ≤ ε                                                      (6)
    \bar Ê₂ = −Ê₂ + O(Cε²/δ)      if |D| ≤ ε                                                      (7)
    \bar Ê₁ = Ê₁ − λÊ₂ + O(Cε²/δ)                                                              (8)
    \bar D = −D + O(C(|D|² + |E|/δ))                                                          (9)

**Step 1, the curve.** Seek `K̃ = K + Pξ`, `ξ = (ξ₁, ξ₂)`.

    F(K̃) − K̃⁺ = P⁺(Ê + Gξ − ξ⁺) + O(M|Pξ|²)                                              (10)
    a = ½(Ê₂ − \bar Ê₂):   \bar a = −a,  ⟨a⟩ = 0,  a = Ê₂ + O(Cε²/δ)                             by (7)
    ξ₂⁺ − ξ₂ = a,   ξ₂ = g + c w₀,  ⟨g⟩ = 0,  c ∈ ℂ                    ξ₂ is even
    s = Ê₁ + λξ₂,   c from ⟨s⟩ = 0,   |c| ≤ Cδ^{−ν−1}ε                                       by (H4)
    \bar s = Ê₁ − λÊ₂ + λ(ξ₂ + a) + O(Cε²δ^{−ν−2}) = s + O(Cε²δ^{−ν−2})         (6), (8), \bar ξ₂ = ξ₂⁺
    ξ₁⁺ − ξ₁ = ½(s + \bar s),   ⟨ξ₁⟩ = 0                                  ξ₁ is odd

With these `ξ`, `|ξ| ≤ Cδ^{−2ν−2}ε`, and the bracket in (10) is

    first row   Ê₁ + ξ₁ + e₁ξ₁ + λξ₂ − ξ₁⁺ = e₁ξ₁ + ½(s − \bar s)
    second row  Ê₂ + e₂ξ₁ + ξ₂ + Dξ₂ − ξ₂⁺ = e₂ξ₁ + Dξ₂ + Ê₂ − a

so `Ẽ = F(K̃) − K̃⁺` satisfies `|Ẽ| ≤ Cδ^{−p}ε²`, `p = 4ν + 4`. `RP(θ)ξ(θ) = P(−θ)Jξ(θ) = P(−θ)ξ(−θ)`
gives `RK̃(θ) = K̃(−θ)`.

**Step 2, the frame.** `P̂ = (K̃', N)`, `|P̂ − P| ≤ Cδ^{−p}ε`, with blocks `λ̂, D̂` of `Ĝ`, `|D̂| ≤ Cδ^{−p}ε`.

    a_D = ½(D̂ − \bar D̂):   \bar a_D = −a_D,  ⟨a_D⟩ = 0
    D̂ − a_D = ½(D̂ + \bar D̂) = O(C(|D̂|² + |Ẽ|/δ)) = O(Cδ^{−2p}ε²)                              by (9)
    η⁺ − η = a_D,  ⟨η⟩ = 0,   η: S → L(W, W) even
    Ñ = N(1 + η):   RÑ(θ) = N(−θ)(1 + η(−θ)) = Ñ(−θ)
    1 + D̃ = (1 + η⁺)^{−1}(1 + D̂)(1 + η)
    D̃ = (1 + η⁺)^{−1}(D̂ − a_D + D̂η) = O(Cδ^{−q}ε²),   q = 2p + ν + 1
    λ̃ = λ̂(1 + η) = λ + O(Cδ^{−q}ε)

**Iteration.** One step maps data with error `ε` on `S_ρ` to data with error `Cδ^{−q}ε²` on `S_{ρ−4δ}`, and
changes `K, P, λ` by `Cδ^{−q}ε`. With `δ_n = 2^{−n−4}ρ`, `ε_{n+1} = Cδ_n^{−q}ε_n²`, the losses sum to `ρ/2`. For `ε₀` small,
`ε_n ≤ ε 2^{−(q+1)n}`, the changes sum to `Cε`, and (H1), (H3), (H4) hold throughout with `2M` and `r/2`. `K_n`
converges uniformly on `S_{ρ/2}`, and the limit has error zero. ∎
