module
public import BCCK.StandingAssumption
public import BCCK.NoiseLaw
public import BCCK.AmendedTheoremA
public import BCCK.AmendedTheoremAMoments
public import BCCK.AmendedTheoremB
public import BCCK.AmendedTheoremD
public import BCCK.AmendedTheoremDWhite
public import BCCK.SourceColoredUniformMildIncrements
public import BCCK.SourceWhiteUniformMildIncrements

/-! # Theorems A–D of the paper

The four main theorems of the revised manuscript, stated from the single hypothesis
`S : StandingAssumption X A V` (Assumption 2.1). Each theorem has two parts: `_colored` for
`0 < α` and `_white` for `α = 0`, which is admissible exactly when `d_h < d_w`.

A noise is any isonormal process `W` on `L²(ℝ₊; 𝓦^{-α})`, on any complete probability space.
The Hilbert basis that appears next to it is an auxiliary choice in the construction of the
stochastic integral; every statement holds for all bases.

The Lyapunov exponents `S.coloredLyapunov hα hadm β q` and `S.whiteLyapunov hrec β q` depend on
the standing data, `α`, `β` and the order `q` only. Theorem C identifies them with the
logarithmic moment limits for *every* noise, and the constants in Theorem D are chosen without
reference to a noise, as in the paper.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
namespace BCCK.StandingAssumption

/-- Condition (ii) of the definition of a mild solution:
`sup_{(t,x) ∈ (0,T] × X} E[u(t,x)²] < ∞` for every `T`. -/
def BoundedSecondMoments {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : (ℝ≥0 × X) × Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X, ∫ ω, u ((t,x),ω) ^ 2 ∂P ≤ M

variable {X A V : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : StandingAssumption X A V)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Colored noise, `0 < α` -/
section Colored

/-- The Sobolev space `𝓦^{-α}`. -/
abbrev ColoredSpace (α : ℝ) := RieszSobolev.Sobolev S.μ α S.kernel S.heat.measurable

variable [P.IsComplete]

/-- Jointly measurable adapted fields that satisfy the mild equation for the noise `W`.
The moment condition of the paper is `BoundedSecondMoments`. -/
abbrev ColoredSolution {α : ℝ} (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α))) (u₀ : X → ℝ) (β : ℝ) :=
  ColoredMildCompetitor.Solution S.μ S.kernel S.heat.measurable α W basis u₀ β

variable {α : ℝ} (hα : 0 < α) (hadm : Parameters.Admissible S.dh S.dw α)

/-- The kernels of the Wiener chaos expansion of `u(t,x)`. -/
def coloredChaosKernel {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ) (β : ℝ)
    {t : ℝ} (ht : 0 < t) (x : X) (n : ℕ) : HilbertWienerTransport.Kernel (S.ColoredSpace α) n :=
  ColoredSourceChaosSum.kernels S.μ S.kernel S.heat (S.dh / S.dw) S.Cp S.kernel_uniform α hα
    (S.admissible_range hadm).1 S.Cp_pos.le (S.admissible_range hadm).2 u₀ h₀ hb β t ht x n

/-- **Theorem A, colored noise.** Existence, uniqueness, chaos expansion, finite moments,
nonnegativity and strict positivity. -/
theorem theoremA_colored {β : ℝ} (hβ : 0 < β) {u₀ : X → ℝ} (h₀ : Measurable u₀)
    (hb : MemLp u₀ ∞ S.μ) (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α))) :
    ∃ u : S.ColoredSolution W basis u₀ β, BoundedSecondMoments P u.value ∧
      (∀ v : S.ColoredSolution W basis u₀ β, BoundedSecondMoments P v.value →
        ∀ (t : ℝ≥0) (x : X),
          (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ u.value ((t,x),ω)) ∧
      (∀ (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X), ∃ F : Lp ℝ 2 P,
        (fun ω ↦ u.value ((t,x),ω)) =ᵐ[P] (F : Ω → ℝ) ∧
        HasSum (fun n ↦ HilbertWienerTransport.integral W basis n
          (S.coloredChaosKernel hα hadm h₀ hb β ht x n)) F) ∧
      (∀ q : ℝ, 2 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X,
        ∫ ω, |u.value ((t,x),ω)| ^ q ∂P ≤ M) ∧
      (0 ≤ᵐ[S.μ] u₀ → ∀ t : ℝ≥0, 0 < (t:ℝ) → ∀ x : X, ∀ᵐ ω ∂P, 0 ≤ u.value ((t,x),ω)) ∧
      (0 ≤ᵐ[S.μ] u₀ → ¬ u₀ =ᵐ[S.μ] 0 →
        ∀ t : ℝ≥0, 0 < (t:ℝ) → ∀ x : X, ∀ᵐ ω ∂P, 0 < u.value ((t,x),ω)) := by
  have := S.secondCountable
  have hr := (S.admissible_range hadm).1
  have hD := (S.admissible_range hadm).2
  obtain ⟨u, hu, huniq⟩ := ColoredBoundedUniqueness.exists_unique_bounded S.μ S.kernel S.heat
    (S.dh / S.dw) S.Cp S.kernel_uniform α hα hr S.Cp_pos.le u₀ β W basis hD h₀ hb
  refine ⟨u, hu, huniq, fun t ht x ↦ ?_, fun q hq T ↦ ?_, fun hn t ht x ↦ ?_,
    fun hn hne t ht x ↦ ?_⟩
  · exact ⟨_, AmendedTheoremA.Colored.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.Cp_pos.le S.kernel_uniform α hα hr hD u₀ h₀ hb β t ht x W basis u hu,
      ColoredSourceChaosSum.hasSum_value S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.kernel_uniform α hα hr S.Cp_pos.le hD u₀ h₀ hb β W basis t ht x⟩
  · exact AmendedTheoremAMoments.colored_finite_time_moments S.μ S.kernel S.heat
      (S.dh / S.dw) S.Cp S.Cp_pos.le S.kernel_uniform α hα hr hD u₀ h₀ hb β W basis u hu q hq T
  · exact AmendedTheoremA.Colored.ae_nonneg S.μ S.kernel S.heat S.kernel_continuousOn
      S.heatSemigroup (S.dh / S.dw) S.Cp S.Cp_pos.le S.kernel_uniform α hα hr hD S.law S.path
      S.measurable_path S.kernel_transition S.filtration S.adapted_path S.strongMarkov_state
      u₀ h₀ hb hn β hβ.le t ht x (S.startsAt x) W basis u hu
  · exact AmendedTheoremA.Colored.ae_pos S.μ S.kernel S.heat S.kernel_continuousOn
      S.heatSemigroup (S.dh / S.dw) S.Cp S.Cp_pos.le S.kernel_uniform α hα hr hD S.law S.path
      S.measurable_path S.kernel_transition S.filtration S.adapted_path S.strongMarkov_state
      u₀ h₀ hb hn β hβ.le t ht x (S.startsAt x) W basis S.kernel_pos hne u hu

include hα hadm in
/-- **Theorem B, colored noise.** Under `wBE(κ)` every mild solution has one modification that is
jointly continuous on `(0,∞) × X` and, on `[a,b] × closedBall x₀ R`, Hölder continuous of every
order `δt < ((1+2α)d_w-d_h)/(2d_w)` in time and `δx < min(κ, ((1+2α)d_w-d_h)/2)` in space. -/
theorem theoremB_colored [CompleteSpace X] {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C)
    (hw : HeatSpatialSmoothing.WeakBakryEmery S.μ S.kernel κ S.dw C)
    {β : ℝ} {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ)
    (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α)))
    (u : S.ColoredSolution W basis u₀ β) (hu : BoundedSecondMoments P u.value) :
    ∃ U : HolderExhaustion.Domain X → Ω → ℝ, Measurable (Function.uncurry U) ∧
      (∀ z, U z =ᵐ[P] fun ω ↦ u.value ((AmendedTheoremB.Colored.toNN z, z.2), ω)) ∧
      ∀ᵐ ω ∂P, Continuous (fun z ↦ U z ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ,
          0 < δt → δt < ((1+2*α)*S.dw-S.dh)/(2*S.dw) →
          0 < δx → δx < min κ (((1+2*α)*S.dw-S.dh)/2) →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X,
            a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b → dist s.2 x₀ ≤ R →
            a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |U s ω - U t ω| ≤ K * (|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2 ^ δx) := by
  have := S.secondCountable
  have hq : 0 < 1 / (S.dw - 1) := one_div_pos.mpr (sub_pos.mpr S.one_lt_dw)
  exact AmendedTheoremB.Colored.holder_modification S.μ (Classical.arbitrary X) S.dh S.dw S.cμ
    S.Cμ S.dh_pos S.dw_pos S.cμ_pos S.volume_lower S.volume_upper S.kernel S.heat
    S.heatSemigroup (1 / (S.dw - 1)) S.cp S.Cp hq S.cp_pos S.Cp_pos S.kernel_lower
    S.kernel_upper α hα (S.admissible_range hadm).1 (S.admissible_range hadm).2 κ C hκ hκ1 hC
    hw β u₀ h₀ hb W basis u hu

include hα hadm in
/-- **Theorem B, moments of the increments, colored noise.** On `[a,b] × X` with `0 < a`, the
`q`-th moments of the increments of `u` are bounded by `K(|t-s|^{θt q} + d(x,y)^{θx q})`. The
constant is chosen before the noise and before the initial condition, of which only the bound
`‖u₀‖_∞ ≤ N` is used. -/
theorem increment_moments_colored {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hw : HeatSpatialSmoothing.WeakBakryEmery S.μ S.kernel κ S.dw C) (β : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {θt θx : ℝ}
    (hθt : 0 < θt) (hθt' : θt < ((1+2*α)*S.dw-S.dh)/(2*S.dw))
    (hθx : 0 < θx) (hθx' : θx < min κ (((1+2*α)*S.dw-S.dh)/2))
    {q : ℝ} (hq : 2 ≤ q) {N : ℝ} (hN : 0 ≤ N) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
      (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
      (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α)))
      (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ∞ S.μ → lpNorm u₀ ∞ S.μ ≤ N →
      ∀ u : S.ColoredSolution W basis u₀ β, BoundedSecondMoments P u.value →
      ∀ s t : ℝ≥0, (s:ℝ) ∈ Icc a b → (t:ℝ) ∈ Icc a b → ∀ x y : X,
        ∫ ω, |u.value ((t,x),ω) - u.value ((s,y),ω)| ^ q ∂P ≤
          K * (|(t:ℝ)-(s:ℝ)| ^ (θt*q) + dist x y ^ (θx*q)) := by
  have := S.secondCountable
  have hr := (S.admissible_range hadm).1
  have hD := (S.admissible_range hadm).2
  have hp : 0 < 1 / (S.dw - 1) := one_div_pos.mpr (sub_pos.mpr S.one_lt_dw)
  refine ⟨SourceColoredUniformMildIncrements.coefficient α (S.dh / S.dw) S.dw
    (1 / (S.dw - 1)) S.cp S.Cp κ C β a b θt θx q N, ?_⟩
  intro Ω _ P _ W ι basis u₀ h₀ hb hbN u hu s t hs ht x y
  have h := (SourceColoredUniformMildIncrements.source_moment_le S.μ S.kernel S.heat
    S.heatSemigroup (S.dh / S.dw) S.dw (1 / (S.dw - 1)) S.cp S.Cp
    (div_pos S.dh_pos S.dw_pos).le S.dw_pos hp S.cp_pos S.Cp_pos S.kernel_lower S.kernel_upper
    α hα hr hD κ C hκ hC hw β S.dh rfl a b ha hab θt θx hθt hθt' hθx hθx' q hq N hN).2
    W basis u₀ h₀ hb hbN ((t:ℝ),x) ((s:ℝ),y) ht hs
  have e (r : ℝ≥0) (hr₀ : 0 < (r:ℝ)) (z : X) : (fun ω ↦ u.value ((r,z),ω)) =ᵐ[P]
      fun ω ↦ ColoredChaosConvolution.coefficient S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
        S.kernel_uniform α hα hr S.Cp_pos.le hD u₀ h₀ hb β W basis (((r:ℝ),ω),z) :=
    (AmendedTheoremA.Colored.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp S.Cp_pos.le
      S.kernel_uniform α hα hr hD u₀ h₀ hb β r hr₀ z W basis u hu).trans
      (ColoredChaosConvolution.coefficient_ae S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
        S.kernel_uniform α hα hr S.Cp_pos.le hD u₀ h₀ hb β W basis r hr₀ z).symm
  refine (integral_congr_ae ?_).trans_le h.2
  filter_upwards [e t (ha.trans_le ht.1) x, e s (ha.trans_le hs.1) y] with ω h₁ h₂
  exact congrArg₂ (fun c d : ℝ ↦ |c - d| ^ q) h₁ h₂

include hα hadm in
/-- Moments of mild solutions do not depend on the noise that drives them. -/
theorem colored_moment_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [P'.IsComplete]
    {β : ℝ} {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ)
    (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α)))
    (u : S.ColoredSolution W basis u₀ β) (hu : BoundedSecondMoments P u.value)
    (W' : IsonormalData.Data (S.ColoredSpace α) Ω' P') {ι' : Type*}
    (basis' : HilbertBasis ι' ℝ (TemporalNoise.Space (S.ColoredSpace α)))
    (u' : S.ColoredSolution W' basis' u₀ β) (hu' : BoundedSecondMoments P' u'.value)
    (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X) (q : ℝ) :
    ∫ ω, u.value ((t,x),ω) ^ q ∂P = ∫ ω, u'.value ((t,x),ω) ^ q ∂P' := by
  have := S.secondCountable
  have hr := (S.admissible_range hadm).1
  have hD := (S.admissible_range hadm).2
  have e := AmendedTheoremA.Colored.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
    S.Cp_pos.le S.kernel_uniform α hα hr hD u₀ h₀ hb β t ht x W basis u hu
  have e' := AmendedTheoremA.Colored.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
    S.Cp_pos.le S.kernel_uniform α hα hr hD u₀ h₀ hb β t ht x W' basis' u' hu'
  have h := NoiseLaw.chaos_moment_eq W W' basis basis' _ _ _
    (ColoredSourceChaosSum.hasSum_value S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.kernel_uniform α hα hr S.Cp_pos.le hD u₀ h₀ hb β W basis t ht x)
    (ColoredSourceChaosSum.hasSum_value S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.kernel_uniform α hα hr S.Cp_pos.le hD u₀ h₀ hb β W' basis' t ht x) q
  exact (integral_congr_ae (e.mono fun ω h ↦ congrArg (· ^ q) h)).trans
    (h.trans (integral_congr_ae (e'.mono fun ω h ↦ congrArg (· ^ q) h)).symm)

include hα hadm in
/-- The rate function of the solutions driven by one fixed noise, with its quantitative
bounds. Used only to define `coloredLyapunov`. -/
theorem exists_coloredLyapunov : ∃ (Λ : ℝ → ℝ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    (Λ β 1 = 0 ∧ StrictMonoOn (fun q ↦ Λ β q / q) (Ici 1) ∧
      Tendsto (fun q ↦ Λ β q / q) atTop atTop ∧
      (∀ q : ℝ, 1 < q → c*q*(β^2*(q-1))^(S.dw/((1+2*α)*S.dw-S.dh)) ≤ Λ β q) ∧
      (∀ q : ℝ, 2 ≤ q → Λ β q ≤ C*q*(β^2*(q-1))^(S.dw/((1+2*α)*S.dw-S.dh)))) ∧
    ∀ q : ℝ, 1 ≤ q → ∀ (x : X) (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ∞ S.μ →
      0 ≤ᵐ[S.μ] u₀ → ¬ u₀ =ᵐ[S.μ] 0 →
      ∀ v : S.ColoredSolution (NoiseLaw.canonicalNoise (S.ColoredSpace α))
          (NoiseLaw.canonicalBasis (S.ColoredSpace α)) u₀ β,
        BoundedSecondMoments (IsonormalConstruction.law
          (NoiseLaw.basisIndex (S.ColoredSpace α))) v.value →
        Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω) ^ q
          ∂IsonormalConstruction.law (NoiseLaw.basisIndex (S.ColoredSpace α))) / t)
          atTop (𝓝 (Λ β q)) := by
  have := S.secondCountable
  obtain ⟨c, C, hc, hC, h⟩ := AmendedTheoremD.main S.μ S.kernel S.heat S.heatSemigroup S.law
    S.path S.measurable_path S.kernel_continuousOn S.kernel_transition S.filtration
    S.adapted_path S.strongMarkov_state S.continuous_path S.startsAt (S.dh / S.dw) S.dw S.cp
    S.Cp S.one_lt_dw S.cp_pos S.Cp_pos α hα (S.admissible_range hadm).1
    (S.admissible_range hadm).2 S.kernel_lower S.kernel_upper
    (NoiseLaw.canonicalNoise (S.ColoredSpace α)) (NoiseLaw.canonicalBasis (S.ColoredSpace α))
    S.dh S.Cμ S.cμ S.Cμ_pos S.cμ_pos S.volume_lower S.volume_upper S.dw_mul_ratio hadm
    (Classical.arbitrary X)
  choose! Λ hΛ using h
  refine ⟨Λ, c, C, hc, hC, fun β hβ ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hΛ β hβ
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩

/-- The moment Lyapunov exponent `λ_q(β)` for colored noise. -/
def coloredLyapunov : ℝ → ℝ → ℝ := (S.exists_coloredLyapunov hα hadm).choose

/-- **Theorem C, colored noise.** For every noise, every nonzero nonnegative bounded initial
condition and every point, `t⁻¹ log E[u(t,x)^q]` converges to `λ_q(β)`. -/
theorem theoremC_colored {β : ℝ} (hβ : 0 < β) {q : ℝ} (hq : 1 ≤ q) {u₀ : X → ℝ}
    (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ) (hn : 0 ≤ᵐ[S.μ] u₀) (hne : ¬ u₀ =ᵐ[S.μ] 0)
    (W : IsonormalData.Data (S.ColoredSpace α) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (S.ColoredSpace α)))
    (u : S.ColoredSolution W basis u₀ β) (hu : BoundedSecondMoments P u.value) (x : X) :
    Tendsto (fun t : ℝ ↦ Real.log (∫ ω, u.value ((t.toNNReal,x),ω) ^ q ∂P) / t) atTop
      (𝓝 (S.coloredLyapunov hα hadm β q)) := by
  have := S.secondCountable
  obtain ⟨c, C, -, -, h⟩ := (S.exists_coloredLyapunov hα hadm).choose_spec
  obtain ⟨v, hv, -⟩ := ColoredBoundedUniqueness.exists_unique_bounded S.μ S.kernel S.heat
    (S.dh / S.dw) S.Cp S.kernel_uniform α hα (S.admissible_range hadm).1 S.Cp_pos.le u₀ β
    (NoiseLaw.canonicalNoise (S.ColoredSpace α)) (NoiseLaw.canonicalBasis (S.ColoredSpace α))
    (S.admissible_range hadm).2 h₀ hb
  refine ((h β hβ).2 q hq x u₀ h₀ hb hn hne v hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht' : 0 < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal t ht.le]
  exact congrArg (fun m ↦ Real.log m / t) (S.colored_moment_eq hα hadm h₀ hb
    (NoiseLaw.canonicalNoise (S.ColoredSpace α)) (NoiseLaw.canonicalBasis (S.ColoredSpace α))
    v hv W basis u hu t.toNNReal ht' x q)

/-- **Theorem D, colored noise.** The constants depend only on the standing data and `α`. -/
theorem theoremD_colored : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    (∀ q : ℝ, 2 ≤ q → S.coloredLyapunov hα hadm β q ≤
      C*q*(β^2*(q-1))^(S.dw/((1+2*α)*S.dw-S.dh))) ∧
    (∀ q : ℝ, 1 < q → c*q*(β^2*(q-1))^(S.dw/((1+2*α)*S.dw-S.dh)) ≤
      S.coloredLyapunov hα hadm β q) ∧
    S.coloredLyapunov hα hadm β 1 = 0 ∧
    StrictMonoOn (fun q ↦ S.coloredLyapunov hα hadm β q / q) (Ici 1) ∧
    Tendsto (fun q ↦ S.coloredLyapunov hα hadm β q / q) atTop atTop := by
  obtain ⟨c, C, hc, hC, h⟩ := (S.exists_coloredLyapunov hα hadm).choose_spec
  refine ⟨c, C, hc, hC, fun β hβ ↦ ?_⟩
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := h β hβ
  exact ⟨h₅, h₄, h₁, h₂, h₃⟩

end Colored

/-! ## Space-time white noise, `α = 0` and `d_h < d_w` -/
section White

variable [P.IsComplete]

/-- Jointly measurable adapted fields that satisfy the mild equation for the white noise `W`. -/
abbrev WhiteSolution (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ)) (u₀ : X → ℝ) (β : ℝ) :=
  WhiteMildCompetitor.Solution S.μ S.kernel S.heat.measurable W basis u₀ β

theorem white_time : HolderSourceExponents.time 0 S.dw S.dh = (S.dw-S.dh)/(2*S.dw) := by
  unfold HolderSourceExponents.time
  ring

theorem white_space (κ : ℝ) :
    HolderSourceExponents.space 0 S.dw S.dh κ = min κ ((S.dw-S.dh)/2) := by
  unfold HolderSourceExponents.space
  congr 1
  ring

variable (hrec : S.dh < S.dw)

/-- The kernels of the Wiener chaos expansion of `u(t,x)`. -/
def whiteChaosKernel {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ) (β : ℝ)
    {t : ℝ} (ht : 0 < t) (x : X) (n : ℕ) : HilbertWienerTransport.Kernel (Lp ℝ 2 S.μ) n :=
  WhiteSourceChaosSum.kernels S.μ S.kernel S.heat.measurable S.heat.nonneg S.heat.mass
    S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal (S.ratio_lt_one hrec)
    S.Cp_pos.le β u₀ h₀ hb t ht x n

/-- **Theorem A, white noise.** Uniqueness holds even without the moment condition, which every
solution satisfies. -/
theorem theoremA_white {β : ℝ} {u₀ : X → ℝ} (h₀ : Measurable u₀)
    (hb : MemLp u₀ ∞ S.μ) (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ)) :
    ∃ u : S.WhiteSolution W basis u₀ β, BoundedSecondMoments P u.value ∧
      (∀ v : S.WhiteSolution W basis u₀ β, ∀ (t : ℝ≥0) (x : X),
        (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ u.value ((t,x),ω)) ∧
      (∀ (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X), ∃ F : Lp ℝ 2 P,
        (fun ω ↦ u.value ((t,x),ω)) =ᵐ[P] (F : Ω → ℝ) ∧
        HasSum (fun n ↦ HilbertWienerTransport.integral W basis n
          (S.whiteChaosKernel hrec h₀ hb β ht x n)) F) ∧
      (∀ q : ℝ, 2 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X,
        ∫ ω, |u.value ((t,x),ω)| ^ q ∂P ≤ M) ∧
      (0 ≤ᵐ[S.μ] u₀ → ∀ t : ℝ≥0, 0 < (t:ℝ) → ∀ x : X, ∀ᵐ ω ∂P, 0 ≤ u.value ((t,x),ω)) ∧
      (0 ≤ᵐ[S.μ] u₀ → ¬ u₀ =ᵐ[S.μ] 0 →
        ∀ t : ℝ≥0, 0 < (t:ℝ) → ∀ x : X, ∀ᵐ ω ∂P, 0 < u.value ((t,x),ω)) := by
  have := S.secondCountable
  have hr := S.ratio_lt_one hrec
  obtain ⟨u, hu, huniq⟩ := AmendedTheoremA.White.exists_unique_amended S.μ S.kernel S.heat
    (S.dh / S.dw) S.Cp S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb W basis
  refine ⟨u, hu, huniq, fun t ht x ↦ ?_, fun q hq T ↦ ?_, fun hn t ht x ↦ ?_,
    fun hn hne t ht x ↦ ?_⟩
  · exact ⟨_, AmendedTheoremA.White.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb W basis t ht x u,
      WhiteSourceChaosSum.hasSum_value S.μ S.kernel S.heat.measurable S.heat.nonneg
      S.heat.mass S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal hr
      S.Cp_pos.le β u₀ h₀ hb W basis t ht x⟩
  · exact WhiteChaosMomentRate.finite_time_moments S.μ S.kernel S.heat.measurable
      S.heat.nonneg S.heat.mass S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp
      S.kernel_diagonal hr S.Cp_pos.le β u₀ h₀ hb W basis u q hq T
  · exact AmendedTheoremA.White.ae_nonneg S.μ S.kernel S.heat S.heatSemigroup S.law S.path
      S.measurable_path S.kernel_continuousOn S.kernel_transition S.filtration S.adapted_path
      S.strongMarkov_state (S.dh / S.dw) S.Cp S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb hn
      W basis t ht x (S.startsAt x) u
  · exact AmendedTheoremA.White.ae_pos S.μ S.kernel S.heat S.heatSemigroup S.law S.path
      S.measurable_path S.kernel_continuousOn S.kernel_transition S.filtration S.adapted_path
      S.strongMarkov_state (S.dh / S.dw) S.Cp S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb hn
      W basis t ht x (S.startsAt x) S.kernel_pos hne u

include hrec in
/-- **Theorem B, white noise.** Same statement as `theoremB_colored` at `α = 0`. -/
theorem theoremB_white [CompleteSpace X] {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C)
    (hw : HeatSpatialSmoothing.WeakBakryEmery S.μ S.kernel κ S.dw C)
    {β : ℝ} {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ)
    (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ)) (u : S.WhiteSolution W basis u₀ β) :
    ∃ U : HolderExhaustion.Domain X → Ω → ℝ, Measurable (Function.uncurry U) ∧
      (∀ z, U z =ᵐ[P] fun ω ↦ u.value ((AmendedTheoremB.Colored.toNN z, z.2), ω)) ∧
      ∀ᵐ ω ∂P, Continuous (fun z ↦ U z ω) ∧
        ∀ a b R : ℝ, 0 < a → ∀ x₀ : X, ∀ δt δx : ℝ,
          0 < δt → δt < (S.dw-S.dh)/(2*S.dw) →
          0 < δx → δx < min κ ((S.dw-S.dh)/2) →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : HolderExhaustion.Domain X,
            a ≤ (s.1:ℝ) → (s.1:ℝ) ≤ b → dist s.2 x₀ ≤ R →
            a ≤ (t.1:ℝ) → (t.1:ℝ) ≤ b → dist t.2 x₀ ≤ R →
            |U s ω - U t ω| ≤ K * (|(s.1:ℝ)-(t.1:ℝ)| ^ δt + dist s.2 t.2 ^ δx) := by
  have := S.secondCountable
  have hq : 0 < 1 / (S.dw - 1) := one_div_pos.mpr (sub_pos.mpr S.one_lt_dw)
  have h := AmendedTheoremB.White.holder_modification S.μ (Classical.arbitrary X) S.dh S.dw
    S.cμ S.Cμ S.dh_pos S.dw_pos hrec S.cμ_pos S.volume_lower S.volume_upper S.kernel S.heat
    S.heatSemigroup (1 / (S.dw - 1)) S.cp S.Cp hq S.cp_pos S.Cp_pos S.kernel_lower
    S.kernel_upper κ C hκ hκ1 hC hw β u₀ h₀ hb W basis u
  rw [S.white_time, S.white_space] at h
  exact h

include hrec in
/-- **Theorem B, moments of the increments, white noise.** Same statement as
`increment_moments_colored` at `α = 0`. -/
theorem increment_moments_white {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hw : HeatSpatialSmoothing.WeakBakryEmery S.μ S.kernel κ S.dw C) (β : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {θt θx : ℝ}
    (hθt : 0 < θt) (hθt' : θt < (S.dw-S.dh)/(2*S.dw))
    (hθx : 0 < θx) (hθx' : θx < min κ ((S.dw-S.dh)/2))
    {q : ℝ} (hq : 2 ≤ q) {N : ℝ} (hN : 0 ≤ N) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
      (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
      (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ))
      (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ∞ S.μ → lpNorm u₀ ∞ S.μ ≤ N →
      ∀ (u : S.WhiteSolution W basis u₀ β) (s t : ℝ≥0),
        (s:ℝ) ∈ Icc a b → (t:ℝ) ∈ Icc a b → ∀ x y : X,
        ∫ ω, |u.value ((t,x),ω) - u.value ((s,y),ω)| ^ q ∂P ≤
          K * (|(t:ℝ)-(s:ℝ)| ^ (θt*q) + dist x y ^ (θx*q)) := by
  have := S.secondCountable
  have hr := S.ratio_lt_one hrec
  have hp : 0 < 1 / (S.dw - 1) := one_div_pos.mpr (sub_pos.mpr S.one_lt_dw)
  rw [← S.white_time] at hθt'
  rw [← S.white_space] at hθx'
  refine ⟨SourceWhiteUniformMildIncrements.coefficient (S.dh / S.dw) S.dw (1 / (S.dw - 1))
    S.cp S.Cp κ C β a b θt θx q N, ?_⟩
  intro Ω _ P _ W ι basis u₀ h₀ hb hbN u s t hs ht x y
  have h := (SourceWhiteUniformMildIncrements.source_moment_le S.μ S.kernel S.heat
    S.heatSemigroup (S.dh / S.dw) S.dw (1 / (S.dw - 1)) S.cp S.Cp
    (div_pos S.dh_pos S.dw_pos).le hr S.dw_pos hp S.cp_pos S.Cp_pos S.kernel_lower
    S.kernel_upper κ C hκ hC hw S.dh rfl β N hN a b ha hab θt θx hθt hθt' hθx hθx' q hq).2
    W basis u₀ h₀ hb hbN ((t:ℝ),x) ((s:ℝ),y) ht hs
  have e (r : ℝ≥0) (hr₀ : 0 < (r:ℝ)) (z : X) : (fun ω ↦ u.value ((r,z),ω)) =ᵐ[P]
      fun ω ↦ WhiteChaosConvolution.coefficient S.μ S.kernel S.heat.measurable S.heat.nonneg
        S.heat.mass S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal hr
        S.Cp_pos.le β u₀ h₀ hb W basis (((r:ℝ),ω),z) :=
    (AmendedTheoremA.White.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
      S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb W basis r hr₀ z u).trans
      (WhiteChaosJointField.field_ae S.μ S.kernel S.heat.measurable S.heat.nonneg S.heat.mass
        S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal hr S.Cp_pos.le
        β u₀ h₀ hb W basis r hr₀ z).symm
  refine (integral_congr_ae ?_).trans_le h.2
  filter_upwards [e t (ha.trans_le ht.1) x, e s (ha.trans_le hs.1) y] with ω h₁ h₂
  exact congrArg₂ (fun c d : ℝ ↦ |c - d| ^ q) h₁ h₂

include hrec in
/-- Moments of mild solutions do not depend on the white noise that drives them. -/
theorem white_moment_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [P'.IsComplete]
    {β : ℝ} {u₀ : X → ℝ} (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ)
    (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ)) (u : S.WhiteSolution W basis u₀ β)
    (W' : IsonormalData.Data (Lp ℝ 2 S.μ) Ω' P') {ι' : Type*}
    (basis' : HilbertBasis ι' ℝ (WhiteNoiseSpace.Space S.μ))
    (u' : S.WhiteSolution W' basis' u₀ β)
    (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X) (q : ℝ) :
    ∫ ω, u.value ((t,x),ω) ^ q ∂P = ∫ ω, u'.value ((t,x),ω) ^ q ∂P' := by
  have := S.secondCountable
  have hr := S.ratio_lt_one hrec
  have e := AmendedTheoremA.White.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
    S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb W basis t ht x u
  have e' := AmendedTheoremA.White.ae_eq_chaos S.μ S.kernel S.heat (S.dh / S.dw) S.Cp
    S.kernel_uniform hr S.Cp_pos.le β u₀ h₀ hb W' basis' t ht x u'
  have h := NoiseLaw.chaos_moment_eq W W' basis basis' _ _ _
    (WhiteSourceChaosSum.hasSum_value S.μ S.kernel S.heat.measurable S.heat.nonneg S.heat.mass
      S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal hr S.Cp_pos.le
      β u₀ h₀ hb W basis t ht x)
    (WhiteSourceChaosSum.hasSum_value S.μ S.kernel S.heat.measurable S.heat.nonneg S.heat.mass
      S.heat.symmetric S.heat.chapman (S.dh / S.dw) S.Cp S.kernel_diagonal hr S.Cp_pos.le
      β u₀ h₀ hb W' basis' t ht x) q
  exact (integral_congr_ae (e.mono fun ω h ↦ congrArg (· ^ q) h)).trans
    (h.trans (integral_congr_ae (e'.mono fun ω h ↦ congrArg (· ^ q) h)).symm)

include hrec in
/-- The rate function of the solutions driven by one fixed white noise, with its quantitative
bounds. Used only to define `whiteLyapunov`. -/
theorem exists_whiteLyapunov : ∃ (Λ : ℝ → ℝ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    (Λ β 1 = 0 ∧ StrictMonoOn (fun q ↦ Λ β q / q) (Ici 1) ∧
      Tendsto (fun q ↦ Λ β q / q) atTop atTop ∧
      (∀ q : ℝ, 1 < q → c*q*(β^2*(q-1))^(S.dw/(S.dw-S.dh)) ≤ Λ β q) ∧
      (∀ q : ℝ, 2 ≤ q → Λ β q ≤ C*q*(β^2*(q-1))^(S.dw/(S.dw-S.dh)))) ∧
    ∀ q : ℝ, 1 ≤ q → ∀ (x : X) (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ∞ S.μ →
      0 ≤ᵐ[S.μ] u₀ → ¬ u₀ =ᵐ[S.μ] 0 →
      ∀ v : S.WhiteSolution (NoiseLaw.canonicalNoise (Lp ℝ 2 S.μ))
          (NoiseLaw.canonicalBasis (Lp ℝ 2 S.μ)) u₀ β,
        Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω) ^ q
          ∂IsonormalConstruction.law (NoiseLaw.basisIndex (Lp ℝ 2 S.μ))) / t)
          atTop (𝓝 (Λ β q)) := by
  obtain ⟨c, C, hc, hC, h⟩ := AmendedTheoremDWhite.main S.μ (Classical.arbitrary X) S.dh S.dw
    S.cμ S.Cμ S.cμ_pos S.volume_lower S.volume_upper S.p S.p_continuous S.cp S.Cp S.cp_pos
    S.Cp_pos S.p_lower S.p_upper S.semigroup S.law S.path S.measurable_path S.filtration
    S.adapted_path S.transition S.strongMarkov S.continuous_path S.dh_pos S.two_le_dw hrec
    S.Cμ_pos (NoiseLaw.canonicalNoise (Lp ℝ 2 S.μ)) (NoiseLaw.canonicalBasis (Lp ℝ 2 S.μ))
  refine ⟨fun β q ↦ SourceWhiteRateFamily.rate S.μ (Classical.arbitrary X) S.dh S.dw S.cμ S.Cμ
    S.cμ_pos S.volume_lower S.volume_upper S.p S.p_continuous S.cp S.Cp S.cp_pos S.Cp_pos
    S.p_lower S.p_upper S.semigroup S.law S.path S.measurable_path S.filtration S.adapted_path
    S.transition S.strongMarkov S.continuous_path S.dh_pos S.two_le_dw hrec β S.Cμ_pos
    (NoiseLaw.canonicalNoise (Lp ℝ 2 S.μ)) (NoiseLaw.canonicalBasis (Lp ℝ 2 S.μ)) q,
    c, C, hc, hC, fun β hβ ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h β hβ
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, fun q hq x u₀ h₀ hb hn hne v ↦ h₆ q hq u₀ h₀ hb hn hne v x⟩

/-- The moment Lyapunov exponent `λ_q(β)` for space-time white noise. -/
def whiteLyapunov : ℝ → ℝ → ℝ := (S.exists_whiteLyapunov hrec).choose

/-- **Theorem C, white noise.** For every white noise, every nonzero nonnegative bounded initial
condition and every point, `t⁻¹ log E[u(t,x)^q]` converges to `λ_q(β)`. -/
theorem theoremC_white {β : ℝ} (hβ : 0 < β) {q : ℝ} (hq : 1 ≤ q) {u₀ : X → ℝ}
    (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ S.μ) (hn : 0 ≤ᵐ[S.μ] u₀) (hne : ¬ u₀ =ᵐ[S.μ] 0)
    (W : IsonormalData.Data (Lp ℝ 2 S.μ) Ω P) {ι : Type*}
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space S.μ))
    (u : S.WhiteSolution W basis u₀ β) (x : X) :
    Tendsto (fun t : ℝ ↦ Real.log (∫ ω, u.value ((t.toNNReal,x),ω) ^ q ∂P) / t) atTop
      (𝓝 (S.whiteLyapunov hrec β q)) := by
  have := S.secondCountable
  obtain ⟨c, C, -, -, h⟩ := (S.exists_whiteLyapunov hrec).choose_spec
  obtain ⟨v, -, -⟩ := AmendedTheoremA.White.exists_unique_amended S.μ S.kernel S.heat
    (S.dh / S.dw) S.Cp S.kernel_uniform (S.ratio_lt_one hrec) S.Cp_pos.le β u₀ h₀ hb
    (NoiseLaw.canonicalNoise (Lp ℝ 2 S.μ)) (NoiseLaw.canonicalBasis (Lp ℝ 2 S.μ))
  refine ((h β hβ).2 q hq x u₀ h₀ hb hn hne v).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht' : 0 < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal t ht.le]
  exact congrArg (fun m ↦ Real.log m / t) (S.white_moment_eq hrec h₀ hb
    (NoiseLaw.canonicalNoise (Lp ℝ 2 S.μ)) (NoiseLaw.canonicalBasis (Lp ℝ 2 S.μ))
    v W basis u t.toNNReal ht' x q)

/-- **Theorem D, white noise.** The constants depend only on the standing data. -/
theorem theoremD_white : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    (∀ q : ℝ, 2 ≤ q → S.whiteLyapunov hrec β q ≤ C*q*(β^2*(q-1))^(S.dw/(S.dw-S.dh))) ∧
    (∀ q : ℝ, 1 < q → c*q*(β^2*(q-1))^(S.dw/(S.dw-S.dh)) ≤ S.whiteLyapunov hrec β q) ∧
    S.whiteLyapunov hrec β 1 = 0 ∧
    StrictMonoOn (fun q ↦ S.whiteLyapunov hrec β q / q) (Ici 1) ∧
    Tendsto (fun q ↦ S.whiteLyapunov hrec β q / q) atTop atTop := by
  obtain ⟨c, C, hc, hC, h⟩ := (S.exists_whiteLyapunov hrec).choose_spec
  refine ⟨c, C, hc, hC, fun β hβ ↦ ?_⟩
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := h β hβ
  exact ⟨h₅, h₄, h₁, h₂, h₃⟩

end White
end BCCK.StandingAssumption
