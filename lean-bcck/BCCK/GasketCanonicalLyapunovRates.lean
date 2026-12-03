module
public import BCCK.GasketEuclideanHeatBounds
public import BCCK.GasketCanonicalFieldBounds
public import BCCK.GasketHuntPathFacts
public import BCCK.WhiteLyapunovRate
public import BCCK.ColoredCanonicalQuantitativeRate

/-! # Actual white and colored moment rates for the canonical gasket fields -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalLyapunovRates
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalStrongMarkov

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "h" => GasketSourceHeatData.kernelProperties
local notation "Q" => GasketMeasurablePathKernel.law
local notation "s" => GasketSourceHeatData.semigroupData

private theorem measurable_process : Measurable (Function.uncurry state) :=
  StrongMarkovStateProperty.measurable_process_of_continuous_paths state measurable_state state_continuous

private theorem path_continuity :
    ∀ x, ∀ᵐ a ∂Q x, Continuous (fun t ↦ state t a) :=
  fun _ ↦ Eventually.of_forall state_continuous

private theorem one_lt_walk : 1 < walk := one_lt_two.trans_le two_le_walk

private theorem dimension_identity : walk*exponent = hausdorff := by
  unfold exponent
  rw [mul_comm,div_mul_cancel₀ _ positive_walk.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

section White

variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- The actual named white gasket field has the same rate at every point and for
every nonzero nonnegative bounded initial equivalence class. -/
theorem white_exists (β q : ℝ) (hq : 1 ≤ q) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (x : Space) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ),
      0 ≤ᵐ[μ] f → ¬ f =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (∫ ω, white D basis β f hf hb ((t,x),ω)^q ∂P)/t)
        atTop (𝓝 ℓ) := by
  obtain ⟨v,V,hv,hV,hVol⟩ := GasketEuclideanHeatBounds.ahlfors
  obtain ⟨c,C,hc,hC,hSG⟩ := GasketEuclideanHeatBounds.subgaussian
  have hL (t : ℝ) (ht : 0 < t) (x y : Space) := (hSG t ht x y).1
  have hU (t : ℝ) (ht : 0 < t) (x y : Space) := (hSG t ht x y).2
  have hub := FundamentalWhiteNorm.uniform_upper p exponent walk c C hc hC hU
  obtain ⟨ℓ,hℓ,hRate⟩ := WhiteLyapunovRate.exists_rate μ p h s Q state measurable_process
    GasketCanonicalHeat.continuousOn_kernel GasketTransitionLawIntegration.transition_density
    filtration GasketCanonicalUsualMarkov.adapted_state strongMarkov GasketHuntPathFacts.starts_at
    β exponent walk c C one_lt_walk hc hC exponent_nonneg exponent_lt_one hL hU D basis
    hausdorff V v hV hv (fun x r hr ↦ (hVol x r hr).1) (fun x r hr ↦ (hVol x r hr).2)
    GasketInfinitePaths.zero q hq
  refine ⟨ℓ,hℓ,fun x f hf hb h₀ hne ↦ (hRate x f hf hb h₀ hne).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he := GasketCanonicalFieldBounds.white_ae C hC.le hub D basis β f hf hb t ht x
  have hh := integral_congr_ae (he.mono (fun _ hω ↦ congrArg (· ^ q) hω))
  exact congrArg (fun a : ℝ ↦ Real.log a/t) hh

end White

section Colored

variable (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (h).measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (h).measurable)))

/-- The actual named colored gasket field has a common real-order rate and the
source quantitative bounds with original admissibility and structural constants. -/
theorem colored_bounds :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ β > 0, ∀ q ≥ 1, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      (∀ (x : Space) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ),
        0 ≤ᵐ[μ] f → ¬ f =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω,
          colored α D basis hα ha β f hf hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 ℓ)) ∧
      (1 < q → K₁*q*(β^2*(q-1))^(walk/((1+2*α)*walk-hausdorff)) ≤ ℓ) ∧
      (2 ≤ q → ℓ ≤ K₂*q*(β^2*(q-1))^(walk/((1+2*α)*walk-hausdorff))) := by
  obtain ⟨v,V,hv,hV,hVol⟩ := GasketEuclideanHeatBounds.ahlfors
  obtain ⟨c,C,hc,hC,hSG⟩ := GasketEuclideanHeatBounds.subgaussian
  have hL (t : ℝ) (ht : 0 < t) (x y : Space) := (hSG t ht x y).1
  have hU (t : ℝ) (ht : 0 < t) (x y : Space) := (hSG t ht x y).2
  have hub := FundamentalWhiteNorm.uniform_upper p exponent walk c C hc hC hU
  obtain ⟨K₁,K₂,hK₁,hK₂,hRes⟩ := ColoredCanonicalQuantitativeRate.bounds μ p h s Q state measurable_process
    GasketCanonicalHeat.continuousOn_kernel GasketTransitionLawIntegration.transition_density
    filtration GasketCanonicalUsualMarkov.adapted_state strongMarkov path_continuity GasketHuntPathFacts.starts_at
    exponent walk c C one_lt_walk hc hC α hα (color_range α ha).1 (color_range α ha).2 hL hU D basis
    hausdorff V v hV hv (fun x r hr ↦ (hVol x r hr).1) (fun x r hr ↦ (hVol x r hr).2)
    dimension_identity ha GasketInfinitePaths.zero
  refine ⟨K₁,K₂,hK₁,hK₂,fun β hβ q hq ↦ ?_⟩
  obtain ⟨ℓ,hℓ,hRate,hLo,hHi⟩ := hRes β hβ q hq
  refine ⟨ℓ,hℓ,fun x f hf hb h₀ hne ↦ (hRate x f hf hb h₀ hne).congr' ?_,hLo,hHi⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he := GasketCanonicalFieldBounds.colored_ae C hC.le hub α hα ha D basis β f hf hb t ht x
  have hh := integral_congr_ae (he.mono (fun _ hω ↦ congrArg (· ^ q) hω))
  exact congrArg (fun a : ℝ ↦ Real.log a/t) hh

end Colored

end BCCK.GasketCanonicalLyapunovRates
