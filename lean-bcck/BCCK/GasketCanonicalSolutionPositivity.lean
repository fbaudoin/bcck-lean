module
public import BCCK.GasketCanonicalSolutionDilation
public import BCCK.GasketCanonicalLower
public import BCCK.GasketHuntPathFacts
public import BCCK.GasketCanonicalUsualMarkov
public import BCCK.WhiteWickPos
public import BCCK.RieszWickPos

/-! # Fixed-point positivity of the original gasket solutions -/

@[expose] public section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalSolutionPositivity
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketSourceHeatData
open GasketCanonicalSolutionDilation GasketCanonicalStrongMarkov

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties
local notation "law" => GasketMeasurablePathKernel.law

private theorem positive_kernel (t : ℝ) (ht : 0 < t) (x y : Space) : 0 < p t x y := by
  obtain ⟨c,C,hc,_,h⟩ := GasketCanonicalLower.subgaussian_lower
  exact (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le (h t ht x y)

private theorem measurable_state_uncurry : Measurable (Function.uncurry state) :=
  measurable_uncurry_of_continuous_of_measurable state_continuous measurable_state

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]

/-- Strict positivity at each fixed positive time and each original gasket point. -/
theorem white_ae_pos (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (β : ℝ)
    (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (hfn : 0 ≤ᵐ[μ] f) (hfne : ¬ f =ᵐ[μ] 0) (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    ∀ᵐ ω ∂P, 0 < white D basis β f hf hfb ((t,x),ω) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hv := WhiteWickPos.chaos_ae_pos μ p heat semigroupData law state
    measurable_state_uncurry GasketCanonicalHeat.continuousOn_kernel
    GasketTransitionLawIntegration.transition_density filtration
    GasketCanonicalUsualMarkov.adapted_state strongMarkov exponent heatConstant upper
    exponent_lt_one heatConstant_pos.le β f hf hfb hfn D basis t ht' x
    (GasketHuntPathFacts.starts_at x) positive_kernel hfne
  have he := WhiteChaosJointField.field_ae μ p (heat).measurable (heat).nonneg (heat).mass
    (heat).symmetric (heat).chapman exponent heatConstant (fun s hs y ↦ upper s hs y y)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis t ht' x
  filter_upwards [he,hv] with ω he hv
  have hw : white D basis β f hf hfb ((t,x),ω) = _ := he
  rw [hw]
  exact hv

/-- Strict fixed-point positivity for each original admissible positive Sobolev order. -/
theorem colored_ae_pos (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
    (β : ℝ) (hβ : 0 ≤ β) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (hfn : 0 ≤ᵐ[μ] f) (hfne : ¬ f =ᵐ[μ] 0) (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    ∀ᵐ ω ∂P, 0 < colored α D basis hα ha β f hf hfb ((t,x),ω) :=
  RieszWickPos.joint_field_ae_pos μ p heat GasketCanonicalHeat.continuousOn_kernel semigroupData
    exponent heatConstant heatConstant_pos.le upper α hα (color_range α ha).1
    (color_range α ha).2 law state measurable_state_uncurry
    GasketTransitionLawIntegration.transition_density filtration
    GasketCanonicalUsualMarkov.adapted_state strongMarkov f hf hfb hfn β hβ t
    (NNReal.coe_pos.mpr ht) x (GasketHuntPathFacts.starts_at x) D basis positive_kernel hfne

end BCCK.GasketCanonicalSolutionPositivity
