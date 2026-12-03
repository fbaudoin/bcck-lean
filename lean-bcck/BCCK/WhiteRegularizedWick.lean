module

public import BCCK.GivenWickKernelAverage
public import BCCK.HeatInitialProfile
public import BCCK.WhiteSmoothedPath
public import BCCK.SourceHeatKernelProperties

/-! # Actual bounded spatially smoothed Wick average for the original white noise -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.WhiteRegularizedWick

variable {X A Ω : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (ν : Measure A) [IsProbabilityMeasure ν]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ s > 0, ∀ x, p s x x ≤ C * s ^ (-r))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hlaw : ∀ A : Set X, MeasurableSet A →
    ν.real (B T ⁻¹' A) = ∫ y in A, p T x y ∂μ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {P : Measure Ω} (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (β : ℝ)

local notation "f" => u₀ ∘ B T
local notation "v" => WhiteSmoothedPath.direction μ p k.measurable k.symmetric k.chapman
  B hB r C hC hu (T : ℝ) ε hT hε
local notation "R" => ‖β‖ * Real.sqrt ((T : ℝ) * (C * 2 ^ (-r) * ε ^ (-r)))

def value : Lp ℝ 2 P := GivenWickAverage.average D ν (β • v) f

include k hB hT hlaw in
omit [SigmaFinite μ] in
theorem law_eq : Measure.map (B T) ν = HeatL2Operator.rowMeasure μ (p T) x :=
  HeatTransitionExpectation.law_eq μ ν (B T) (hB.comp (measurable_const.prodMk measurable_id))
    (p T) (k.nonneg T hT) x hlaw

include k hB hT hlaw in
omit [SigmaFinite μ] in
theorem law_ac : Measure.map (B T) ν ≪ μ := by
  rw [law_eq μ p k ν B hB T hT x hlaw]
  exact withDensity_absolutelyContinuous _ _

include k hB hT hlaw h₀ hb in
omit [SigmaFinite μ] in
theorem memLp_initial : MemLp f ∞ ν := by
  let hsec : Measurable (B T) := hB.comp (measurable_const.prodMk measurable_id)
  have hb' := (law_ac μ p k ν B hB T hT x hlaw).ae_le (ae_le_lpNorm_exponent_top hb)
  exact memLp_top_of_bound (h₀.comp hsec).aestronglyMeasurable _
    (ae_of_ae_map hsec.aemeasurable hb')

include k hB hC hu hT hε in
theorem norm_scaled_direction (a : A) : ‖(β • v) a‖ ≤ R := by
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (WhiteSmoothedPath.norm_direction_le μ p k.measurable
    k.symmetric k.chapman B hB r C hC hu T ε hT hε a) (norm_nonneg _)

include k hB hC hu hT hε in
theorem stronglyMeasurable_scaled_direction
    [IsSeparable (TemporalNoise.timeMeasure.prod μ)] :
    StronglyMeasurable (β • v) :=
  (WhiteSmoothedPath.stronglyMeasurable_direction μ p k.measurable k.symmetric k.chapman
    B hB r C hC hu T ε hT hε).const_smul β

include hlaw h₀ hb in
theorem value_ae_nonneg [IsSeparable (TemporalNoise.timeMeasure.prod μ)]
    (hn : 0 ≤ᵐ[μ] u₀) : 0 ≤ᵐ[P] value μ p k ν B hB r C hC hu T hT ε hε u₀ D β := by
  have hsec : Measurable (B T) := hB.comp (measurable_const.prodMk measurable_id)
  have hn' := ae_of_ae_map hsec.aemeasurable ((law_ac μ p k ν B hB T hT x hlaw).ae_le hn)
  exact GivenWickAverage.average_ae_nonneg D ν (β • v) f
    (stronglyMeasurable_scaled_direction μ p k B hB r C hC hu T hT ε hε β) R
    (norm_scaled_direction μ p k B hB r C hC hu T hT ε hε β)
    (memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb) hn'

include hlaw h₀ hb in
theorem integral_value [IsSeparable (TemporalNoise.timeMeasure.prod μ)] :
    (∫ ω, value μ p k ν B hB r C hC hu T hT ε hε u₀ D β ω ∂P) =
      HeatInitialProfile.value μ p u₀ T x := by
  rw [value, GivenWickAverage.integral_average D ν (β • v) f
    (stronglyMeasurable_scaled_direction μ p k B hB r C hC hu T hT ε hε β) R
    (norm_scaled_direction μ p k B hB r C hC hu T hT ε hε β)
    (memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)]
  rw [HeatInitialProfile.value, ite_eq_left hT, HeatSpatialSmoothing.average]
  exact HeatTransitionExpectation.expectation μ ν (B T)
    (hB.comp (measurable_const.prodMk measurable_id)) (p T)
    (k.measurable.comp (measurable_const.prodMk measurable_id)) (k.nonneg T hT) x hlaw u₀ h₀

/-- The actual symmetric kernel before identifying the averaged path heat chain. -/
def kernel (n : ℕ) : HilbertWienerTransport.Kernel (Lp ℝ 2 μ) n :=
  GivenWickKernelAverage.kernel ν (β • v) f n

include hlaw h₀ hb in
/-- The original smoothed Wick average has its actual multiple-integral expansion. -/
theorem hasSum_value [P.IsComplete] [IsSeparable (TemporalNoise.timeMeasure.prod μ)]
    {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    HasSum (fun n ↦ HilbertWienerTransport.integral D basis n
      (kernel μ p k ν B hB r C hC hu T hT ε hε u₀ β n))
      (value μ p k ν B hB r C hC hu T hT ε hε u₀ D β) :=
  GivenWickKernelAverage.hasSum_average D basis ν (β • v) f
    (stronglyMeasurable_scaled_direction μ p k B hB r C hC hu T hT ε hε β) R
    (norm_scaled_direction μ p k B hB r C hC hu T hT ε hε β)
    (memLp_initial μ p k ν B hB T hT x hlaw u₀ h₀ hb)

end BCCK.WhiteRegularizedWick
