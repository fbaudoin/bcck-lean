module

public import BCCK.ChronologicalRegularizedHorizon
public import BCCK.ColoredSourceSectionSeries
public import BCCK.RieszWickNonneg

/-! # The canonical original colored heat-regularized mild equation -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

namespace BCCK.RieszRegularizedMildCreation

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable))) (ε : ℝ≥0)

local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu (ε : ℝ)
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β
local notation "Q" => RieszHeatSmoothing.symmetric μ γ p k r C hu ε
local notation "OK" => ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "V" => fun t ht x ↦
  WienerSmoothingLimit.value D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu) (K t ht x) ε

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The canonical predictable input has the regularized prior slots on the original law. -/
def coefficient (t : ℝ) (ht : 0 < t) (x : X) : GivenChronologicalCreation.Target D :=
  ChronologicalRegularizedCreation.coefficient D basis S (fun n ↦ OK n t ht x)

local notation "B" => coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The deterministic spatial map in the original terminal integral gives the true
smoothed colored chaos value minus its unchanged initial heat term. -/
theorem integral_coefficient (t : ℝ) (ht : 0 < t) (x : X) :
    ChronologicalRegularizedCreation.integral D basis S (B t ht x) =
      V t ht x - PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) := by
  have hS := RieszSobolevHeat.norm_operator_le μ γ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu ε
  have hv := WienerSmoothingLimit.hasSum_value D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu)
    (K t ht x) (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x) ε
  have he := ChronologicalRegularizedCreation.integral_eq_sub_mean D basis S hS (fun n ↦ OK n t ht x)
    (ColoredHeatCreationSum.summable_kernel_energy μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis t ht x)
    (K t ht x) (fun n ↦ ColoredHeatCreationSum.integral_lift_kernel μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n t ht x) (V t ht x) hv
  have hz : I 0 (Q 0 (K t ht x 0)) =
      PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) :=
    (congrArg (I 0) (ChronologicalRegularizedCreation.symmetric_zero S (K t ht x 0))).trans
      (HilbertWienerTransport.integral_zero D basis (HeatInitialProfile.value μ p u₀ t x))
  exact he.trans (congrArg (fun u : Lp ℝ 2 P ↦ V t ht x - u) hz)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem coefficient_supported (t : ℝ) (ht : 0 < t) (x : X) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator (B t ht x).val =ᵐ[Measure.prod T P]
      (B t ht x).val := by
  have helper := ChronologicalRegularizedCreation.coefficient_supported D basis S
    (RieszSobolevHeat.norm_operator_le μ γ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu ε) t ht
    (fun n ↦ OK n t ht x)
    (ColoredHeatCreationSum.summable_kernel_energy μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis t ht x)
  exact helper (fun n ↦ ChronologicalRegularizedCreation.row_zero_strict_of_lift_supported D basis
    t ht n (OK n t ht x) (ColoredChaosAdapted.lift_supported μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n t ht x))

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual finite-horizon equation uses the original color heat and original Itô operator. -/
theorem mild_terminal (t : ℝ) (ht : 0 < t) (x : X) :
    V t ht x = PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) +
      ChronologicalRegularizedCreation.atTime D basis S t.toNNReal (B t ht x) := by
  rw [ChronologicalRegularizedCreation.atTime_eq_integral_of_supported D basis S _ _
    (coefficient_supported μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε t ht x)]
  exact ((eq_sub_iff_add_eq.mp
    (integral_coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε t ht x)).symm).trans (add_comm _ _)

end BCCK.RieszRegularizedMildCreation
