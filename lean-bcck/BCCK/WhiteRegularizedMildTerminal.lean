module

public import BCCK.ChronologicalRegularizedHorizon
public import BCCK.WhiteWickNonneg
public import BCCK.WhiteHeatPriorKernel
public import BCCK.WhiteHeatRowSupport

/-! # The canonical original white heat-regularized mild equation -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 450000

namespace BCCK.WhiteRegularizedMildCreation

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (ε : ℝ≥0)

local notation "hdiag" => fun t ht x ↦ hu t ht x x
local notation "S" => s.operator ε
local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hdiag hr hC β u₀ h₀ hb
local notation "Q" => WhiteHeatSmoothing.symmetric μ p s ε
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis
local notation "V" => WhiteHeatChaosSmoothing.value μ p k s r C hu hr hC β u₀ h₀ hb D basis
local notation "I" => HilbertWienerTransport.integral D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual canonical predictable input built from the regularized prior kernels. -/
def coefficient (t : ℝ) (ht : 0 < t) (x : X) : GivenChronologicalCreation.Target D :=
  ChronologicalRegularizedCreation.coefficient D basis S (fun n ↦ OK n t ht x)

local notation "B" => coefficient μ p k s r C hu hr hC β u₀ h₀ hb D basis ε

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Integration of the canonical predictable coefficient against the spatially smoothed
white noise yields the exact regularized value minus the unsmoothed initial heat profile. -/
theorem integral_coefficient (t : ℝ) (ht : 0 < t) (x : X) :
    ChronologicalRegularizedCreation.integral D basis S (B t ht x) =
      V t ht x ε - PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) := by
  have hS := WhiteHeatSmoothing.norm_original_le μ p k s r C hu ε
  have hv := WienerSmoothingLimit.hasSum_value D basis (WhiteHeatSmoothing.symmetric μ p s)
    (K t ht x) (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
    (WhiteHeatChaosSmoothing.summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb D basis t ht x) ε
  have he := ChronologicalRegularizedCreation.integral_eq_sub_mean D basis S hS (fun n ↦ OK n t ht x)
    (WhiteHeatCreationSum.summable_kernel_energy μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis t ht x)
    (K t ht x) (fun n ↦ WhiteHeatChronologicalRows.integral_lift_kernel μ p k.measurable k.nonneg
      k.mass k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis n t ht x)
    (V t ht x ε) hv
  have hz : I 0 (Q 0 (K t ht x 0)) =
      PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) :=
    (congrArg (I 0) (ChronologicalRegularizedCreation.symmetric_zero S (K t ht x 0))).trans
      (HilbertWienerTransport.integral_zero D basis (HeatInitialProfile.value μ p u₀ t x))
  exact he.trans (congrArg (fun u : Lp ℝ 2 P ↦ V t ht x ε - u) hz)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem coefficient_supported (t : ℝ) (ht : 0 < t) (x : X) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator (B t ht x).val =ᵐ[Measure.prod T P]
      (B t ht x).val :=
  ChronologicalRegularizedCreation.coefficient_supported D basis S
    (WhiteHeatSmoothing.norm_original_le μ p k s r C hu ε) t ht
    (fun n ↦ OK n t ht x)
    (WhiteHeatCreationSum.summable_kernel_energy μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis t ht x)
    (fun n ↦ WhiteHeatRowSupport.row_zero_outside_nn μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis n t ht x)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual finite-horizon equation uses the named supplied original heat and noise. -/
theorem mild_terminal (t : ℝ) (ht : 0 < t) (x : X) :
    V t ht x ε = PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x) +
      ChronologicalRegularizedCreation.atTime D basis S t.toNNReal (B t ht x) := by
  rw [ChronologicalRegularizedCreation.atTime_eq_integral_of_supported D basis S _ _
    (coefficient_supported μ p k s r C hu hr hC β u₀ h₀ hb D basis ε t ht x)]
  exact ((eq_sub_iff_add_eq.mp
    (integral_coefficient μ p k s r C hu hr hC β u₀ h₀ hb D basis ε t ht x)).symm).trans (add_comm _ _)

end BCCK.WhiteRegularizedMildCreation
