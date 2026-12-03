module
public import BCCK.ColoredSourceTimeSupport
public import BCCK.ChronologicalDivergenceSeries
public import BCCK.WhiteHeatCreationSum
/-! # The actual original colored chronological lift series

The proved factorial energy of the actual source kernels constructs a genuine
original predictable lift sum. The same original Itô isometry maps this true
sum to the source colored chaos value minus its literal initial heat mean.
Physical identification with the random heat coefficient is subsequent.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct Topology NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatCreationSum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))


local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β
local notation "OK" => ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "v₀" => HeatInitialProfile.value μ p u₀

set_option maxHeartbeats 800000 in
/-- Every actual chronological source lift integrates to its normalized source chaos term. -/
theorem integral_lift_kernel (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n (OK n t ht x)) =
    I (n+1) (K t ht x (n+1)) := by
  have hi := ColoredHeatChronology.integral_lift_source μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n t ht x
  have hs := MultipleWienerIntegral.integral_symmetric D basis (n+1)
    (ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β n t ht x)
  exact hi.trans hs

set_option maxHeartbeats 800000 in
/-- Exact factorial source energy gives summability of actual chronological kernel norms. -/
theorem summable_kernel_energy (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun n ↦ ‖OK n t ht x‖ ^ 2) := by
  have he := (HilbertWienerTransport.hasSum_energy D basis (K t ht x) _
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis t ht x)).summable
  have hs := (summable_nat_add_iff 1).mpr he
  convert hs using 1
  funext n
  change ‖(OK n t ht x).val‖ ^ 2 = _
  exact (ColoredHeatChronology.factorial_norm_kernel_sq μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n t ht x).symm

set_option maxHeartbeats 800000 in
/-- The actual original predictable source heat lifts genuinely form a summable series. -/
theorem summable_lift (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun n ↦ GivenChronologicalCreation.lift D basis n (OK n t ht x)) :=
  ChronologicalDivergenceSeries.summable_lift D basis (fun n ↦ OK n t ht x)
    (summable_kernel_energy μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)

/-- The true sum of the original predictable colored source heat lifts. -/
abbrev value (t : ℝ) (ht : 0 < t) (x : X) :=
  ∑' n, GivenChronologicalCreation.lift D basis n (OK n t ht x)

/-- Actual convergence of the full original predictable creation series to its true sum. -/
abbrev hasSum_value (t : ℝ) (ht : 0 < t) (x : X) :=
  (summable_lift μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).hasSum

set_option maxHeartbeats 800000 in
/-- The original Itô integral of the true lift sum equals the actual source
chaos value minus its exact initial heat mean, with no extra coupling factor. -/
abbrev integral_value (t : ℝ) (ht : 0 < t) (x : X) :=
  WhiteHeatCreationSum.isometry_sum_eq (GivenChronologicalCreation.integral D basis)
    (fun n ↦ GivenChronologicalCreation.lift D basis n (OK n t ht x))
    (summable_lift μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
    (fun n ↦ I (n+1) (K t ht x (n+1)))
    (V t ht x - PAM.OrderedWienerFull.constant D.indexedNoise (v₀ t x))
    (by
      have hv := (hasSum_nat_add_iff' 1).mpr
        (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
          u₀ h₀ hb β D basis t ht x)
      simpa only [Finset.sum_range_one, ColoredSourceChaosSum.kernels,
        HilbertWienerTransport.integral_zero] using hv)
    (fun n ↦ integral_lift_kernel μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n t ht x)
end BCCK.ColoredHeatCreationSum
