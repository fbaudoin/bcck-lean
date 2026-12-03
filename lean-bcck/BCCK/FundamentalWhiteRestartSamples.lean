module
public import BCCK.FundamentalWhiteRestartPrior
public import BCCK.WhiteHeatSampleCoefficients

/-! Original white endpoint lifts have the literal randomized last-time coefficient. -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FundamentalWhiteRestartSamples
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "J" => FundamentalWhitePast.chronological μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure

omit [MetricSpace X] in
private theorem coefficient_sample_sections (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ y ∂μ,
      (fun ω ↦ HilbertIntegrandFubini.equivalence (H := ℝ) μ P
        (GivenChronologicalRows.coefficient D basis n w) (y,ω)) =ᵐ[P]
        (GivenChronologicalCreation.orderedIntegral D basis n
          (WhiteSpatialPriorRows.sections μ w y) :
          Ω → ℝ) := by
  have : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := WhiteSpatialPriorRows.actual_coefficient_diagram μ D basis n w
  have hs := NestedL2Sections.hilbert_sections
    (H := GivenChronologicalCreation.Kernel D basis n) μ P
    (GivenChronologicalCreation.orderedIntegral D basis n) (WhiteSpatialPriorRows.sections μ w)
  filter_upwards [hs] with y hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun ω ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod P) ↦ f (y,ω)) he)) hs
/-- Inside the horizon the original heat lift has its exact original chaos coefficient. -/
theorem sample_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x y₀ : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    ∀ᵐ s : ℝ≥0 ∂Time, ∀ hs : 0 < (s : ℝ), (s : ℝ) < t →
      ∀ᵐ y ∂μ,
        SampleL2Sections.equivalence Time P μ
          (GivenChronologicalCreation.lift D basis n (J n t ht x y₀)).val (s,y) =
          (β * p (t-(s:ℝ)) x y) • I n (s:ℝ) hs y y₀ := by
  have : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let h := J n t ht x y₀
  have hSample := SampleL2TimeSections.of_time_sections Time P μ
    (GivenChronologicalCreation.lift D basis n h).val
    (fun s ↦ GivenChronologicalRows.coefficient D basis n
      (GivenChronologicalRows.row D basis n h s))
    (GivenRandomizeSections.lift_sections D basis n h)
  have hInside := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae
    (FundamentalWhiteRestartPrior.coefficient_inside μ p heat β r dw c C hc hC hr hr1 hu D basis n t ht x y₀)
  filter_upwards [hSample,hInside] with s hSample hInside hs hst
  let w := GivenChronologicalRows.row D basis n h s
  have hcs := coefficient_sample_sections μ D basis n w
  filter_upwards [hSample,hcs,hInside hs hst] with y hSample hcs hInside
  have hVec := (congrArg (fun q : ℝ≥0 ↦ GivenChronologicalCreation.orderedIntegral D basis n
      (WhiteSpatialPriorRows.sections μ (GivenChronologicalRows.row D basis n h q) y))
    (show (s : ℝ).toNNReal = s from Real.toNNReal_coe)).symm.trans hInside
  apply Lp.ext
  filter_upwards [hSample,hcs] with ω hSample hcs
  exact hSample.trans (hcs.trans (congrArg (fun v : Lp ℝ 2 P ↦ v ω) hVec))

end BCCK.FundamentalWhiteRestartSamples
