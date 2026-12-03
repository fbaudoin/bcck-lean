module
public import BCCK.SupportedLpSeries
public import BCCK.FundamentalWindowSupport
public import BCCK.FundamentalColoredSum
public import BCCK.ShiftedWienerSupport
/-! # Actual colored endpoint coefficients in their original interval sigma spaces

Strict temporal sections of the original Riesz covariance kernel give genuine
supported symmetric preimages. Original Wiener integration therefore places
each coefficient, and its convergent complete series, in the same original
supported-noise L² subspace. Later coefficients use the actual isometric time
shift on the given noise; neither the probability space nor its law is replaced.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSupportedEndpointTerms
open PAM.OrderedWienerTensor
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "Base" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD ub
local notation "J" => TemporalExtension.shift (H := Base)
local notation "I" => fun d ↦ FundamentalColoredWiener.term μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu d basis
local notation "Val" => fun d ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu d basis

/-- The original zero-start coefficient belongs to its strict-window sigma subspace. -/
theorem initial_mem (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    I D n t ht x y ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P := by
  obtain ⟨g,hg⟩ := TemporalWindowTensor.exists_symmetric Base (Ioo 0 t) measurableSet_Ioo n
    (K n t ht x y) (FundamentalWindowSupport.colored_sections p β μ heat r C hC.le ub
      γ hγ h2γr hD n t ht x y)
  have h := SupportedWienerSigma.integral_supported_mem D basis (Ioo 0 t) n g
  have he := congrArg (HilbertWienerTransport.integral D basis n) hg
  exact (congrArg (fun q : Lp ℝ 2 P ↦ q ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P)
    he).mp h

/-- The genuine shifted coefficient belongs to the original late-interval sigma subspace. -/
theorem shifted_mem (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    I (IsonormalTimeTransport.data D (J a ha)) n t ht x y ∈
      lpMeas ℝ ℝ (D.supportedSigma (Ioo a (a+t))) 2 P :=
  ShiftedWienerSupport.shifted_mem D basis a ha t n (K n t ht x y)
    (FundamentalWindowSupport.colored_sections p β μ heat r C hC.le ub
      γ hγ h2γr hD n t ht x y)

include hdw hl in
/-- The complete earlier endpoint series retains the original strict support sigma algebra. -/
theorem value_initial_mem (t : ℝ) (ht : 0 < t) (x y : X) :
    Val D t ht x y ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P := by
  have h := ShiftedWienerSupport.sum_mem D 0 t (fun n ↦ I D n t ht x y) (Val D t ht x y)
    (fun n ↦ by simpa only [zero_add] using
      initial_mem μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis n t ht x y)
    (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis t ht x y)
  simpa only [zero_add] using h

include hdw hl in
/-- The complete shifted endpoint series retains its actual original interval sigma algebra. -/
theorem value_shifted_mem (a : ℝ) (ha : 0 ≤ a) (t : ℝ) (ht : 0 < t) (x y : X) :
    Val (IsonormalTimeTransport.data D (J a ha)) t ht x y ∈
      lpMeas ℝ ℝ (D.supportedSigma (Ioo a (a+t))) 2 P := by
  let d := IsonormalTimeTransport.data D (J a ha)
  exact ShiftedWienerSupport.sum_mem D a t (fun n ↦ I d n t ht x y) (Val d t ht x y)
    (fun n ↦ shifted_mem μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
      a ha n t ht x y)
    (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu d basis t ht x y)
end BCCK.ColoredSupportedEndpointTerms
