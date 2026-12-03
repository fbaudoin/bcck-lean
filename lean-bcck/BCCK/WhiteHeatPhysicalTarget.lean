module
public import BCCK.WhiteScalarProduct
public import BCCK.WhiteChaosConvolution
/-! # Actual sample coefficients of the original constructed-field heat target

The SAME constructed white chaos field gives a genuine original physical heat
integrand and a predictable class derived from scalar adaptation. Its actual
sample-L² sections equal the original heat factor times the original chaos sum
inside the strict terminal interval, and zero outside. The target integral is
the SAME original finite scalar convolution process. No physical creation-series
identity or mild equation is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatPhysicalTarget
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))



local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "F" => WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "U" => WhiteChaosConvolution.coefficient μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "Φ" => (fun (t : ℝ) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p t x) U)
local notation "hM" => WhiteChaosConvolution.local_membership μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "hJ" => WhiteChaosConvolution.measurable_scalar μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "hA" => WhiteChaosConvolution.adapted_scalar μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis

/-- The genuine original predictable class of the actual unscaled heat-times-field coefficient. -/
def target (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) : GivenChronologicalCreation.Target D := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact WhiteScalarProduct.target μ P T (Φ T x) (hM T hT x) D basis (hJ T x) (hA T x)

/-- The SAME original physical heat coefficient as actual sample-L² parameter sections. -/
def sample (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Lp (Lp ℝ 2 P) 2 (PAM.HilbertStepEnergy.timeMeasure.prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact WhiteScalarProduct.sample μ P T (Φ T x) (hM T hT x)

/-- Inside the original horizon the actual sample class is heat times the SAME source chaos sum. -/
theorem sample_inside (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
      ∀ hs : 0 < (q.1 : ℝ), ∀ _ : (q.1 : ℝ) < (T : ℝ),
        sample μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x q =
          p ((T : ℝ) - (q.1 : ℝ)) x q.2 • V (q.1 : ℝ) hs q.2 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hsec := WhiteScalarProduct.sample_sections μ P T (Φ T x) (hM T hT x)
  filter_upwards [hsec] with q hq hs hst
  apply Lp.ext
  have hf := WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis (q.1 : ℝ) hs q.2
  filter_upwards [hq,hf,Lp.coeFn_smul (p ((T : ℝ) - (q.1 : ℝ)) x q.2)
    (V (q.1 : ℝ) hs q.2)] with ω hq hf hm
  have hq' : sample μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x q ω =
      p ((T : ℝ) - (q.1 : ℝ)) x q.2 * F (((q.1 : ℝ),q.2),ω) := by
    simpa only [sample, WhiteScalarProduct.physical, WhiteScalarProduct.cutoff,
      WhiteScalarProduct.timeMap,
      RandomCovarianceEnergy.temporalWeighted, AdditiveHeatConvolution.kernel,
      ite_eq_left hst.le, ite_eq_left (show (q.1 : ℝ) ∈ Ioo (0 : ℝ) T from ⟨hs,hst⟩),
      WhiteChaosConvolution.coefficient] using hq
  change F (((q.1 : ℝ),q.2),ω) = V (q.1 : ℝ) hs q.2 ω at hf
  simp only [Pi.smul_apply, smul_eq_mul] at hm
  exact hq'.trans ((congrArg (fun a : ℝ ↦ p ((T : ℝ) - (q.1 : ℝ)) x q.2 * a) hf).trans hm.symm)

/-- The actual physical heat target has zero sample class outside the strict original interval. -/
theorem sample_outside (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
      (q.1 : ℝ) ∉ Ioo (0 : ℝ) T →
        sample μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x q = 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hsec := WhiteScalarProduct.sample_sections μ P T (Φ T x) (hM T hT x)
  filter_upwards [hsec] with q hq hout
  apply Lp.ext
  filter_upwards [hq,Lp.coeFn_zero ℝ 2 P] with ω hq hz
  have hq' : sample μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x q ω = 0 := by
    simpa only [sample, WhiteScalarProduct.physical, WhiteScalarProduct.cutoff,
      WhiteScalarProduct.timeMap, RandomCovarianceEnergy.temporalWeighted,
      AdditiveHeatConvolution.kernel, ite_eq_right hout, zero_mul, ite_self] using hq
  exact hq'.trans hz.symm

/-- Canonical sample reassociation retains the SAME actual original predictable target. -/
theorem sample_eq_target (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ
      (target μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x).val =
        sample μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  simpa only [target,sample,WhiteScalarProduct.sample] using
    congrArg (SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ)
      (WhiteScalarProduct.target_spatial μ P T (Φ T x) (hM T hT x) D basis (hJ T x) (hA T x))

/-- This SAME target integrates to the ACTUAL original constructed-field scalar convolution. -/
theorem integral_target_ae (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    GivenChronologicalCreation.integral D basis
      (target μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x) =ᵐ[P]
        WhiteChaosConvolution.process μ p hp hn hmass hsym hCK r C hu hr hC
          β u₀ h₀ hb D basis T hT x T := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact WhiteScalarProduct.integral_ae μ P T (Φ T x) (hM T hT x) D basis (hJ T x) (hA T x)

end BCCK.WhiteHeatPhysicalTarget
