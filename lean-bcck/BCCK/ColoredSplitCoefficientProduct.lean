module
public import BCCK.ColoredSplitSupportedSeries
public import BCCK.ColoredSplitCoefficientIntegral
public import BCCK.IndependentLpSubspaces
/-! # Actual products of original colored split coefficients

Disjoint original time supports derive independence on the same sample law.
The product of the genuine early and later sigma-measurable L² classes is
identified with the original packed Wiener coefficient. Genuine spatial
integration and finite antidiagonal grouping therefore retain the original
source coefficient, including both zero degrees and arbitrary signed coupling.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSplitCoefficientProduct
open PAM.OrderedWienerTensor

/-- Original strict early and late interval sigma algebras are genuinely independent. -/
theorem independent {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P) (a T : ℝ) :
    Indep (D.supportedSigma (Ioo 0 a)) (D.supportedSigma (Ioo a (a+(T-a)))) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact OriginalIntervalIndependence.independent_supportedSigma D
    measurableSet_Ioo measurableSet_Ioo
    (disjoint_left.mpr (fun _ h1 h2 ↦ (not_lt_of_gt h1.2) h2.1))

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (SobolevCompletion.Hilbert
    (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (SobolevCompletion.Hilbert
      (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable)))))
  (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X)
local notation "Base" => SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))
local notation "TN" => TemporalNoise.Space Base
local notation "A" => Ioo 0 a
local notation "B" => Ioo a (a+(T-a))
local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Block" => ColoredBlockIntegrability.block μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu
local notation "E" => ColoredSplitSupportedSeries.early μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu D basis a ha y
local notation "L" => ColoredSplitSupportedSeries.late μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu D basis a T ha haT x
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Cut" => ColoredSplitCut.cut μ p heat β γ r C hγ h2γr hC.le hD hU
local notation "Kern" => ColoredEndpointBlock.kernel μ p heat β γ r C hγ h2γr hC.le hD hU
local notation "Prod" => IndependentLpSubspaces.product P (D.supportedSigma A)
  (D.supportedSigma B) (independent D a T)

omit [BorelSpace X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency.types true in
/-- The actual independent product class is the original packed split coefficient. -/
theorem coefficient (n m : ℕ) (z : X) :
    Prod (E n z) (L m z) =
      I (n+m) (HilbertSymmetrization.projection TN (n+m) (Block n m a T ha haT x y z)) := by
  have hi := ColoredEndpointBlock.integral_ae μ p heat β γ r C hγ h2γr hC.le hD hU
    D basis n m a T ha haT x y z
  have hv := ColoredSplitBlockIntegral.vector_blockTest μ p heat β r dw c C hc hC
    γ hγ h2γr hD hu n m a T ha haT x y z
  have he := congrArg (fun v ↦ I (n+m) (HilbertSymmetrization.projection TN (n+m) v)) hv
  apply Lp.ext
  have hp := IndependentLpSubspaces.product_ae P (D.supportedSigma A)
    (D.supportedSigma B) (independent D a T) (E n z) (L m z)
  filter_upwards [hp,hi] with ω hω hI
  have hval := congrArg (fun f : Lp ℝ 2 P ↦ f ω) he
  dsimp only [ColoredSplitSupportedSeries.early,ColoredSplitSupportedSeries.late,
    FundamentalColoredWiener.term,RieszSobolev.Sobolev,RieszSobolev.transform] at hω
  dsimp only [ColoredEndpointBlock.kernel] at hI
  dsimp only [ColoredEndpointBlock.blockTest] at hval
  simp (config := {instances := true}) only [RieszSobolev.Sobolev,RieszSobolev.transform] at hω
  simp (config := {instances := true}) only [ColoredSplitSupportedSeries.early,
    ColoredSplitSupportedSeries.late,FundamentalColoredWiener.term,
    RieszSobolev.Sobolev,RieszSobolev.transform]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible exact hω.trans (hI.symm.trans hval)
include hdw hl in
/-- Genuine spatial integration of the actual original product gives the cut coefficient. -/
theorem integral_coefficient (n m : ℕ) :
    (∫ z, Prod (E n z) (L m z) ∂μ) =
      I (n+m) (HilbertSymmetrization.projection TN (n+m)
        (Cut a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1)))) := by
  calc
    _ = ∫ z, I (n+m) (HilbertSymmetrization.projection TN (n+m)
        (Block n m a T ha haT x y z)) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun z ↦ coefficient μ p heat β r dw c C hc hC γ hγ h2γr hD hu
          D basis a T ha haT x y n m z)
    _ = _ := ColoredSplitCoefficientIntegral.integral_coefficient μ p heat β r dw c C
      hdw hc hC γ hγ h2γr hD hl hu D basis n m a T ha haT x y

include hdw hl in
/-- All products in each finite degree antidiagonal give the original endpoint coefficient. -/
theorem antidiagonal (N : ℕ) :
    (∑ k ∈ HasAntidiagonal.antidiagonal N, ∫ z, Prod (E k.1 z) (L k.2 z) ∂μ) =
      I N (Kern N T (ha.trans haT) x y) := by
  have hs : (∑ k ∈ HasAntidiagonal.antidiagonal N, ∫ z, Prod (E k.1 z) (L k.2 z) ∂μ) =
      ∑ k ∈ HasAntidiagonal.antidiagonal N,
        ∫ z, I (k.1+k.2) (HilbertSymmetrization.projection TN (k.1+k.2)
          (Block k.1 k.2 a T ha haT x y z)) ∂μ := by
    apply Finset.sum_congr rfl
    intro k hk
    apply integral_congr_ae
    exact Filter.Eventually.of_forall
      (fun z ↦ coefficient μ p heat β r dw c C hc hC γ hγ h2γr hD hu
        D basis a T ha haT x y k.1 k.2 z)
  exact hs.trans (ColoredSplitCoefficientIntegral.antidiagonal μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis N a T ha haT x y)
end BCCK.ColoredSplitCoefficientProduct
