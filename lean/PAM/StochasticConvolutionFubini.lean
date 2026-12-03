module

public import PAM.MildFieldOperations
public import PAM.BoundedStochasticConvolutionContinuity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner stochastic Fubini for the actual heat components

The stochastic map is the constructed isometry, on the original full-mass
covariance-null domain. Integrability of the moving heat cutoff is derived from
its proved stochastic L² continuity, before applying the Bochner exchange.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.StochasticConvolutionFubini

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual finite predictable spatial class for a heat component. -/
def heatCutoff (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    ElementaryPredictableLp.Target G N :=
  LocallyPredictableLp.horizon
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
    (u.heatIntegrand G β t x y)

/-- Integrating the finite predictable class is exactly the existing component. -/
theorem integral_heatCutoff (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    FullPredictableIntegral.integral G N (heatCutoff G N u β t x y) =
      u.component G β t x y := rfl

/-- The actual predictable cutoff retains the physical scalar coefficient and
coordinate vector, including covariance-null sites. -/
theorem heatCutoff_ae_eq (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    (heatCutoff G N u β t x y).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc 0 t ×ˢ univ).indicator
        (fun p : ℝ≥0 × Ω ↦
          (β * G.heatTransitionKernel ((t : ℝ) - p.1) x y * u.value p.1 y p.2) •
            CoordinateNoiseIntegral.vector G N y) :=
  (LocallyPredictableLp.horizon_ae_eq _ μ t _).trans
    ((u.heatIntegrand_ae_eq G β t x y).indicator)

/-- Continuity is in the actual predictable product-L² domain, with its moving
terminal heat parameter and horizon; no sample-path claim is made. -/
theorem continuous_heatCutoff (u : MildSolution.Field N) (β : ℝ) (x y : V) :
    Continuous (fun t : ℝ≥0 ↦ heatCutoff G N u β t x y) := by
  apply (FullPredictableIntegral.integral G N).isometry.isEmbedding.continuous_iff.mpr
  exact BoundedStochasticConvolution.continuous_component G N u β x y

/-- The moving heat cutoff is Bochner integrable on every finite time horizon. -/
theorem integrableOn_heatCutoff (u : MildSolution.Field N) (β : ℝ)
    (T : ℝ≥0) (x y : V) :
    IntegrableOn (fun t : ℝ≥0 ↦ heatCutoff G N u β t x y)
      (Ioc 0 T) HilbertStepEnergy.timeMeasure := by
  have : IsFiniteMeasureOnCompacts HilbertStepEnergy.timeMeasure :=
    IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  have h := (continuous_heatCutoff G N u β x y).continuousOn.integrableOn_Icc
    (μ := HilbertStepEnergy.timeMeasure) (a := 0) (b := T)
  exact h.mono_set Ioc_subset_Icc_self

/-- Actual stochastic Fubini for one heat component, with product-L² Bochner
integrability established independently of the exchange. -/
theorem integral_component (u : MildSolution.Field N) (β : ℝ)
    (T : ℝ≥0) (x y : V) :
    (∫ t in Ioc 0 T, u.component G β t x y ∂HilbertStepEnergy.timeMeasure) =
      FullPredictableIntegral.integral G N
        (∫ t in Ioc 0 T, heatCutoff G N u β t x y ∂HilbertStepEnergy.timeMeasure) := by
  exact (FullPredictableIntegral.integral G N).toContinuousLinearMap.integral_comp_comm
    (integrableOn_heatCutoff G N u β T x y)

/-- Original finite transition row minus identity, in the actual predictable
integrand domain. -/
def generatorCutoff (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    ElementaryPredictableLp.Target G N :=
  (∑ z ∈ G.neighbors x, G.transition x z • heatCutoff G N u β t z y) -
    heatCutoff G N u β t x y

/-- Finite-row stochastic integration uses exactly the physical normalized
transition and introduces no spatial limit exchange. -/
theorem integral_generatorCutoff (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    FullPredictableIntegral.integral G N (generatorCutoff G N u β t x y) =
      (∑ z ∈ G.neighbors x, G.transition x z • u.component G β t z y) -
        u.component G β t x y := by
  simp only [generatorCutoff, map_sub, map_sum, map_smul, integral_heatCutoff]

/-- The original finite-row generator cutoff is continuous in product L². -/
theorem continuous_generatorCutoff (u : MildSolution.Field N) (β : ℝ) (x y : V) :
    Continuous (fun t : ℝ≥0 ↦ generatorCutoff G N u β t x y) :=
  (continuous_finsetSum _ (fun z _ ↦
    (continuous_heatCutoff G N u β z y).const_smul (G.transition x z))).sub
      (continuous_heatCutoff G N u β x y)

/-- Genuine finite-horizon Bochner integrability of the original generator cutoff. -/
theorem integrableOn_generatorCutoff (u : MildSolution.Field N) (β : ℝ)
    (T : ℝ≥0) (x y : V) :
    IntegrableOn (fun t : ℝ≥0 ↦ generatorCutoff G N u β t x y)
      (Ioc 0 T) HilbertStepEnergy.timeMeasure := by
  have : IsFiniteMeasureOnCompacts HilbertStepEnergy.timeMeasure :=
    IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  exact ((continuous_generatorCutoff G N u β x y).continuousOn.integrableOn_Icc
    (μ := HilbertStepEnergy.timeMeasure) (a := 0) (b := T)).mono_set Ioc_subset_Icc_self

/-- Stochastic Fubini for the actual original generator row, before identifying
the time-integrated cutoff with the terminal heat cutoff minus its delta term. -/
theorem integral_generator_component (u : MildSolution.Field N) (β : ℝ)
    (T : ℝ≥0) (x y : V) :
    (∫ t in Ioc 0 T,
      (∑ z ∈ G.neighbors x, G.transition x z • u.component G β t z y) -
        u.component G β t x y ∂HilbertStepEnergy.timeMeasure) =
      FullPredictableIntegral.integral G N
        (∫ t in Ioc 0 T, generatorCutoff G N u β t x y
          ∂HilbertStepEnergy.timeMeasure) := by
  calc
    _ = ∫ t in Ioc 0 T, FullPredictableIntegral.integral G N
        (generatorCutoff G N u β t x y) ∂HilbertStepEnergy.timeMeasure := by
      simp only [integral_generatorCutoff]
    _ = _ := (FullPredictableIntegral.integral G N).toContinuousLinearMap.integral_comp_comm
      (integrableOn_generatorCutoff G N u β T x y)

/-- The finite generator cutoff has the actual physical derivative-kernel
representative, without extracting a vertex value from a Hilbert quotient. -/
theorem generatorCutoff_ae_eq (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    (generatorCutoff G N u β t x y).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc 0 t ×ˢ univ).indicator
        (fun p : ℝ≥0 × Ω ↦
          (β * (G.heatTransitionRow ((t : ℝ) - p.1) x y -
            G.heatTransitionKernel ((t : ℝ) - p.1) x y) * u.value p.1 y p.2) •
              CoordinateNoiseIntegral.vector G N y) := by
  let F := fun z ↦ G.transition x z • heatCutoff G N u β t z y
  have hsum := Lp.coeFn_finsetSum (G.neighbors x) (fun z ↦ (F z).val)
  have hsmul := (Filter.eventually_all_finset (G.neighbors x)).mpr
    (fun z _ ↦ Lp.coeFn_smul (G.transition x z) (heatCutoff G N u β t z y).val)
  have hrep := (Filter.eventually_all_finset (G.neighbors x)).mpr
    (fun z _ ↦ heatCutoff_ae_eq G N u β t z y)
  filter_upwards [hsum, hsmul, hrep, heatCutoff_ae_eq G N u β t x y,
    Lp.coeFn_sub (∑ z ∈ G.neighbors x, (F z).val)
      (heatCutoff G N u β t x y).val] with p hs hm hr hx hsub
  simp only [generatorCutoff, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
  simp only [F, Submodule.coe_smul] at hs hsub
  rw [hsub, Pi.sub_apply, hs, hx]
  simp only [Finset.sum_apply]
  have hpoint : ∀ z ∈ G.neighbors x,
      (G.transition x z • (heatCutoff G N u β t z y).val) p =
      G.transition x z • (Ioc 0 t ×ˢ (univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦
          (β * G.heatTransitionKernel ((t : ℝ) - p.1) z y * u.value p.1 y p.2) •
            CoordinateNoiseIntegral.vector G N y) p := by
    intro z hz
    rw [hm z hz, Pi.smul_apply, hr z hz]
  rw [Finset.sum_congr rfl hpoint]
  by_cases hp : p ∈ Ioc 0 t ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hp, smul_smul, LocallyFiniteGraph.WeightedGraph.heatTransitionRow]
    rw [← Finset.sum_smul, ← sub_smul]
    congr 1
    simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun z _ ↦ by ring)
  · simp [indicator_of_notMem hp]

end PAM.StochasticConvolutionFubini
