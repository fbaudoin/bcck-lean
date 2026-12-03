module

public import PAM.OrderedWienerFirst
public import PAM.PicardConstruction
public import PAM.StochasticConvolutionFubini

/-!
# The first Picard term as an actual deterministic Wiener integral

The deterministic kernel is the literal first heat kernel with original full
masses. Its spatial sum converges in the deterministic covariance L² space,
including all covariance-null identifications.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PicardFirstWiener

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The literal deterministic first-order heat kernel at one physical coordinate. -/
def componentValue (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    ℝ≥0 → SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) :=
  (Ioc 0 t).indicator (fun s ↦
    (β * G.heatTransitionKernel ((t : ℝ) - s) x y *
      (G.boundedHeatOperator s f y).re) • CoordinateNoiseIntegral.vector G N y)

omit [μ.IsComplete] in
/-- The deterministic kernel is strongly measurable without spatial separability. -/
theorem stronglyMeasurable_componentValue (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    StronglyMeasurable (componentValue G N β f t x y) := by
  apply StronglyMeasurable.indicator _ measurableSet_Ioc
  apply Continuous.stronglyMeasurable
  have hc : Continuous (fun s : ℝ≥0 ↦ β * G.heatTransitionKernel ((t : ℝ) - s) x y *
      (G.boundedHeatOperator s f y).re) := by
    apply Continuous.mul
    · exact continuous_const.mul ((G.continuous_heatTransitionKernel x y).comp
        (continuous_const.sub NNReal.continuous_coe))
    · exact Complex.continuous_re.comp
        ((lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ y).continuous.comp
          (G.continuous_boundedHeatOperator_apply f))
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (CoordinateNoiseIntegral.vector G N y)).continuous.comp hc

/-- The previously constructed predictable cutoff has exactly this deterministic kernel. -/
theorem heatCutoff_ae_eq_componentValue (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    (StochasticConvolutionFubini.heatCutoff G N (MildSolution.heatField G N f) β t x y).val
      =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
        (fun p ↦ componentValue G N β f t x y p.1) := by
  apply (StochasticConvolutionFubini.heatCutoff_ae_eq G N
    (MildSolution.heatField G N f) β t x y).trans
  apply Filter.Eventually.of_forall
  intro p
  simp only [componentValue, MildSolution.heatField]
  by_cases h : p.1 ∈ Ioc 0 t <;> simp [h]

/-- The original stochastic cutoff proves genuine deterministic L² kernel membership. -/
theorem memLp_componentValue (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    MemLp (componentValue G N β f t x y) 2 HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  have hp : MemLp ((componentValue G N β f t x y) ∘ Prod.fst) 2
      (HilbertStepEnergy.timeMeasure.prod μ) :=
    (Lp.memLp (StochasticConvolutionFubini.heatCutoff G N
      (MildSolution.heatField G N f) β t x y).val).ae_eq
        (heatCutoff_ae_eq_componentValue G N β f t x y)
  have hm : MeasurePreserving (Prod.fst : ℝ≥0 × Ω → ℝ≥0)
      (HilbertStepEnergy.timeMeasure.prod μ) HilbertStepEnergy.timeMeasure :=
    measurePreserving_fst
  have hs : AEStronglyMeasurable (componentValue G N β f t x y)
      HilbertStepEnergy.timeMeasure :=
    (stronglyMeasurable_componentValue G N β f t x y).aestronglyMeasurable
  have hmap := (memLp_map_measure_iff (hm.map_eq.symm ▸ hs) hm.aemeasurable).mpr hp
  exact hm.map_eq ▸ hmap

/-- One physical first-order kernel as an actual deterministic covariance L² class. -/
def componentKernel (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    OrderedWienerFirst.Domain G N :=
  (memLp_componentValue G N β f t x y).toLp (componentValue G N β f t x y)

/-- Deterministic embedding agrees in the original predictable covariance-null domain. -/
theorem lift_componentKernel (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    OrderedWienerFirst.lift G N (componentKernel G N β f t x y) =
      StochasticConvolutionFubini.heatCutoff G N (MildSolution.heatField G N f) β t x y := by
  have := N.gaussian.isProbabilityMeasure
  apply Subtype.ext
  apply Lp.ext
  have hk := (measurePreserving_fst (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
    ((memLp_componentValue G N β f t x y).coeFn_toLp)
  filter_upwards [OrderedWienerFirst.lift_ae_eq G N (componentKernel G N β f t x y),
    heatCutoff_ae_eq_componentValue G N β f t x y, hk] with p hl hh hk
  exact hl.trans (hk.trans hh.symm)

/-- Integrating the genuine first kernel is the already constructed physical component. -/
theorem integral_componentKernel (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x y : V) :
    OrderedWienerFirst.integral G N (componentKernel G N β f t x y) =
      (MildSolution.heatField G N f).component G β t x y := by
  change FullPredictableIntegral.integral G N
    (OrderedWienerFirst.lift G N (componentKernel G N β f t x y)) = _
  rw [lift_componentKernel]
  rfl

/-- The literal physical first kernels are unconditionally norm summable in the
full deterministic covariance Hilbert space. -/
theorem summable_norm_componentKernel (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (t : ℝ≥0) (x : V) :
    Summable (fun y ↦ ‖componentKernel G N β f t x y‖) := by
  have hs := BoundedStochasticConvolution.summable_norm_component G N
    (MildSolution.heatField G N f) β t x L hL hd
  simpa only [← integral_componentKernel G N β f t x,
    (OrderedWienerFirst.integral G N).norm_map] using hs

/-- The first symmetric kernel (`1! = 1`) is the unconditional spatial sum of
its original physical coordinate kernels. -/
def kernel (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x : V) : OrderedWienerFirst.Domain G N :=
  ∑' y, componentKernel G N β f t x y

/-- Convergence of the literal first deterministic kernel is proved, not postulated. -/
theorem hasSum_componentKernel (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (t : ℝ≥0) (x : V) :
    HasSum (componentKernel G N β f t x) (kernel G N β f t x) :=
  (summable_norm_componentKernel G N β L hL hd f t x).of_norm.hasSum

/-- The actual constructed first Picard term is the normalized first Wiener integral
of the genuine deterministic heat kernel. -/
theorem integral_kernel (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (t : ℝ≥0) (x : V) :
    OrderedWienerFirst.integral G N (kernel G N β f t x) =
      (PicardConstruction.term G N β L hL hd f 1).sectionLp t x := by
  have hs := (OrderedWienerFirst.integral G N).toContinuousLinearMap.hasSum
    (hasSum_componentKernel G N β L hL hd f t x)
  change HasSum (fun y ↦ OrderedWienerFirst.integral G N (componentKernel G N β f t x y))
    (OrderedWienerFirst.integral G N (kernel G N β f t x)) at hs
  simp only [integral_componentKernel] at hs
  rw [PicardConstruction.term, PicardConstruction.convolutionField_sectionLp]
  exact hs.unique (BoundedStochasticConvolution.hasSum_component G N
    (MildSolution.heatField G N f) β t x L hL hd)

end PAM.PicardFirstWiener
