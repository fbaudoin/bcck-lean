module

public import PAM.PicardLiteralRowRecursion
public import PAM.PicardConstruction
public import PAM.StochasticConvolutionFubini

/-!
# Identification of every literal heat kernel with the actual Picard term

Deterministic last-slot Fubini and unconditional convergence precede the
stochastic exchange. The induction uses the original predictable heat cutoff,
not a stochastic preimage definition of a literal kernel.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
namespace PAM.PicardLiteralIdentification

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Randomizing the concrete deterministic heat row yields the original heat
cutoff whenever the earlier completed kernels have already been identified. -/
theorem product_heatRow (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (u : MildSolution.Field N)
    (hu : ∀ r y, OrderedWienerCompletion.integral G N n
      (PicardLiteralChronological.completed G N β L hL hd f n r y) = u.sectionLp r y)
    (T : ℝ≥0) (x y : V) :
    OrderedWienerCoefficient.product G N n
        (PicardLiteralCreation.heatRow G N β L hL hd f n T x y) =
      (StochasticConvolutionFubini.heatCutoff G N u β T x y).val := by
  have := N.gaussian.isProbabilityMeasure
  apply L2Fubini.uncurry_eq_of_sections
  have hf := Measure.ae_ae_of_ae_prod
    (StochasticConvolutionFubini.heatCutoff_ae_eq G N u β T x y)
  filter_upwards [TensorCompletion.mapLp_ae_eq HilbertStepEnergy.timeMeasure
      (OrderedWienerCoefficient.realize G N n)
      (PicardLiteralCreation.heatRow G N β L hL hd f n T x y),
    OrderedWienerCausal.continuousRow_ae_eq G N n T y
      (fun r ↦ (β * G.heatTransitionKernel ((T : ℝ) - r) x y) •
        PicardLiteralChronological.completed G N β L hL hd f n r y)
      ((PicardLiteralCreation.continuous_heatWeight G β T x y).smul
        (PicardLiteralCreation.continuous_completed G N β L hL hd f n y)), hf]
    with r hr hh hf
  change PicardLiteralCreation.heatRow G N β L hL hd f n T x y r = _ at hh
  change ((TensorCompletion.mapLp HilbertStepEnergy.timeMeasure
    (OrderedWienerCoefficient.realize G N n)
    (PicardLiteralCreation.heatRow G N β L hL hd f n T x y)) r :
      Ω → PicardLiteralSpatial.Spatial G N) =ᵐ[μ] _
  rw [hr, hh]
  by_cases hrt : r ∈ Ioc 0 T
  · rw [indicator_of_mem hrt, map_smul, map_smul]
    filter_upwards [Lp.coeFn_smul (β * G.heatTransitionKernel ((T : ℝ) - r) x y)
        (OrderedWienerCoefficient.realize G N n (OrderedWienerCausal.tensorVector G N n y
          (PicardLiteralChronological.completed G N β L hL hd f n r y))),
      OrderedWienerCoefficient.realize_tmul_ae_eq G N n
        (CoordinateNoiseIntegral.vector G N y)
        (OrderedWienerCompletion.hilbertEquiv G N n
          (PicardLiteralChronological.completed G N β L hL hd f n r y)),
      u.sectionLp_ae_eq r y, hf] with ω hs hv hu' hf
    change OrderedWienerCoefficient.realize G N n
      (OrderedWienerCausal.tensorVector G N n y
        (PicardLiteralChronological.completed G N β L hL hd f n r y)) ω = _ at hv
    rw [OrderedWienerCompletion.hilbertIntegral_equiv, hu] at hv
    simp only [Pi.smul_apply] at hs
    rw [hs, hv, hu', smul_smul]
    rw [indicator_of_mem (show (r, ω) ∈ Ioc 0 T ×ˢ univ from ⟨hrt, mem_univ _⟩)] at hf
    exact hf.symm
  · rw [indicator_of_notMem hrt, map_zero]
    filter_upwards [Lp.coeFn_zero (E := PicardLiteralSpatial.Spatial G N)
      (p := (2 : ℝ≥0∞)) (μ := μ), hf] with ω hz hf
    rw [indicator_of_notMem
      (show (r, ω) ∉ Ioc 0 T ×ˢ univ from fun h ↦ hrt h.1)] at hf
    exact hz.trans hf.symm

/-- The original Itô integral of one deterministic heat component equals the
actual physical convolution component of the already identified earlier field. -/
theorem integral_heatComponent (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (u : MildSolution.Field N)
    (hu : ∀ r y, OrderedWienerCompletion.integral G N n
      (PicardLiteralChronological.completed G N β L hL hd f n r y) = u.sectionLp r y)
    (T : ℝ≥0) (x y : V) :
    OrderedWienerCompletion.integral G N (n + 1)
        (PicardLiteralCreation.heatComponent G N β L hL hd f n T x y) = u.component G β T x y := by
  rw [← OrderedWienerCreation.integral_lift, ← StochasticConvolutionFubini.integral_heatCutoff]
  congr 1
  apply Subtype.ext
  rw [← OrderedWienerCausalCompatibility.product_realize,
    PicardLiteralCreation.realize_heatComponent]
  exact product_heatRow G N β L hL hd f n u hu T x y

/-- The literal scalar kernel integrates to the actual zeroth Picard heat field. -/
theorem integral_completed_zero (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (T : ℝ≥0) (x : V) :
    OrderedWienerCompletion.integral G N 0
        (PicardLiteralChronological.completed G N β L hL hd f 0 T x) =
      (MildSolution.heatField G N f).sectionLp T x := by
  have he : PicardLiteralChronological.completed G N β L hL hd f 0 T x =
      OrderedWienerCausal.zeroKernel G N x (G.boundedHeatOperator T f x).re := by
    apply (OrderedWienerCompletion.tensor G N 0).injective
    rw [PicardLiteralChronological.tensor_completed, PicardLiteralChronological.ordered_zero,
      PicardLiteralChronological.tensor_zeroKernel]
  rw [he, OrderedWienerCausal.integral_zeroKernel]
  apply Lp.ext
  exact (OrderedWienerFull.constant_ae_eq N _).trans
    ((MildSolution.heatField G N f).sectionLp_ae_eq T x).symm

/-- All orders of the independently constructed literal chronological kernel
integrate to the original constructed Picard terms. Order zero is included. -/
theorem integral_completed_eq_term (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    OrderedWienerCompletion.integral G N n
        (PicardLiteralChronological.completed G N β L hL hd f n T x) =
      (PicardConstruction.term G N β L hL hd f n).sectionLp T x := by
  induction n generalizing T x with
  | zero => exact integral_completed_zero G N β L hL hd f T x
  | succ n ih =>
    have hs := (OrderedWienerCompletion.integral G N (n + 1)).toContinuousLinearMap.hasSum
      (PicardLiteralRowRecursion.hasSum_heatComponent G N β L hL hd f n T x)
    change HasSum (fun y ↦ OrderedWienerCompletion.integral G N (n + 1)
      (PicardLiteralCreation.heatComponent G N β L hL hd f n T x y))
      (OrderedWienerCompletion.integral G N (n + 1)
        (PicardLiteralChronological.completed G N β L hL hd f (n + 1) T x)) at hs
    simp only [integral_heatComponent G N β L hL hd f n _ ih] at hs
    rw [PicardConstruction.term, PicardConstruction.convolutionField_sectionLp]
    exact hs.unique (BoundedStochasticConvolution.hasSum_component G N
      (PicardConstruction.term G N β L hL hd f n) β T x L hL hd)

/-- In the manuscript's symmetric convention the actual literal multiple
integral is the Picard term, with exactly the original single inverse factorial. -/
theorem integral_symmetric_eq_term (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n T x) =
      (PicardConstruction.term G N β L hL hd f n).sectionLp T x := by
  cases n with
  | zero =>
    have he : PicardLiteralTensor.symmetric G N β f 0 T x =
        OrderedWienerFull.scalarKernel (OrderedWienerFirst.Domain G N)
          (G.boundedHeatOperator T f x).re := by
      apply Subtype.ext
      change OrderedWienerTensor.average _ 0 (PicardLiteralTensor.ordered G N β f 0 T x) = _
      rw [PicardLiteralChronological.ordered_zero]
      exact OrderedWienerTensor.average_eq_self _ (OrderedWienerFull.scalarKernel _ _)
    rw [he, OrderedWienerFull.integral_scalarKernel]
    apply Lp.ext
    exact (OrderedWienerFull.constant_ae_eq N _).trans
      ((MildSolution.heatField G N f).sectionLp_ae_eq T x).symm
  | succ n =>
    rw [← PicardLiteralCreation.integral_completed_succ G N β L hL hd f n T x]
    exact integral_completed_eq_term G N β L hL hd f (n + 1) T x

end PAM.PicardLiteralIdentification
