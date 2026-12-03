module

public import PAM.PicardLiteralCreation

/-!
# Graph majorants for the concrete literal last-time rows

These estimates use the graph Markov weights and finite covariance diagonal.
They are convergence bounds on fixed horizons, separate from the generic
Hilbert/Fubini construction and from the manuscript's sharp chaos estimates.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
namespace PAM.PicardLiteralRowBounds

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A uniform spatial bound for completed literal prefixes on a fixed time horizon. -/
theorem norm_completed_le (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T r : ℝ≥0) (hr : r ≤ T) (y : V) :
    ‖PicardLiteralChronological.completed G N β L hL hd f n r y‖ ≤
      PicardLiteralSum.coefficient G β L f n T * ‖PicardLiteralSum.cubeIndicator n T‖ := by
  rw [← (OrderedWienerCompletion.tensor G N n).norm_map,
    PicardLiteralChronological.tensor_completed, PicardLiteralTensor.norm_ordered]
  apply (norm_tsum_le_tsum_norm
    (PicardLiteralSum.summable_norm_coordinateKernel G N β L hL hd f n r y)).trans
  calc
    _ ≤ ∑' z : Fin n → V, (PicardLiteralSum.coefficient G β L f n T *
        PicardLiteralBounds.weight G T n z y) * ‖PicardLiteralSum.cubeIndicator n T‖ :=
      Summable.tsum_le_tsum
        (fun z ↦ PicardLiteralContinuity.norm_coordinateKernel_le_on_horizon
          G N β L hL hd f n T r hr y z)
        (PicardLiteralSum.summable_norm_coordinateKernel G N β L hL hd f n r y)
        (((PicardLiteralBounds.summable_weight G T n y).1.mul_left _).mul_right _)
    _ = _ := by
      rw [tsum_mul_right, tsum_mul_left, (PicardLiteralBounds.summable_weight G T n y).2,
        mul_one]

/-- A physical coordinate tensor has exactly the product norm of its two factors. -/
theorem norm_tensorVector (n : ℕ) (y : V) (h : OrderedWienerCompletion.Domain G N n) :
    ‖OrderedWienerCausal.tensorVector G N n y h‖ =
      ‖CoordinateNoiseIntegral.vector G N y‖ * ‖h‖ := by
  change ‖((CoordinateNoiseIntegral.vector G N y ⊗ₜ[ℝ]
      OrderedWienerCompletion.hilbertEquiv G N n h : _ ⊗[ℝ] _) :
        OrderedWienerRows.Value G N n)‖ = _
  rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul,
    (OrderedWienerCompletion.hilbertEquiv G N n).norm_map]

/-- A unit time-interval indicator for the row norm comparison. -/
def timeIndicator (T : ℝ≥0) : Lp ℝ 2 HilbertStepEnergy.timeMeasure :=
  indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := T))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) 1

/-- The row bound's nonnegative fixed-horizon coefficient. -/
def coefficient (β L : ℝ) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) : ℝ :=
  |β| * Real.exp T * Real.sqrt L *
    (PicardLiteralSum.coefficient G β L f n T * ‖PicardLiteralSum.cubeIndicator n T‖)

/-- Absolute row convergence follows from the original static graph heat row. -/
theorem norm_heatRow_le (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x y : V) :
    ‖PicardLiteralCreation.heatRow G N β L hL hd f n T x y‖ ≤
      (coefficient G β L f n T * G.heatTransitionKernel T x y) * ‖timeIndicator T‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [OrderedWienerCausal.continuousRow_ae_eq G N n T y
      (fun r ↦ (β * G.heatTransitionKernel ((T : ℝ) - r) x y) •
        PicardLiteralChronological.completed G N β L hL hd f n r y)
      ((PicardLiteralCreation.continuous_heatWeight G β T x y).smul
        (PicardLiteralCreation.continuous_completed G N β L hL hd f n y)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := measurableSet_Ioc (a := 0) (b := T))
      (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (c := (1 : ℝ))] with r hr hi
  change PicardLiteralCreation.heatRow G N β L hL hd f n T x y r = _ at hr
  change timeIndicator T r = _ at hi
  rw [hr, hi]
  by_cases hrt : r ∈ Ioc 0 T
  · have hπ : 0 ≤ G.heatTransitionKernel ((T : ℝ) - r) x y :=
      G.heatTransitionKernel_nonneg _
        (sub_nonneg.mpr (show (r : ℝ) ≤ T from hrt.2)) x y
    rw [indicator_of_mem hrt, indicator_of_mem hrt, norm_one, mul_one,
      norm_tensorVector, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hπ]
    have hv : ‖CoordinateNoiseIntegral.vector G N y‖ ≤ Real.sqrt L := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [CoordinateNoiseIntegral.norm_vector_sq, Real.sq_sqrt hL]
      exact hd y
    calc
      _ ≤ Real.sqrt L * ((|β| * (Real.exp T * G.heatTransitionKernel T x y)) *
          (PicardLiteralSum.coefficient G β L f n T *
            ‖PicardLiteralSum.cubeIndicator n T‖)) := by
        gcongr
        · exact mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le
            (G.heatTransitionKernel_nonneg T T.coe_nonneg x y))
        · exact PicardLiteralBounds.transition_le_static G T _
            (sub_nonneg.mpr hrt.2) (sub_le_self _ r.coe_nonneg) x y
        · exact norm_completed_le G N β L hL hd f n T r hrt.2 y
      _ = _ := by unfold coefficient; ring
  · simp only [indicator_of_notMem hrt, norm_zero, mul_zero, le_refl]

/-- The concrete deterministic heat components are absolutely summable. -/
theorem summable_norm_heatComponent (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (T : ℝ≥0) (x : V) :
    Summable (fun y ↦ ‖PicardLiteralCreation.heatComponent G N β L hL hd f n T x y‖) := by
  have he (y : V) : ‖PicardLiteralCreation.heatComponent G N β L hL hd f n T x y‖ =
      ‖PicardLiteralCreation.heatRow G N β L hL hd f n T x y‖ := by
    rw [← PicardLiteralCreation.realize_heatComponent,
      (OrderedWienerRows.realize G N n).norm_map]
  simp_rw [he]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_heatRow_le G N β L hL hd f n T x)
    (((G.summable_heatKernel_mass T T.coe_nonneg x).mul_left _).mul_right _)

end PAM.PicardLiteralRowBounds
