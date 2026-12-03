module

public import PAM.MildSolution
public import PAM.HeatKernelComparison
public import PAM.HeatKernelMass
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute spatial convergence of the actual stochastic heat components

The comparison with a fixed terminal heat row gives a summable majorant for
the L² norms. Thus convergence is over all finite vertex subsets, including
for signed covariance kernels and signed scalar fields.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Earlier heat rows are bounded by one fixed terminal row, with the original target mass. -/
theorem heatTransitionKernel_le (t s : ℝ≥0) (hs : s ≤ t) (x y : V) :
    G.heatTransitionKernel ((t : ℝ) - s) x y ≤
      Real.exp t * G.heatTransitionKernel t x y := by
  have hst : (s : ℝ) ≤ t := hs
  have ht : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have hc := mul_le_mul_of_nonneg_right
    (G.heatKernel_time_comparison ((t : ℝ) - s) t ht (by linarith [s.coe_nonneg]) x y)
    (G.mass_pos y).le
  have hc' : G.heatTransitionKernel ((t : ℝ) - s) x y ≤
      Real.exp ((t : ℝ) - ((t : ℝ) - s)) * G.heatTransitionKernel t x y := by
    simpa only [LocallyFiniteGraph.WeightedGraph.heatTransitionKernel,
      LocallyFiniteGraph.WeightedGraph.mass, mul_assoc] using hc
  calc
    _ ≤ Real.exp ((t : ℝ) - ((t : ℝ) - s)) * G.heatTransitionKernel t x y := hc'
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (G.heatTransitionKernel_nonneg t t.coe_nonneg x y)

/-- Exact scalar expected energy of one actual heat component, with time and expectation
exchanged only after product integrability has been established. -/
theorem norm_component_sq (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    ‖u.component G β t x y‖ ^ 2 = N.covariance y y *
      ∫ s in Ioc 0 t, (β * G.heatTransitionKernel ((t : ℝ) - s) x y) ^ 2 *
        (∫ ω, (u.value s y ω) ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  let k := SingleSiteStochasticIntegral.heatMultiplier G β t x y
  have hk := SingleSiteStochasticIntegral.stronglyPredictable_heatCoefficient G N
    (fun s ω ↦ u.value s y ω) (u.predictable y) β t x y
  have hl := SingleSiteStochasticIntegral.memLp_heatCoefficient G N
    (fun s ω ↦ u.value s y ω) (u.predictable y) (u.localL2 y) β t x y
  have hi := (LocallyPredictableLp.memLp_horizon_iff_integrableOn_norm_sq μ
    (fun p : ℝ≥0 × Ω ↦ k p.1 * u.value p.1 y p.2)
    ((hk.mono (PredictableHilbertLp.predictable_le _)).aestronglyMeasurable) t).mp
      (hl t)
  have hn := SingleSiteStochasticIntegral.norm_integral_sq G N
    (fun s ω ↦ k s * u.value s y ω) hk hl t y
  change ‖u.component G β t x y‖ ^ 2 = _
  calc
    _ = N.covariance y y * ∫ p in Ioc 0 t ×ˢ univ,
        ‖k p.1 * u.value p.1 y p.2‖ ^ 2
          ∂(HilbertStepEnergy.timeMeasure.prod μ) := hn
    _ = _ := by
      congr 1
      rw [setIntegral_prod _ hi]
      simp only [Measure.restrict_univ, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp_rw [integral_const_mul]
      simp only [k, SingleSiteStochasticIntegral.heatMultiplier, mul_pow]

/-- A nonnegative deterministic time majorant bounds the energy of each component.
The comparison constant is intentionally local to this convergence estimate. -/
theorem norm_component_sq_le (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V)
    (L : ℝ) (_hL : 0 ≤ L) (hdiag : N.covariance y y ≤ L)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖u.component G β t x y‖ ^ 2 ≤
      (L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
        ∂HilbertStepEnergy.timeMeasure) * G.heatTransitionKernel t x y ^ 2 := by
  have := N.gaussian.isProbabilityMeasure
  have hn : 0 ≤ N.covariance y y := by
    rw [← CoordinateNoiseIntegral.norm_vector_sq G N y]
    positivity
  have hi := (LocallyPredictableLp.memLp_horizon_iff_integrableOn_norm_sq μ
    (fun p : ℝ≥0 × Ω ↦
      SingleSiteStochasticIntegral.heatMultiplier G β t x y p.1 * u.value p.1 y p.2)
    (((SingleSiteStochasticIntegral.stronglyPredictable_heatCoefficient G N
      (fun s ω ↦ u.value s y ω) (u.predictable y) β t x y).mono
        (PredictableHilbertLp.predictable_le _)).aestronglyMeasurable) t).mp
    (SingleSiteStochasticIntegral.memLp_heatCoefficient G N
      (fun s ω ↦ u.value s y ω) (u.predictable y) (u.localL2 y) β t x y t)
  have hi' : IntegrableOn (fun s : ℝ≥0 ↦
      (β * G.heatTransitionKernel ((t : ℝ) - s) x y) ^ 2 *
        (∫ ω, (u.value s y ω) ^ 2 ∂μ)) (Ioc 0 t) HilbertStepEnergy.timeMeasure := by
    change Integrable _ _
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi
    simpa only [SingleSiteStochasticIntegral.heatMultiplier, norm_mul, mul_pow,
      Real.norm_eq_abs, sq_abs, integral_const_mul] using hi.integral_prod_left
  have hstep : (∫ s in Ioc 0 t,
      (β * G.heatTransitionKernel ((t : ℝ) - s) x y) ^ 2 *
        (∫ ω, (u.value s y ω) ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure) ≤
      (β ^ 2 * (Real.exp t * G.heatTransitionKernel t x y) ^ 2) *
        ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hi' (hBi.const_mul _) measurableSet_Ioc
    intro s hs
    have hp := G.heatTransitionKernel_nonneg ((t : ℝ) - s)
      (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs.2)) x y
    have hc := heatTransitionKernel_le G t s hs.2 x y
    have hsq : G.heatTransitionKernel ((t : ℝ) - s) x y ^ 2 ≤
        (Real.exp t * G.heatTransitionKernel t x y) ^ 2 :=
      pow_le_pow_left₀ hp hc 2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg β))
      (integral_nonneg (fun _ ↦ sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hbound s hs) (by positivity))
  rw [norm_component_sq]
  calc
    _ ≤ N.covariance y y * ((β ^ 2 *
        (Real.exp t * G.heatTransitionKernel t x y) ^ 2) *
          ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure) :=
      mul_le_mul_of_nonneg_left hstep hn
    _ ≤ L * ((β ^ 2 * (Real.exp t * G.heatTransitionKernel t x y) ^ 2) *
          ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure) :=
      mul_le_mul_of_nonneg_right hdiag (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioc hB))
    _ = _ := by ring

/-- A fixed heat row majorizes the L² norm of each actual component. -/
theorem norm_component_le (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : N.covariance y y ≤ L)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖u.component G β t x y‖ ≤
      Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
        ∂HilbertStepEnergy.timeMeasure) * G.heatTransitionKernel t x y := by
  have hA : 0 ≤ L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
      ∂HilbertStepEnergy.timeMeasure :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc hB)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x y))).mp
  rw [mul_pow, Real.sq_sqrt hA]
  exact norm_component_sq_le G N u β t x y L hL hdiag B hB hBi hbound

/-- Bounded covariance diagonal implies absolute spatial L² summability for every
field in the manuscript's finite-horizon moment class. -/
theorem summable_norm_component (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) :
    Summable (fun y ↦ ‖u.component G β t x y‖) := by
  have := N.gaussian.isProbabilityMeasure
  rcases u.momentBound t with ⟨M, hM, hbound⟩
  have hBi : IntegrableOn (fun _ : ℝ≥0 ↦ M) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := integrableOn_const (by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)
  apply ((G.summable_heatKernel_mass t t.coe_nonneg x).mul_left
    (Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, M
      ∂HilbertStepEnergy.timeMeasure))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro y
  exact norm_component_le G N u β t x y L hL (hdiag y) (fun _ ↦ M)
    (fun _ _ ↦ hM) hBi (fun s hs ↦ hbound s hs.2 y)

/-- The actual stochastic spatial series converges unconditionally over all finite subsets. -/
theorem summable_component (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) :
    Summable (u.component G β t x) :=
  (summable_norm_component G N u β t x L hL hdiag).of_norm

/-- The constructed sum of the actual heat components, as a scalar L² class. -/
def convolution (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V) : Lp ℝ 2 μ :=
  ∑' y, u.component G β t x y

/-- The constructed convolution has the required all-finite-subset sum identity. -/
theorem hasSum_component (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) :
    HasSum (u.component G β t x) (convolution G N u β t x) :=
  (summable_component G N u β t x L hL hdiag).hasSum

/-- A deterministic time majorant controls the constructed spatial L² convolution. -/
theorem norm_convolution_sq_le (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖convolution G N u β t x‖ ^ 2 ≤
      L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
        ∂HilbertStepEnergy.timeMeasure := by
  let A := L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
    ∂HilbertStepEnergy.timeMeasure
  have hA : 0 ≤ A := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioc hB)
  have hs : HasSum (fun y ↦ Real.sqrt A * G.heatTransitionKernel t x y)
      (Real.sqrt A) := by
    have hs := (G.summable_heatKernel_mass t t.coe_nonneg x).hasSum
      |>.mul_left (Real.sqrt A)
    rw [G.tsum_heatKernel_mass t t.coe_nonneg x, mul_one] at hs
    exact hs
  have hnorm : ‖convolution G N u β t x‖ ≤ Real.sqrt A :=
    tsum_of_norm_bounded hs (fun y ↦ norm_component_le G N u β t x y L hL
      (hdiag y) B hB hBi (fun s hs ↦ hbound s hs y))
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg A)).mpr hnorm
    |>.trans_eq (Real.sq_sqrt hA)

end PAM.BoundedStochasticConvolution
