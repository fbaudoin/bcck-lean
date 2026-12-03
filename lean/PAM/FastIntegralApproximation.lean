module

public import PAM.HorizonAdapted
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Actual elementary approximations with summable stochastic errors

The choices below use the proved density of the original elementary fields in the full
predictable target. Their geometric approximation rate supplies the summable error needed
to construct a continuous stochastic-integral version, without a new approximation hypothesis.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.FastIntegralApproximation

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Choose original elementary coefficients with the prescribed geometric target error. -/
def raw (f : ElementaryPredictableLp.Target G N) (n : ℕ) : IntrinsicSimpleIntegral.Raw N :=
  Classical.choose ((FullPredictableIntegral.denseRange_rawMap G N).exists_dist_lt f
    (show 0 < (1 / 4 : ℝ) ^ (n + 1) by positivity))

/-- The chosen elementary fields have an actual geometric L² approximation rate. -/
theorem dist_rawMap_le (f : ElementaryPredictableLp.Target G N) (n : ℕ) :
    dist (ElementaryPredictableLp.rawMap G N (raw G N f n)) f ≤
      (1 / 4 : ℝ) ^ (n + 1) := by
  have h := Classical.choose_spec
    ((FullPredictableIntegral.denseRange_rawMap G N).exists_dist_lt f
      (show 0 < (1 / 4 : ℝ) ^ (n + 1) by positivity))
  exact le_of_lt (by simpa only [raw, dist_comm] using h)

/-- The actual chosen elementary fields converge in the full predictable target. -/
theorem tendsto_rawMap (f : ElementaryPredictableLp.Target G N) :
    Filter.Tendsto (fun n ↦ ElementaryPredictableLp.rawMap G N (raw G N f n))
      Filter.atTop (𝓝 f) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)
  exact squeeze_zero (fun n ↦ dist_nonneg) (dist_rawMap_le G N f)
    (by simpa only [pow_succ, zero_mul] using hp.mul_const (1 / 4 : ℝ))

/-- Their original stochastic integrals converge to the full predictable integral in L². -/
theorem tendsto_integralMap (f : ElementaryPredictableLp.Target G N) :
    Filter.Tendsto (fun n ↦ IntrinsicSimpleIntegral.integralMap N (raw G N f n))
      Filter.atTop (𝓝 (FullPredictableIntegral.integral G N f)) := by
  simpa only [Function.comp_def, FullPredictableIntegral.integral_rawMap] using
    (FullPredictableIntegral.integral G N).continuous.tendsto f |>.comp
      (tendsto_rawMap G N f)

/-- Their finite-horizon integrals converge at each time in stochastic L². -/
theorem tendsto_atTime (f : ElementaryPredictableLp.Target G N) (t : ℝ≥0) :
    Filter.Tendsto
      (fun n ↦ HorizonStochasticIntegral.atTime G N t
        (ElementaryPredictableLp.rawMap G N (raw G N f n)))
      Filter.atTop (𝓝 (HorizonStochasticIntegral.atTime G N t f)) :=
  (HorizonStochasticIntegral.atTime G N t).continuous.tendsto f |>.comp
    (tendsto_rawMap G N f)

omit [μ.IsComplete] in
/-- On a probability space, the expected absolute value of an L² class is at most its L² norm. -/
theorem integral_abs_le_enorm [IsProbabilityMeasure μ] (X : Lp ℝ 2 μ) :
    ENNReal.ofReal (∫ ω, |X ω| ∂μ) ≤ ‖X‖ₑ := by
  have hi : Integrable X μ := (Lp.memLp X).integrable (by norm_num)
  rw [show (fun ω ↦ |X ω|) = (fun ω ↦ ‖X ω‖) by
    funext ω
    exact (Real.norm_eq_abs _).symm]
  rw [ofReal_integral_norm_eq_lintegral_enorm hi, Lp.enorm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable X)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- The difference of two successive chosen terminal integrals is integrable. -/
theorem integrable_terminalDiff (f : ElementaryPredictableLp.Target G N) (n : ℕ) :
    Integrable (fun ω ↦ IntrinsicSimpleIntegral.integralMap N (raw G N f (n + 1)) ω -
      IntrinsicSimpleIntegral.integralMap N (raw G N f n) ω) μ := by
  have := N.gaussian.isProbabilityMeasure
  exact ((Lp.memLp _).integrable (by norm_num)).sub
    ((Lp.memLp _).integrable (by norm_num))

/-- Adjacent terminal integrals satisfy the concrete summable error required by
the uniform martingale approximation argument. -/
theorem norm_terminalDiff (f : ElementaryPredictableLp.Target G N) (n : ℕ) :
    ENNReal.ofReal
      (∫ ω, |IntrinsicSimpleIntegral.integralMap N (raw G N f (n + 1)) ω -
        IntrinsicSimpleIntegral.integralMap N (raw G N f n) ω| ∂μ) ≤
      ((1 / 2 : ℝ≥0∞) ^ n) ^ 2 := by
  have := N.gaussian.isProbabilityMeasure
  let X := IntrinsicSimpleIntegral.integralMap N (raw G N f (n + 1)) -
    IntrinsicSimpleIntegral.integralMap N (raw G N f n)
  have hi : ENNReal.ofReal
      (∫ ω, |IntrinsicSimpleIntegral.integralMap N (raw G N f (n + 1)) ω -
        IntrinsicSimpleIntegral.integralMap N (raw G N f n) ω| ∂μ) ≤ ‖X‖ₑ := by
    convert integral_abs_le_enorm X using 1
    congr 1
    exact integral_congr_ae ((Lp.coeFn_sub _ _).symm.fun_comp abs)
  have hd : ‖X‖ ≤ (1 / 4 : ℝ) ^ n := by
    dsimp only [X]
    rw [← dist_eq_norm]
    rw [← FullPredictableIntegral.integral_rawMap G N,
      ← FullPredictableIntegral.integral_rawMap G N,
      (FullPredictableIntegral.integral G N).isometry.dist_eq]
    calc
      _ ≤ dist (ElementaryPredictableLp.rawMap G N (raw G N f (n + 1))) f +
          dist f (ElementaryPredictableLp.rawMap G N (raw G N f n)) := dist_triangle _ _ _
      _ ≤ (1 / 4 : ℝ) ^ ((n + 1) + 1) + (1 / 4 : ℝ) ^ (n + 1) :=
        add_le_add (dist_rawMap_le G N f (n + 1))
          (by simpa only [dist_comm] using dist_rawMap_le G N f n)
      _ ≤ (1 / 4 : ℝ) ^ n := by
        rw [pow_succ, pow_succ]
        nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)) n]
  calc
    _ ≤ ‖X‖ₑ := hi
    _ = ENNReal.ofReal ‖X‖ := (ofReal_norm X).symm
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hd
    _ = ((1 / 2 : ℝ≥0∞) ^ n) ^ 2 := by
      have hp : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hp, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]

end PAM.FastIntegralApproximation
