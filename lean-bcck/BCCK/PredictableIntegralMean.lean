module

public import BCCK.PredictableIntegral

/-! # Centering of the constructed predictable stochastic integral

Actual Gaussian increment centering and completed-past independence prove
centering on rows. It extends through the physical quotient/completion and
proved conventional predictable density by continuous L² pairing with one.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableIntegralMean
open ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Literal expectation is continuous L² pairing with the actual constant-one class. -/
theorem inner_one (Z : Lp ℝ 2 (IsonormalConstruction.law ι)) :
    inner ℝ Z (Lp.const 2 (IsonormalConstruction.law ι) 1) =
      ∫ ω, Z ω ∂IsonormalConstruction.law ι := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := IsonormalConstruction.law ι) (c := (1 : ℝ))] with ω hω
  simp only [hω, Function.const_apply, mul_one]

omit [CompleteSpace H] in
/-- Every actually constructed predictable row integral is centered. -/
theorem mean_row (a b : ℝ≥0) (v : H) (X : coefficients basis a) :
    inner ℝ (integralMap basis a b v X) (Lp.const 2 (IsonormalConstruction.law ι) 1) = 0 := by
  have hi := coefficient_independent_increment basis a b v X X.property.1
  have he := hi.integral_fun_mul_eq_mul_integral X.property.2.aestronglyMeasurable
    (Lp.aestronglyMeasurable (increment basis a b v))
  rw [mean_increment, mul_zero] at he
  rw [inner_one]
  calc
    _ = ∫ ω, elementaryIntegral basis a b v X ω ∂IsonormalConstruction.law ι :=
      integral_congr_ae (integralMap_ae basis a b v X)
    _ = 0 := he

omit [CompleteSpace H] in
/-- Every actual finite elementary presentation is centered, with no independence between coefficients. -/
theorem mean_raw (x : PredictableRowIntegral.Raw basis) :
    inner ℝ (PredictableRowIntegral.stochastic basis x)
      (Lp.const 2 (IsonormalConstruction.law ι) 1) = 0 := by
  simp only [PredictableRowIntegral.stochastic, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, real_inner_smul_left]
  apply Finset.sum_eq_zero
  intro r _
  rw [mean_row, mul_zero]

/-- Continuous expectation preserves actual centering on the physical null completion. -/
theorem mean_completed (u : PredictableRowIntegral.Completed basis) :
    inner ℝ (PredictableRowIntegral.integral basis u)
      (Lp.const 2 (IsonormalConstruction.law ι) 1) = 0 := by
  refine UniformSpace.Completion.induction_on u (isClosed_eq (by fun_prop) continuous_const) ?_
  intro q
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [PredictableRowIntegral.integral_raw basis (show PredictableRowIntegral.Raw basis from x)]
  exact mean_raw basis x

/-- The actual integral of every conventional predictable L² field has mean zero. -/
theorem mean_integral (f : PredictableSigma.Space basis) :
    (∫ ω, PredictableIntegral.integral basis f ω ∂IsonormalConstruction.law ι) = 0 := by
  rw [← inner_one]
  exact mean_completed basis (PredictableIntegral.intoCompleted basis f)

end BCCK.PredictableIntegralMean
