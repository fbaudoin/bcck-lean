module

public import PAM.BoundedStochasticConvolutionContinuity
public import PAM.PredictableFieldLimitField
public import PAM.MildFieldOperations
public import PAM.VolterraMajorant
public import PAM.PredictableFieldLimitSeries

/-!
# Predictable stochastic convolution and successive Picard terms

The scalar representatives are constructed from the actual continuous adapted
L² convolution. Factorial estimates use a local comparison constant only.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- A local constant controlling the stochastic-convolution Volterra estimate. -/
def localConstant (T : ℝ≥0) : ℝ := L * β ^ 2 * Real.exp T ^ 2

include hL in
/-- The comparison constant is nonnegative for every deterministic horizon. -/
theorem localConstant_nonneg (T : ℝ≥0) : 0 ≤ localConstant β L T := by
  dsimp [localConstant]
  positivity

include hL hd in
/-- The constructed convolution has uniform finite-horizon second moments. -/
theorem convolution_momentBound (u : MildSolution.Field N) :
    ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x,
      ‖BoundedStochasticConvolution.convolution G N u β t x‖ ^ 2 ≤ M := by
  intro T
  obtain ⟨M, hM, hb⟩ := u.momentBound T
  refine ⟨localConstant β L T * ((T : ℝ) * M), by dsimp [localConstant]; positivity, ?_⟩
  intro t ht x
  have hi : IntegrableOn (fun _ : ℝ≥0 ↦ M) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := integrableOn_const (by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hc := BoundedStochasticConvolution.norm_convolution_sq_le G N u β t x L hL hd
    (fun _ ↦ M) (fun _ _ ↦ hM) hi (fun s hs y ↦ hb s (hs.2.trans ht) y)
  have hint : (∫ s in Ioc 0 t, M ∂HilbertStepEnergy.timeMeasure) = (t : ℝ) * M := by
    rw [setIntegral_const, HilbertStepEnergy.timeMeasure_real_Ioc 0 t bot_le]
    simp
  rw [hint] at hc
  apply hc.trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (show (t : ℝ) ≤ T from ht)) 2) (by positivity)
  · exact mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) hM
  · positivity
  · dsimp [localConstant]
    positivity

/-- An actual predictable scalar representative of the full stochastic heat convolution. -/
def convolutionField (u : MildSolution.Field N) : MildSolution.Field N :=
  PredictableFieldLimit.field N (BoundedStochasticConvolution.convolution G N u β)
    (BoundedStochasticConvolution.continuous_convolution G N u β L hL hd)
    (BoundedStochasticConvolution.aestronglyMeasurable_convolution G N u β L hL hd)
    (convolution_momentBound G N β L hL hd u)

/-- Every deterministic-time L² section is the actual constructed spatial sum. -/
theorem convolutionField_sectionLp (u : MildSolution.Field N) (t : ℝ≥0) (x : V) :
    (convolutionField G N β L hL hd u).sectionLp t x =
      BoundedStochasticConvolution.convolution G N u β t x :=
  PredictableFieldLimit.field_sectionLp_eq N _ _ _ _ t x

/-- The zero-order term is the deterministic heat field; later terms are iterated
actual stochastic convolutions with constructed predictable scalar representatives. -/
def term (f : G.Bounded) : ℕ → MildSolution.Field N
  | 0 => MildSolution.heatField G N f
  | n + 1 => convolutionField G N β L hL hd (term f n)

/-- Every Picard term has the factorial second-moment majorant on each finite horizon. -/
theorem term_moment_le (f : G.Bounded) (T : ℝ≥0) (n : ℕ) :
    ∀ t ≤ T, ∀ x, ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2 ≤
      VolterraMajorant.remainder (‖f‖ ^ 2) (localConstant β L T) n t := by
  induction n with
  | zero =>
    intro t ht x
    rw [term, MildSolution.Field.norm_sectionLp_sq]
    simpa only [VolterraMajorant.remainder, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one] using
      (show (∫ ω, ((MildSolution.heatField G N f).value t x ω) ^ 2 ∂μ) ≤ ‖f‖ ^ 2 by
        have := N.gaussian.isProbabilityMeasure
        simp only [MildSolution.heatField, integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
          ((Complex.abs_re_le_norm _).trans
            (G.norm_boundedHeatOperator_apply_apply_le t f x)) 2))
  | succ n ih =>
    intro t ht x
    let c := localConstant β L T
    let B : ℝ → ℝ := VolterraMajorant.remainder (‖f‖ ^ 2) c n
    have hc : 0 ≤ c := localConstant_nonneg β L hL T
    have hi : IntegrableOn (fun s : ℝ≥0 ↦ B s) (Ioc 0 t)
        HilbertStepEnergy.timeMeasure :=
      (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable B t).mpr
        ((VolterraMajorant.continuous_remainder _ _ _).intervalIntegrable _ _)
    have hBp : ∀ s ∈ Ioc 0 t, 0 ≤ B s := fun s _ ↦
      VolterraMajorant.remainder_nonneg (sq_nonneg _) hc s.coe_nonneg n
    rw [term, convolutionField_sectionLp]
    calc
      _ ≤ L * β ^ 2 * Real.exp t ^ 2 * ∫ s in Ioc 0 t, B s
          ∂HilbertStepEnergy.timeMeasure :=
        BoundedStochasticConvolution.norm_convolution_sq_le G N _ β t x L hL hd
          (fun s ↦ B s) hBp hi (fun s hs y ↦
            ((term G N β L hL hd f n).norm_sectionLp_sq s y).symm.trans_le
              (ih s (hs.2.trans ht) y))
      _ ≤ c * ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure := by
        apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_Ioc hBp)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (show (t : ℝ) ≤ T from ht)) 2) (by positivity)
      _ = _ := VolterraMajorant.integral_remainder _ _ _ t

/-- A summable deterministic norm bound for all Picard terms on one finite horizon. -/
def normMajorant (f : G.Bounded) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ‖f‖ * Real.sqrt ((localConstant β L T * T) ^ n / n.factorial)

/-- The Picard norm bound is nonnegative. -/
theorem normMajorant_nonneg (f : G.Bounded) (T : ℝ≥0) (n : ℕ) :
    0 ≤ normMajorant G β L f T n := by
  unfold normMajorant
  positivity

include hL in
/-- The factorial norm bounds form a summable real series. -/
theorem summable_normMajorant (f : G.Bounded) (T : ℝ≥0) :
    Summable (normMajorant G β L f T) :=
  (VolterraMajorant.summable_sqrt_pow_div_factorial (localConstant β L T * T)
    (mul_nonneg (localConstant_nonneg β L hL T) T.coe_nonneg)).mul_left ‖f‖

/-- The deterministic norm bound holds uniformly in time and vertex on the chosen horizon. -/
theorem term_norm_le (f : G.Bounded) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) (x : V) :
    ‖(term G N β L hL hd f n).sectionLp t x‖ ≤ normMajorant G β L f T n := by
  have hc := localConstant_nonneg β L hL T
  apply (sq_le_sq₀ (norm_nonneg _) (normMajorant_nonneg G β L f T n)).mp
  calc
    _ ≤ VolterraMajorant.remainder (‖f‖ ^ 2) (localConstant β L T) n t :=
      term_moment_le G N β L hL hd f T n t ht x
    _ ≤ VolterraMajorant.remainder (‖f‖ ^ 2) (localConstant β L T) n T := by
      unfold VolterraMajorant.remainder
      gcongr
    _ = _ := by
      unfold normMajorant VolterraMajorant.remainder
      simp only [mul_pow]
      rw [Real.sq_sqrt (by positivity)]
      ring

/-- Successive actual Picard terms have summable L² norms at every deterministic point. -/
theorem term_summable_norm (f : G.Bounded) (t : ℝ≥0) (x : V) :
    Summable (fun n ↦ ‖(term G N β L hL hd f n).sectionLp t x‖) :=
  (summable_normMajorant G β L hL f t).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ term_norm_le G N β L hL hd f t n t (le_refl _) x)

/-- Norm summation is uniformly bounded on every finite horizon. -/
theorem term_normSum_bound (f : G.Bounded) :
    ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x,
      (∑' n, ‖(term G N β L hL hd f n).sectionLp t x‖) ≤ C := by
  intro T
  refine ⟨∑' n, normMajorant G β L f T n,
    tsum_nonneg (normMajorant_nonneg G β L f T), ?_⟩
  intro t ht x
  exact Summable.tsum_le_tsum (fun n ↦ term_norm_le G N β L hL hd f T n t ht x)
    (term_summable_norm G N β L hL hd f t x) (summable_normMajorant G β L hL f T)

/-- The actual predictable scalar field obtained by summing the constructed Picard terms. -/
def field (f : G.Bounded) : MildSolution.Field N :=
  PredictableFieldLimit.fieldSeries N (term G N β L hL hd f)
    (term_summable_norm G N β L hL hd f) (term_normSum_bound G N β L hL hd f)

/-- Every deterministic-time section of the constructed field is the actual L² Picard series. -/
theorem field_sectionLp (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (field G N β L hL hd f).sectionLp t x =
      ∑' n, (term G N β L hL hd f n).sectionLp t x :=
  PredictableFieldLimit.fieldSeries_sectionLp_eq N _ _ _ t x

end PAM.PicardConstruction
