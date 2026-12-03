module

public import PAM.PredictableFieldLimitSeries
public import PAM.MildSolutionUniqueness

/-!
# Passing predictable scalar series through the actual stochastic convolution

A summable deterministic L² majorant on each finite horizon controls the
tail field uniformly in time and space. The actual convolution tail then
tends to zero in L². Thus the limit exchange is proved from the original
integrals, rather than supplied as another solution hypothesis.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PredictableFieldLimit

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Finite partial sums are actual predictable scalar fields. -/
def partialSumField (u : ℕ → MildSolution.Field N) : ℕ → MildSolution.Field N
  | 0 => MildSolution.Field.zero (N := N)
  | n + 1 => (partialSumField u n).add (u n)

/-- The finite scalar field sum has exactly the finite L² section sum. -/
theorem partialSumField_sectionLp (u : ℕ → MildSolution.Field N) (n : ℕ)
    (t : ℝ≥0) (x : V) :
    (partialSumField N u n).sectionLp t x = ∑ k ∈ Finset.range n, (u k).sectionLp t x := by
  induction n with
  | zero => simp only [partialSumField, MildSolution.Field.sectionLp_zero, Finset.sum_range_zero]
  | succ n ih => rw [partialSumField, MildSolution.Field.sectionLp_add, ih,
      Finset.sum_range_succ]

private theorem convolution_add (u v : MildSolution.Field N) (β L : ℝ)
    (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) :
    BoundedStochasticConvolution.convolution G N (u.add v) β t x =
      BoundedStochasticConvolution.convolution G N u β t x +
        BoundedStochasticConvolution.convolution G N v β t x := by
  unfold BoundedStochasticConvolution.convolution
  simp_rw [MildSolution.Field.component_add]
  exact (BoundedStochasticConvolution.summable_component G N u β t x L hL hd).tsum_add
    (BoundedStochasticConvolution.summable_component G N v β t x L hL hd)

/-- The convolution of a finite predictable sum is the finite sum of actual convolutions. -/
theorem convolution_partialSumField (u : ℕ → MildSolution.Field N) (β L : ℝ)
    (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L) (n : ℕ) (t : ℝ≥0) (x : V) :
    BoundedStochasticConvolution.convolution G N (partialSumField N u n) β t x =
      ∑ k ∈ Finset.range n, BoundedStochasticConvolution.convolution G N (u k) β t x := by
  induction n with
  | zero =>
    simp only [partialSumField, BoundedStochasticConvolution.convolution,
      MildSolution.Field.component_zero, tsum_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [partialSumField, convolution_add G N _ _ β L hL hd, ih, Finset.sum_range_succ]

/-- A uniform scalar section-norm bound gives an explicit L² norm bound on its actual convolution. -/
theorem norm_convolution_le_of_norm_bound (u : MildSolution.Field N) (β L : ℝ)
    (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ s ≤ t, ∀ y, ‖u.sectionLp s y‖ ≤ A) :
    ‖BoundedStochasticConvolution.convolution G N u β t x‖ ≤
      Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * (t : ℝ)) * A := by
  have hi : IntegrableOn (fun _ : ℝ≥0 ↦ A ^ 2) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := integrableOn_const (by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hc := BoundedStochasticConvolution.norm_convolution_sq_le G N u β t x L hL hd
    (fun _ ↦ A ^ 2) (fun _ _ ↦ sq_nonneg A) hi (fun s hs y ↦ by
      rw [← u.norm_sectionLp_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb s hs.2 y) 2)
  have hint : (∫ s in Ioc 0 t, A ^ 2 ∂HilbertStepEnergy.timeMeasure) = (t : ℝ) * A ^ 2 := by
    rw [setIntegral_const, HilbertStepEnergy.timeMeasure_real_Ioc 0 t bot_le]
    simp
  rw [hint] at hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  convert hc using 1; ring

variable (u : ℕ → MildSolution.Field N)
variable (hsum : ∀ t x, Summable (fun n ↦ ‖(u n).sectionLp t x‖))
variable (hbound : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ x, (∑' n, ‖(u n).sectionLp t x‖) ≤ C)

/-- The difference from a finite partial sum has precisely the remaining L² series. -/
theorem fieldSeries_sub_partialSumField_sectionLp (n : ℕ) (t : ℝ≥0) (x : V) :
    ((fieldSeries N u hsum hbound).sub (partialSumField N u n)).sectionLp t x =
      ∑' k, (u (k + n)).sectionLp t x := by
  rw [MildSolution.Field.sectionLp_sub, fieldSeries_sectionLp_eq, partialSumField_sectionLp]
  have h := (hsum t x).of_norm.sum_add_tsum_nat_add n
  rw [← h]
  abel

/-- A summable deterministic section majorant controls every scalar field tail uniformly. -/
theorem norm_fieldSeries_sub_partialSumField_le (T : ℝ≥0) (a : ℕ → ℝ) (ha : Summable a)
    (hb : ∀ n, ∀ s ≤ T, ∀ y, ‖(u n).sectionLp s y‖ ≤ a n)
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) (x : V) :
    ‖((fieldSeries N u hsum hbound).sub (partialSumField N u n)).sectionLp t x‖ ≤
      ∑' k, a (k + n) := by
  rw [fieldSeries_sub_partialSumField_sectionLp]
  have hs := (summable_nat_add_iff n).mpr (hsum t x)
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun k ↦ hb (k + n) t ht x) ((summable_nat_add_iff n).mpr ha))

/-- The actual stochastic convolutions of the partial scalar sums converge in L² to the
convolution of the constructed predictable scalar series. -/
theorem tendsto_convolution_partialSumField (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (T : ℝ≥0) (a : ℕ → ℝ) (ha : Summable a)
    (ha0 : ∀ n, 0 ≤ a n) (hb : ∀ n, ∀ s ≤ T, ∀ y, ‖(u n).sectionLp s y‖ ≤ a n)
    (t : ℝ≥0) (ht : t ≤ T) (x : V) :
    Tendsto (fun n ↦ BoundedStochasticConvolution.convolution G N
      (partialSumField N u n) β t x) atTop
      (𝓝 (BoundedStochasticConvolution.convolution G N (fieldSeries N u hsum hbound) β t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let C := Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * (t : ℝ))
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (show Tendsto (fun n ↦ C * ∑' k, a (k + n)) atTop (𝓝 0) by
      simpa only [mul_zero] using (tendsto_sum_nat_add a).const_mul C)
  rw [dist_comm, dist_eq_norm, ← BoundedStochasticConvolution.convolution_sub G N
    _ _ β t x L hL hd]
  exact norm_convolution_le_of_norm_bound G N _ β L hL hd t x _
    (tsum_nonneg (fun k ↦ ha0 (k + n))) (fun s hs y ↦
      norm_fieldSeries_sub_partialSumField_le N u hsum hbound T a ha hb n s
        (hs.trans ht) y)

/-- A locally uniform summable majorant justifies the full stochastic convolution / field-series
exchange for the actual constructed scalar predictable representatives. -/
theorem hasSum_convolution_fieldSeries (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L)
    (hmajorant : ∀ T : ℝ≥0, ∃ a : ℕ → ℝ, Summable a ∧ (∀ n, 0 ≤ a n) ∧
      ∀ n, ∀ s ≤ T, ∀ y, ‖(u n).sectionLp s y‖ ≤ a n) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ BoundedStochasticConvolution.convolution G N (u n) β t x)
      (BoundedStochasticConvolution.convolution G N (fieldSeries N u hsum hbound) β t x) := by
  obtain ⟨a, ha, ha0, hb⟩ := hmajorant t
  let C := Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * (t : ℝ))
  have hs : Summable (fun n ↦
      ‖BoundedStochasticConvolution.convolution G N (u n) β t x‖) := by
    apply (ha.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro n
    exact norm_convolution_le_of_norm_bound G N (u n) β L hL hd t x (a n) (ha0 n) (hb n)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simpa only [convolution_partialSumField G N u β L hL hd] using
    tendsto_convolution_partialSumField G N u hsum hbound β L hL hd t a ha ha0 hb
      t (le_refl t) x

/-- The exact L² value of the proved convolution / predictable-series exchange. -/
theorem convolution_fieldSeries_eq_tsum (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L)
    (hmajorant : ∀ T : ℝ≥0, ∃ a : ℕ → ℝ, Summable a ∧ (∀ n, 0 ≤ a n) ∧
      ∀ n, ∀ s ≤ T, ∀ y, ‖(u n).sectionLp s y‖ ≤ a n) (t : ℝ≥0) (x : V) :
    BoundedStochasticConvolution.convolution G N (fieldSeries N u hsum hbound) β t x =
      ∑' n, BoundedStochasticConvolution.convolution G N (u n) β t x :=
  (hasSum_convolution_fieldSeries G N u hsum hbound β L hL hd hmajorant t x).tsum_eq.symm

end PAM.PredictableFieldLimit
