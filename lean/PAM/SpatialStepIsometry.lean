module

public import PAM.SpatialCovarianceHilbert
public import PAM.FiniteHilbertEnergy
public import PAM.HilbertStepEnergy
public import PAM.PartitionItoIsometry

/-!
# Physical spatial energy and the finite predictable Itô integral

Finite physical coefficients are mapped into the covariance Hilbert space.
Their expected squared norm equals the original mass-weighted covariance
energy. Time integration gives the spatial norm interpretation of the
existing finite predictable-step Itô isometry.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PAM.SpatialStepIsometry

noncomputable section

variable {Ω V ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The spatial Hilbert vector of a finite list of physical coefficients.
Repeated sites are added by the vector sum. No mass is absorbed in H. -/
def row (D : SpatialCovarianceHilbert.Geometry V) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) : Ω → SpatialCovarianceHilbert.Hilbert D :=
  FiniteHilbertEnergy.vector F
    (fun j ↦ SpatialCovarianceHilbert.embed D (SpatialCovarianceHilbert.single D (y j) 1)) H

omit [MeasurableSpace Ω] in
/-- A row is the embedding of the actual finite physical spatial function. -/
theorem row_eq_embed (D : SpatialCovarianceHilbert.Geometry V) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (ω : Ω) :
    row D F y H ω = SpatialCovarianceHilbert.embed D
      (∑ j ∈ F, SpatialCovarianceHilbert.single D (y j) (H j ω)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact (SpatialCovarianceHilbert.embed_single_smul D (y j) (H j ω)).symm

/-- Arbitrary L² physical coefficients have integrable spatial squared norm. -/
theorem integrable_norm_row_sq (D : SpatialCovarianceHilbert.Geometry V) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (hH : ∀ j ∈ F, MemLp (H j) 2 μ) :
    Integrable (fun ω ↦ ‖row D F y H ω‖ ^ 2) μ :=
  FiniteHilbertEnergy.integrable_norm_vector_sq F _ H hH

/-- The exact physical covariance energy, retaining one full mass at each
spatial index. Hölder justifies every coefficient-product expectation. -/
theorem integral_norm_row_sq (D : SpatialCovarianceHilbert.Geometry V) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (hH : ∀ j ∈ F, MemLp (H j) 2 μ) :
    (∫ ω, ‖row D F y H ω‖ ^ 2 ∂μ) =
      ∑ j ∈ F, ∑ k ∈ F, D.covariance (y j) (y k) * D.mass (y j) * D.mass (y k) *
        (∫ ω, H j ω * H k ω ∂μ) := by
  rw [row, FiniteHilbertEnergy.integral_norm_vector_sq F _ H hH]
  simp only [SpatialCovarianceHilbert.inner_embed_single, one_mul]

/-- The actual spatial Hilbert-valued finite time field. -/
def field (D : SpatialCovarianceHilbert.Geometry V) (I : Finset κ) (F : κ → Finset ι)
    (a b : κ → ℝ≥0) (y : κ → ι → V) (H : κ → ι → Ω → ℝ) :=
  HilbertStepEnergy.field I a b (fun i ↦ row D (F i) (y i) (H i))

omit [MeasurableSpace Ω] in
/-- Evaluation agrees pointwise with the finite physical predictable steps. -/
theorem field_eq_steps (D : SpatialCovarianceHilbert.Geometry V) (I : Finset κ)
    (F : κ → Finset ι) (a b : κ → ℝ≥0) (y : κ → ι → V)
    (H : κ → ι → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    field D I F a b y H t ω = ∑ i ∈ I, ∑ j ∈ F i,
      PredictableStep.step (a i) (b i) (H i j) t ω •
        SpatialCovarianceHilbert.embed D (SpatialCovarianceHilbert.single D (y i j) 1) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ht : t ∈ Set.Ioc (a i) (b i)
  · simp only [Set.indicator_of_mem ht, PredictableStep.step, row,
      FiniteHilbertEnergy.vector]
  · simp only [Set.indicator_of_notMem ht, PredictableStep.step, zero_smul,
      Finset.sum_const_zero]

/-- Left-endpoint measurable physical coefficients give a strongly predictable
process with values in the actual spatial covariance Hilbert space. -/
theorem stronglyPredictable_field (D : SpatialCovarianceHilbert.Geometry V)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (I : Finset κ) (F : κ → Finset ι)
    (a b : κ → ℝ≥0) (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hH : ∀ i ∈ I, ∀ j ∈ F i, Measurable[𝓕 (a i)] (H i j)) :
    IsStronglyPredictable 𝓕 (field D I F a b y H) := by
  have heq : field D I F a b y H = fun t ω ↦ ∑ i ∈ I, ∑ j ∈ F i,
      PredictableStep.step (a i) (b i) (H i j) t ω •
        SpatialCovarianceHilbert.embed D (SpatialCovarianceHilbert.single D (y i j) 1) := by
    funext t ω
    exact field_eq_steps D I F a b y H t ω
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum I (fun i hi ↦
    FiniteHilbertEnergy.stronglyPredictable 𝓕 (F i) _ (fun _ ↦ a i) (fun _ ↦ b i)
      (H i) (hH i hi))

variable [LinearOrder κ]

/-- Each spatial time section has genuinely integrable squared norm. -/
theorem integrable_norm_field_sq (D : SpatialCovarianceHilbert.Geometry V)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖field D I F a b y H t ω‖ ^ 2) μ :=
  HilbertStepEnergy.integrable_norm_field_sq μ I a b _ hsep
    (fun i hi ↦ integrable_norm_row_sq D (F i) (y i) (H i) (hH i hi)) t

/-- Expected spatial energy is time integrable under precisely the finite L²
coefficient hypotheses used in the Itô construction. -/
theorem integrable_time_expected_norm_sq (D : SpatialCovarianceHilbert.Geometry V)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ) :
    Integrable (fun t ↦ ∫ ω, ‖field D I F a b y H t ω‖ ^ 2 ∂μ)
      HilbertStepEnergy.timeMeasure :=
  HilbertStepEnergy.integrable_time_integral_norm_field_sq μ I a b _ hsep
    (fun i hi ↦ integrable_norm_row_sq D (F i) (y i) (H i) (hH i hi))

/-- The spatial norm interpretation of every finite chronological covariance
energy. This deterministic analytic identity needs no noise or filtration. -/
theorem time_integral_norm_field_sq (D : SpatialCovarianceHilbert.Geometry V)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ) :
    (∫ t, (∫ ω, ‖field D I F a b y H t ω‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure) =
      ∑ i ∈ I, ((b i : ℝ) - a i) * ∑ j ∈ F i, ∑ k ∈ F i,
        D.covariance (y i j) (y i k) * D.mass (y i j) * D.mass (y i k) *
          (∫ ω, H i j ω * H i k ω ∂μ) := by
  rw [field, HilbertStepEnergy.time_integral_norm_field_sq μ I a b _ hab hsep
    (fun i hi ↦ integrable_norm_row_sq D (F i) (y i) (H i) (hH i hi))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_norm_row_sq D _ _ _ (hH i hi)]

variable [μ.IsComplete]

/-- The finite predictable Itô isometry with physical coefficients and the
actual time integral of the spatial Hilbert squared norm. The time integral
is over nonnegative time; the field vanishes outside its finite intervals. -/
theorem ito_isometry (D : SpatialCovarianceHilbert.Geometry V)
    (W : ℝ≥0 → V → Ω → ℝ) (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * D.covariance x y)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hHm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i j))
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ) :
    (∫ ω, (PartitionItoIsometry.partitionIntegral W I F a b y
      (fun i j ω ↦ D.mass (y i j) * H i j ω) ω)^2 ∂μ) =
      ∫ t, (∫ ω, ‖field D I F a b y H t ω‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  rw [time_integral_norm_field_sq D I F a b y H hab hsep hH]
  rw [(PartitionItoIsometry.partition_memLp_mean_isometry W D.covariance hWm hG hcenter
    hmoment I F a b y (fun i j ω ↦ D.mass (y i j) * H i j ω) hab hsep
    (fun i hi j hj ↦ measurable_const.mul (hHm i hi j hj))
    (fun i hi j hj ↦ (hH i hi j hj).const_mul _)).2.2]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have heq : (fun ω ↦ (D.mass (y i j) * H i j ω) * (D.mass (y i k) * H i k ω)) =
      fun ω ↦ (D.mass (y i j) * D.mass (y i k)) * (H i j ω * H i k ω) := by
    funext ω
    ring
  rw [heq, integral_const_mul]
  ring

/-- The physical finite-step isometry on a finite horizon containing all rows,
with the actual Lebesgue time integral used in `eq:ito-isometry`. -/
theorem ito_isometry_horizon (D : SpatialCovarianceHilbert.Geometry V)
    (W : ℝ≥0 → V → Ω → ℝ) (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * D.covariance x y)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hHm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i j))
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ)
    (T : ℝ≥0) (hb : ∀ i ∈ I, b i ≤ T) :
    (∫ ω, (PartitionItoIsometry.partitionIntegral W I F a b y
      (fun i j ω ↦ D.mass (y i j) * H i j ω) ω)^2 ∂μ) =
      ∫ t in Set.Ioc 0 T, (∫ ω, ‖field D I F a b y H t ω‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ito_isometry D W hWm hG hcenter hmoment I F a b y H hab hsep hHm hH
  · intro t ht
    simp only [field, HilbertStepEnergy.field_eq_zero_outside I a b _ T hb t ht,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero]

end

end PAM.SpatialStepIsometry
