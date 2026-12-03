module

public import PAM.ElementaryItoIsometry
public import PAM.PredictableOrthogonality

/-!
# Finite common-partition Itô isometry

The interval rows are chronologically ordered and disjoint. Spatial indices
may repeat sites, and each row has its own finite spatial set. Coefficients
are arbitrary square-integrable random variables measurable in the completed
spatial past at the left endpoint.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PAM.PartitionItoIsometry

variable {Ω V ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The quadratic moment of a finite sum of genuinely L² orthogonal variables.
All pair products are integrable by Hölder before exchanging finite sums and
expectation. -/
theorem integral_sq_sum_of_orthogonal (I : Finset κ) (X : κ → Ω → ℝ)
    (hX : ∀ i ∈ I, MemLp (X i) 2 μ)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0) :
    (∫ ω, (∑ i ∈ I, X i ω)^2 ∂μ) = ∑ i ∈ I, ∫ ω, (X i ω)^2 ∂μ := by
  classical
  have hint i hi j hj : Integrable (fun ω ↦ X i ω * X j ω) μ :=
    (hX i hi).integrable_mul (hX j hj)
  have hpoint ω : (∑ i ∈ I, X i ω)^2 = ∑ i ∈ I, ∑ j ∈ I, X i ω * X j ω := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hpoint]
  rw [integral_finsetSum I
    (fun i hi ↦ integrable_finsetSum I (fun j hj ↦ hint i hi j hj))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum I (fun j hj ↦ hint i hi j hj)]
  rw [Finset.sum_eq_single i]
  · simp only [pow_two]
  · intro j hj hji
    exact horth i hi j hj (Ne.symm hji)
  · exact fun h ↦ False.elim (h hi)

/-- The actual finite sum of interval rows. Deterministic physical masses may
be absorbed in H. No quotient or presentation-independent object is defined
here. -/
def partitionIntegral (W : ℝ≥0 → V → Ω → ℝ) (I : Finset κ) (F : κ → Finset ι)
    (a b : κ → ℝ≥0) (y : κ → ι → V) (H : κ → ι → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ I, SimpleStochasticIntegral.sumIntegral (F i) (H i)
    (fun j ω ↦ W (b i) (y i j) ω - W (a i) (y i j) ω) ω

variable [μ.IsComplete] [LinearOrder κ]

/-- The finite common-partition predictable integral is L², centered, and
satisfies the exact multitime Itô isometry. Temporal gaps and zero-length
intervals are allowed; the only separation assumption is chronological
disjointness. Spatial sets may vary with the row, and repeated sites are
allowed. No uniform spatial covariance or coefficient bound is assumed. -/
theorem partition_memLp_mean_isometry (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0)
    (y : κ → ι → V) (H : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hHm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i j))
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ) :
    MemLp (partitionIntegral W I F a b y H) 2 μ ∧
      (∫ ω, partitionIntegral W I F a b y H ω ∂μ) = 0 ∧
      (∫ ω, (partitionIntegral W I F a b y H ω)^2 ∂μ) =
        ∑ i ∈ I, ((b i : ℝ) - a i) * ∑ j ∈ F i, ∑ k ∈ F i,
          Λ (y i j) (y i k) * (∫ ω, H i j ω * H i k ω ∂μ) := by
  classical
  have := hG.isProbabilityMeasure
  let X : κ → ι → Ω → ℝ :=
    fun i j ω ↦ H i j ω * (W (b i) (y i j) ω - W (a i) (y i j) ω)
  let R : κ → Ω → ℝ := fun i ω ↦ ∑ j ∈ F i, X i j ω
  have hX i (hi : i ∈ I) j (hj : j ∈ F i) : MemLp (X i j) 2 μ :=
    PredictableOrthogonality.step_memLp W Λ hWm hG hcenter hmoment (hab i hi)
      (y i j) (H i j) (hHm i hi j hj) (hH i hi j hj)
  have hR i (hi : i ∈ I) : MemLp (R i) 2 μ :=
    memLp_finsetSum (F i) (fun j hj ↦ hX i hi j hj)
  have hXzero i (hi : i ∈ I) j (hj : j ∈ F i) : (∫ ω, X i j ω ∂μ) = 0 :=
    PredictableOrthogonality.step_integral_eq_zero W Λ hWm hG hcenter hmoment
      (hab i hi) (y i j) (H i j) (hHm i hi j hj) (hH i hi j hj)
  have hRzero i (hi : i ∈ I) : (∫ ω, R i ω ∂μ) = 0 := by
    change (∫ ω, ∑ j ∈ F i, X i j ω ∂μ) = 0
    rw [integral_finsetSum (F i)
      (fun j hj ↦ (hX i hi j hj).integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun j hj ↦ hXzero i hi j hj)
  have hcross_lt i (hi : i ∈ I) l (hl : l ∈ I) (hil : i < l) :
      (∫ ω, R i ω * R l ω ∂μ) = 0 := by
    have hint j hj k hk : Integrable (fun ω ↦ X i j ω * X l k ω) μ :=
      (hX i hi j hj).integrable_mul (hX l hl k hk)
    change (∫ ω, (∑ j ∈ F i, X i j ω) * (∑ k ∈ F l, X l k ω) ∂μ) = 0
    simp_rw [Finset.sum_mul_sum]
    rw [integral_finsetSum (F i)
      (fun j hj ↦ integrable_finsetSum (F l) (fun k hk ↦ hint j hj k hk))]
    apply Finset.sum_eq_zero
    intro j hj
    rw [integral_finsetSum (F l) (fun k hk ↦ hint j hj k hk)]
    apply Finset.sum_eq_zero
    intro k hk
    exact PredictableOrthogonality.cross_interval_integral_eq_zero W Λ hWm hG
      hcenter hmoment (hab i hi) (hsep i hi l hl hil) (hab l hl)
      (y i j) (y l k) (H i j) (H l k)
      (hHm i hi j hj) (hHm l hl k hk) (hH i hi j hj) (hH l hl k hk)
  have hcross i (hi : i ∈ I) l (hl : l ∈ I) (hil : i ≠ l) :
      (∫ ω, R i ω * R l ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hil with hil | hli
    · exact hcross_lt i hi l hl hil
    · simpa only [mul_comm] using hcross_lt l hl i hi hli
  change MemLp (fun ω ↦ ∑ i ∈ I, R i ω) 2 μ ∧
    (∫ ω, ∑ i ∈ I, R i ω ∂μ) = 0 ∧
    (∫ ω, (∑ i ∈ I, R i ω)^2 ∂μ) = _
  refine ⟨memLp_finsetSum I hR, ?_, ?_⟩
  · rw [integral_finsetSum I (fun i hi ↦ (hR i hi).integrable (by norm_num))]
    exact Finset.sum_eq_zero hRzero
  · rw [integral_sq_sum_of_orthogonal I R hR hcross]
    apply Finset.sum_congr rfl
    intro i hi
    exact ElementaryItoIsometry.same_interval_isometry W Λ hWm hG hcenter hmoment
      (hab i hi) (F i) (y i) (H i) (hHm i hi) (hH i hi)

end PAM.PartitionItoIsometry
