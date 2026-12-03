module

public import PAM.PartitionItoIsometry

/-!
# Covariance-null identification on a finite common partition

The proved multitime isometry identifies precisely which coefficient
presentations give the same L² random variable on a fixed common partition.
This is the null-space step for a later quotient construction. It neither
constructs a predictable integrand completion nor finds common refinements
of two arbitrary interval presentations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PAM.PartitionItoIdentification

variable {Ω V ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An L² real random variable has zero quadratic moment exactly when it is
zero almost everywhere. Integrability rules out the undefined-integral case. -/
theorem integral_sq_eq_zero_iff {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, (X ω)^2 ∂μ) = 0 ↔ X =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X ω)) hX.integrable_sq]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact sq_eq_zero_iff.mp hω
  · intro h
    filter_upwards [h] with ω hω
    simp only [hω, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- The exact expected covariance energy of finite interval/site data.
Physical vertex masses are included in H, as in the finite isometry. -/
noncomputable def energy (Λ : V → V → ℝ) (I : Finset κ) (F : κ → Finset ι)
    (a b : κ → ℝ≥0) (y : κ → ι → V) (H : κ → ι → Ω → ℝ) : ℝ :=
  ∑ i ∈ I, ((b i : ℝ) - a i) * ∑ j ∈ F i, ∑ k ∈ F i,
    Λ (y i j) (y i k) * (∫ ω, H i j ω * H i k ω ∂μ)

omit [MeasurableSpace Ω] in
/-- Subtraction of coefficient data commutes pointwise with the presented
integral, before imposing any probabilistic assumptions. -/
theorem partitionIntegral_sub (W : ℝ≥0 → V → Ω → ℝ) (I : Finset κ)
    (F : κ → Finset ι) (a b : κ → ℝ≥0) (y : κ → ι → V)
    (H K : κ → ι → Ω → ℝ) :
    PartitionItoIsometry.partitionIntegral W I F a b y (fun i j ω ↦ H i j ω - K i j ω) =
      fun ω ↦ PartitionItoIsometry.partitionIntegral W I F a b y H ω -
        PartitionItoIsometry.partitionIntegral W I F a b y K ω := by
  funext ω
  simp only [PartitionItoIsometry.partitionIntegral, SimpleStochasticIntegral.sumIntegral,
    sub_mul, Finset.sum_sub_distrib]

variable [LinearOrder κ] [μ.IsComplete]

/-- The finite common-partition distance formula, with all cross-time terms
proved to vanish. Coefficients may be unbounded and the kernel may be signed
and unbounded. -/
theorem difference_isometry (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0) (y : κ → ι → V)
    (H K : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hHm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i j))
    (hKm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (K i j))
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ)
    (hK : ∀ i ∈ I, ∀ j ∈ F i, MemLp (K i j) 2 μ) :
    (∫ ω, (PartitionItoIsometry.partitionIntegral W I F a b y H ω -
      PartitionItoIsometry.partitionIntegral W I F a b y K ω)^2 ∂μ) =
        energy (μ := μ) Λ I F a b y (fun i j ω ↦ H i j ω - K i j ω) := by
  have hs := PartitionItoIsometry.partition_memLp_mean_isometry W Λ hWm hG hcenter hmoment
    I F a b y (fun i j ω ↦ H i j ω - K i j ω) hab hsep
    (fun i hi j hj ↦ (hHm i hi j hj).sub (hKm i hi j hj))
    (fun i hi j hj ↦ (hH i hi j hj).sub (hK i hi j hj))
  simpa only [partitionIntegral_sub, energy] using hs.2.2

/-- Equality of common-partition stochastic integrals is equivalent to zero
covariance energy of the coefficient difference. This includes nontrivial
null directions of the spatial covariance form. -/
theorem integral_ae_eq_iff_energy_sub_eq_zero (W : ℝ≥0 → V → Ω → ℝ)
    (Λ : V → V → ℝ) (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (I : Finset κ) (F : κ → Finset ι) (a b : κ → ℝ≥0) (y : κ → ι → V)
    (H K : κ → ι → Ω → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ a j)
    (hHm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i j))
    (hKm : ∀ i ∈ I, ∀ j ∈ F i,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (K i j))
    (hH : ∀ i ∈ I, ∀ j ∈ F i, MemLp (H i j) 2 μ)
    (hK : ∀ i ∈ I, ∀ j ∈ F i, MemLp (K i j) 2 μ) :
    PartitionItoIsometry.partitionIntegral W I F a b y H =ᵐ[μ]
      PartitionItoIsometry.partitionIntegral W I F a b y K ↔
        energy (μ := μ) Λ I F a b y (fun i j ω ↦ H i j ω - K i j ω) = 0 := by
  have hdiff := (PartitionItoIsometry.partition_memLp_mean_isometry W Λ hWm hG
    hcenter hmoment I F a b y (fun i j ω ↦ H i j ω - K i j ω) hab hsep
    (fun i hi j hj ↦ (hHm i hi j hj).sub (hKm i hi j hj))
    (fun i hi j hj ↦ (hH i hi j hj).sub (hK i hi j hj))).1
  rw [partitionIntegral_sub] at hdiff
  rw [← difference_isometry W Λ hWm hG hcenter hmoment I F a b y H K hab hsep
    hHm hKm hH hK, integral_sq_eq_zero_iff hdiff]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sub_eq_zero]

end PAM.PartitionItoIdentification
