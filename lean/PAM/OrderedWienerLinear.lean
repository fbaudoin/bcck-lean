module

public import PAM.OrderedWienerRectangles
public import PAM.L2Pairing

/-!
# Finite linear combinations of actual ordered rectangles

The Gram form below is deterministic and retains the signed covariance. Its
null equivalence is proved from the actual Gaussian noise, not assumed. The
time slots are fixed here; arbitrary-grid identification is a separate step.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerLinear

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (a b : ℕ → ℝ≥0) (hab : ∀ i, a i ≤ b i)
  (hsep : ∀ i j, i < j → b i ≤ a j)

/-- Each actual chronological word as its genuine real L² equivalence class. -/
def wordLp (n : ℕ) (y : ℕ → V) : Lp ℝ 2 μ :=
  (OrderedWienerRectangles.memLp_word N a b y hab hsep n).toLp
    (OrderedWienerRectangles.word N a b y n)

/-- Agreement with the literal product of original coordinate increments. -/
theorem wordLp_ae_eq (n : ℕ) (y : ℕ → V) :
    wordLp N a b hab hsep n y =ᵐ[μ] OrderedWienerRectangles.word N a b y n :=
  (OrderedWienerRectangles.memLp_word N a b y hab hsep n).coeFn_toLp

/-- The exact deterministic signed Gram form on the chronological coordinate words. -/
def gram (n : ℕ) (y z : ℕ → V) : ℝ :=
  ∏ i ∈ Finset.range n, ((b i : ℝ) - a i) * N.covariance (y i) (z i)

/-- The actual L² word pairing is the deterministic covariance product. -/
theorem inner_wordLp (n : ℕ) (y z : ℕ → V) :
    inner ℝ (wordLp N a b hab hsep n y) (wordLp N a b hab hsep n z) =
      gram N a b n y z := by
  rw [L2Pairing.inner_eq_integral_mul]
  apply Eq.trans (integral_congr_ae ?_) (OrderedWienerRectangles.integral_word_mul
    N a b y z hab hsep n)
  filter_upwards [wordLp_ae_eq N a b hab hsep n y,
    wordLp_ae_eq N a b hab hsep n z] with ω hy hz
  rw [hy, hz]

/-- The finite-linear rectangle integral uses the actual noise products. -/
def rawIntegral (n : ℕ) : ((ℕ → V) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  Finsupp.linearCombination ℝ (wordLp N a b hab hsep n)

/-- The finite integral agrees with each literal rectangle. -/
theorem rawIntegral_single (n : ℕ) (y : ℕ → V) (c : ℝ) :
    rawIntegral N a b hab hsep n (Finsupp.single y c) =
      c • wordLp N a b hab hsep n y := by
  exact Finsupp.linearCombination_single _ _ _

/-- Bilinearity gives the full signed covariance form, including cancellation
between distinct site presentations. -/
theorem inner_rawIntegral (n : ℕ) (c d : (ℕ → V) →₀ ℝ) :
    inner ℝ (rawIntegral N a b hab hsep n c) (rawIntegral N a b hab hsep n d) =
      c.sum (fun y u ↦ d.sum (fun z v ↦ u * v * gram N a b n y z)) := by
  simp only [rawIntegral, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right, inner_wordLp]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- A finite deterministic covariance form vanishes exactly when the actual
rectangle combination vanishes in L², including all covariance-null directions. -/
theorem rawIntegral_eq_zero_iff (n : ℕ) (c : (ℕ → V) →₀ ℝ) :
    rawIntegral N a b hab hsep n c = 0 ↔
      c.sum (fun y u ↦ c.sum (fun z v ↦ u * v * gram N a b n y z)) = 0 := by
  rw [← inner_rawIntegral N a b hab hsep n c c, inner_self_eq_zero]

/-- Equality of arbitrary finite coordinate presentations is exactly their
covariance-null difference; there is no pointwise positivity requirement. -/
theorem rawIntegral_eq_iff (n : ℕ) (c d : (ℕ → V) →₀ ℝ) :
    rawIntegral N a b hab hsep n c = rawIntegral N a b hab hsep n d ↔
      (c - d).sum (fun y u ↦ (c - d).sum (fun z v ↦ u * v * gram N a b n y z)) = 0 := by
  rw [← rawIntegral_eq_zero_iff N a b hab hsep n, map_sub, sub_eq_zero]

include hab hsep in
/-- The signed deterministic Gram form is nonnegative on every finite set of
coefficients, a consequence of the actual covariance calculation. -/
theorem gram_nonneg (n : ℕ) (c : (ℕ → V) →₀ ℝ) :
    0 ≤ c.sum (fun y u ↦ c.sum (fun z v ↦ u * v * gram N a b n y z)) := by
  rw [← inner_rawIntegral N a b hab hsep n c c]
  exact real_inner_self_nonneg


/-- Positive-order finite rectangle integrals have zero expectation. -/
theorem integral_wordLp_succ (n : ℕ) (y : ℕ → V) :
    (∫ ω, wordLp N a b hab hsep (n + 1) y ω ∂μ) = 0 := by
  rw [integral_congr_ae (wordLp_ae_eq N a b hab hsep (n + 1) y)]
  exact OrderedWienerRectangles.integral_word_succ N a b y hab hsep n

/-- Actual different-order word classes are orthogonal on a common prefix grid. -/
theorem inner_wordLp_of_lt (m n : ℕ) (hmn : m < n) (y z : ℕ → V) :
    inner ℝ (wordLp N a b hab hsep m y) (wordLp N a b hab hsep n z) = 0 := by
  rw [L2Pairing.inner_eq_integral_mul]
  apply Eq.trans (integral_congr_ae ?_)
    (OrderedWienerRectangles.integral_word_mul_of_lt N a b y z hab hsep m n hmn)
  filter_upwards [wordLp_ae_eq N a b hab hsep m y,
    wordLp_ae_eq N a b hab hsep n z] with ω hy hz
  rw [hy, hz]

/-- All finite combinations of different orders on this grid are orthogonal;
this is proved from the original increments. -/
theorem inner_rawIntegral_of_lt (m n : ℕ) (hmn : m < n)
    (c d : (ℕ → V) →₀ ℝ) :
    inner ℝ (rawIntegral N a b hab hsep m c) (rawIntegral N a b hab hsep n d) = 0 := by
  simp only [rawIntegral, Finsupp.linearCombination_apply, Finsupp.sum_inner,
    Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_wordLp_of_lt N a b hab hsep m n hmn, mul_zero]
  simp only [Finsupp.sum, Finset.sum_const_zero]

end PAM.OrderedWienerLinear
