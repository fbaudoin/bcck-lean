module

public import PAM.PredictableOrthogonality
public import PAM.FullPredictableIntegral

/-!
# Actual ordered elementary Wiener rectangles

Products of increments on chronologically disjoint deterministic intervals are
constructed directly from the given Gaussian field. Their L² membership,
centering and exact covariance are derived from its law. These are elementary
ordered kernels; this file does not assert the completed symmetric-tensor
multiple-integral extension.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerRectangles

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- An actual ordered-rectangle integral: one noise increment in each time slot. -/
def word (a b : ℕ → ℝ≥0) (y : ℕ → V) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ word a b y n ω * (N.W (b n) (y n) ω - N.W (a n) (y n) ω)

/-- Endpoints in the completed past give measurability of every finite word. -/
theorem measurable_word (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) (T : ℝ≥0)
    (ha : ∀ i < n, a i ≤ T) (hb : ∀ i < n, b i ≤ T) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ T]
      (word N a b y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hb i (Nat.lt_succ_of_lt hi))).mul
      ((SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
        (hb n (Nat.lt_succ_self n)) (y n)).sub
        (SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
          (ha n (Nat.lt_succ_self n)) (y n)))

/-- The coefficient of the next interval is measurable in its entire spatial past. -/
theorem measurable_word_left (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ (a n)]
      (word N a b y n) :=
  measurable_word N a b y n (a n)
    (fun i hi ↦ (hab i).trans (hsep i n hi)) (fun i hi ↦ hsep i n hi)

/-- Arbitrary-order elementary ordered integrals have genuine L² membership. -/
theorem memLp_word (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    MemLp (word N a b y n) 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => exact memLp_const 1
  | succ n ih =>
    exact PredictableOrthogonality.step_memLp N.W N.covariance N.measurable N.gaussian
      N.centered N.moment (hab n) (y n) (word N a b y n)
      (measurable_word_left N a b y hab hsep n) ih

/-- Every positive-order elementary ordered integral is centered. -/
theorem integral_word_succ (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    (∫ ω, word N a b y (n + 1) ω ∂μ) = 0 :=
  PredictableOrthogonality.step_integral_eq_zero N.W N.covariance N.measurable N.gaussian
    N.centered N.moment (hab n) (y n) (word N a b y n)
    (measurable_word_left N a b y hab hsep n) (memLp_word N a b y hab hsep n)

omit [μ.IsComplete] in
/-- The exact single-interval cross energy retains the signed covariance entry. -/
theorem increment_cross (a b : ℝ≥0) (hab : a ≤ b) (y z : V) :
    (∫ ω, (N.W b y ω - N.W a y ω) * (N.W b z ω - N.W a z ω) ∂μ) =
      ((b : ℝ) - a) * N.covariance y z := by
  rw [SimpleStochasticIntegral.increment_cross_of_raw_moments
    (N.W a y) (N.W b y) (N.W a z) (N.W b z)
    (N.gaussian.hasGaussianLaw_eval (a, y)).memLp_two
    (N.gaussian.hasGaussianLaw_eval (b, y)).memLp_two
    (N.gaussian.hasGaussianLaw_eval (a, z)).memLp_two
    (N.gaussian.hasGaussianLaw_eval (b, z)).memLp_two]
  simp only [N.moment, min_self, min_eq_left (show (a : ℝ) ≤ b from hab),
    min_eq_right (show (a : ℝ) ≤ b from hab)]
  ring

/-- Same-order ordered rectangles have exactly the product covariance pairing. -/
theorem integral_word_mul (a b : ℕ → ℝ≥0) (y z : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    (∫ ω, word N a b y n ω * word N a b z n ω ∂μ) =
      ∏ i ∈ Finset.range n, ((b i : ℝ) - a i) * N.covariance (y i) (z i) := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hp := SimpleStochasticIntegral.indepFun_of_past
      (SpatialNoiseFiltration.indep_completedNatural_pair N.W N.covariance
        N.measurable N.gaussian N.centered N.moment (hab n) (hab n) (y n) (z n))
      ((measurable_word_left N a b y hab hsep n).mul
        (measurable_word_left N a b z hab hsep n))
    have hf := IndependentL2.integrable_triple_and_integral_eq hp
      ((memLp_word N a b y hab hsep n).integrable_mul (memLp_word N a b z hab hsep n))
      ((N.gaussian.hasGaussianLaw_eval (b n, y n)).memLp_two.sub
        (N.gaussian.hasGaussianLaw_eval (a n, y n)).memLp_two)
      ((N.gaussian.hasGaussianLaw_eval (b n, z n)).memLp_two.sub
        (N.gaussian.hasGaussianLaw_eval (a n, z n)).memLp_two)
    calc
      _ = ∫ ω, (word N a b y n ω * word N a b z n ω) *
          ((N.W (b n) (y n) ω - N.W (a n) (y n) ω) *
            (N.W (b n) (z n) ω - N.W (a n) (z n) ω)) ∂μ := by
        congr 1
        funext ω
        simp only [word]
        ring
      _ = _ := by
        simp only [Pi.mul_apply] at hf
        rw [hf.2, ih, increment_cross N (a n) (b n) (hab n), Finset.prod_range_succ]

/-- Different orders on one ordered grid are orthogonal, derived from the
centered independent last increment rather than supplied as a premise. -/
theorem integral_word_mul_of_lt (a b : ℕ → ℝ≥0) (y z : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j)
    (m n : ℕ) (hmn : m < n) :
    (∫ ω, word N a b y m ω * word N a b z n ω ∂μ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmn)
  exact PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
    N.measurable N.gaussian N.centered N.moment (hab k) (z k)
    (word N a b y m) (word N a b z k)
    (measurable_word N a b y m (a k)
      (fun i hi ↦ (hab i).trans (hsep i k (hi.trans_le (Nat.le_of_lt_succ hmn))))
      (fun i hi ↦ hsep i k (hi.trans_le (Nat.le_of_lt_succ hmn))))
    (measurable_word_left N a b z hab hsep k)
    (memLp_word N a b y hab hsep m) (memLp_word N a b z hab hsep k)

/-- The zero-variance equivalence is inherited by every elementary ordered word. -/
theorem integral_word_sq (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    (∫ ω, (word N a b y n ω) ^ 2 ∂μ) =
      ∏ i ∈ Finset.range n, ((b i : ℝ) - a i) * N.covariance (y i) (y i) := by
  simpa only [pow_two] using integral_word_mul N a b y y hab hsep n

/-- The actual admissible predictable coefficient for the last ordered interval. -/
def atom (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j)
    (n : ℕ) : IntrinsicSimpleIntegral.Atom N where
  left := a n
  right := b n
  ordered := hab n
  site := y n
  coefficient := word N a b y n
  measurable := measurable_word_left N a b y hab hsep n
  memLp := memLp_word N a b y hab hsep n

/-- Each word is a genuinely iterated original Itô integral on its ordered rectangle. -/
theorem integral_atom_ae_eq (G : LocallyFiniteGraph.WeightedGraph V)
    (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) (n : ℕ) :
    FullPredictableIntegral.integral G N (ElementaryPredictableLp.rawMap G N
      (Finsupp.single (atom N a b y hab hsep n) 1)) =ᵐ[μ]
      word N a b y (n + 1) := by
  rw [FullPredictableIntegral.integral_rawMap]
  filter_upwards [IntrinsicSimpleIntegral.integralMap_ae_eq N
    (Finsupp.single (atom N a b y hab hsep n) 1)] with ω hω
  simpa only [IntrinsicSimpleIntegral.rawIntegralMap, Finsupp.linearCombination_single,
    one_smul, IntrinsicSimpleIntegral.atomIntegral, atom, word] using hω

end PAM.OrderedWienerRectangles
