module

public import PAM.OrderedWienerFull

/-!
# Centering and cross-order covariance of the full multiple-integral family

Expectation is the continuous pairing against the actual scalar constant one.
Centering of original chronological increment products passes through the
proved deterministic completion, then chronological density gives the full
multiple-integral assertion. Unequal positive orders use the independently
proved actual completed orthogonality.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerFull

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual probability-space expectation as a bounded L² functional. -/
def expectation : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (constant N 1)

omit [μ.IsComplete] in
/-- Pairing with constant one is the actual scalar integral of every L² class. -/
theorem expectation_eq_integral (X : Lp ℝ 2 μ) :
    expectation N X = ∫ ω, X ω ∂μ := by
  change inner ℝ (constant N 1) X = _
  rw [L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [constant_ae_eq N 1] with ω hω
  simp only [hω, one_mul]

/-- Finite original increment words of positive order are genuinely centered. -/
theorem expectation_rawIntegral (n : ℕ) (hn : 0 < n)
    (c : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    expectation N (OrderedWienerCompletion.rawIntegral N n c) = 0 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  simp only [OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro r hr
  rw [expectation_eq_integral]
  change c r • (∫ ω, OrderedWienerLinear.wordLp N r.left r.right r.ordered r.separated
    (k + 1) r.site ω ∂μ) = 0
  rw [OrderedWienerLinear.integral_wordLp_succ, smul_zero]

/-- The actual centered-word identity passes through the original deterministic
covariance-null quotient and completion. -/
theorem expectation_orderedIntegral (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerCompletion.Domain G N n) :
    expectation N (OrderedWienerCompletion.integral G N n h) = 0 := by
  refine Completion.induction_on h
    (isClosed_eq ((expectation N).continuous.comp
      (OrderedWienerCompletion.integral G N n).continuous) continuous_const) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [OrderedWienerCompletion.integral_mk G N n c]
  exact expectation_rawIntegral N n hn c

/-- Every positive-order full multiple integral is centered, with no supplied
chaos or Gaussian-orthogonality hypothesis. -/
theorem expectation_integral (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    expectation N (integral G N n h) = 0 := by
  obtain ⟨k, hk⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N hn h
  have he : OrderedWienerIntegral.symmetricTensor G N n k = h := Subtype.ext hk
  rw [← he, integral_symmetricTensor G N n hn]
  exact expectation_orderedIntegral G N n hn k

/-- Literal expectation form of centering on the full positive symmetric power. -/
theorem integral_mean_zero (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    (∫ ω, integral G N n h ω ∂μ) = 0 := by
  rw [← expectation_eq_integral N]
  exact expectation_integral G N n hn h

/-- Any scalar constant is orthogonal to every positive-order full multiple integral. -/
theorem inner_constant_integral (c : ℝ) (n : ℕ) (hn : 0 < n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    inner ℝ (constant N c) (integral G N n h) = 0 := by
  have hc : constant N c = c • constant N 1 := by
    simpa only [smul_eq_mul, mul_one] using (constant N).map_smul c 1
  rw [hc, real_inner_smul_left]
  change c * expectation N (integral G N n h) = 0
  rw [expectation_integral G N n hn, mul_zero]

/-- Distinct positive orders of the full family inherit the proved actual
arbitrary-grid completion orthogonality. -/
theorem inner_integral_of_pos_of_ne (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) m)
    (k : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    inner ℝ (integral G N m h) (integral G N n k) = 0 := by
  obtain ⟨h', hh⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N hm h
  obtain ⟨k', hk⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N hn k
  have he : OrderedWienerIntegral.symmetricTensor G N m h' = h := Subtype.ext hh
  have ke : OrderedWienerIntegral.symmetricTensor G N n k' = k := Subtype.ext hk
  rw [← he, ← ke, integral_symmetricTensor G N m hm, integral_symmetricTensor G N n hn]
  exact OrderedWienerCompletionOrthogonality.inner_integral_of_ne G N m n hmn h' k'

/-- The full actual Wiener family is orthogonal across every two distinct
orders, including the separately constructed scalar zeroth tensor power. -/
theorem inner_integral_of_ne (m n : ℕ) (hmn : m ≠ n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) m)
    (k : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    inner ℝ (integral G N m h) (integral G N n k) = 0 := by
  cases m with
  | zero =>
    have hn : 0 < n := Nat.pos_of_ne_zero (Ne.symm hmn)
    change inner ℝ (constant N (scalar (OrderedWienerFirst.Domain G N) h.val))
      (integral G N n k) = 0
    exact inner_constant_integral G N _ n hn k
  | succ m =>
    cases n with
    | zero =>
      rw [real_inner_comm]
      change inner ℝ (constant N (scalar (OrderedWienerFirst.Domain G N) k.val))
        (integral G N (m + 1) h) = 0
      exact inner_constant_integral G N _ (m + 1) (Nat.succ_pos m) h
    | succ n =>
      exact inner_integral_of_pos_of_ne G N (m + 1) (n + 1)
        (Nat.succ_pos m) (Nat.succ_pos n) hmn h k

end PAM.OrderedWienerFull
