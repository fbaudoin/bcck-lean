module

public import PAM.OrderedWienerCompletion
public import PAM.OrderedWienerCrossOrder

/-!
# Orthogonality of the constructed arbitrary-grid completed ordered integrals

Actual unequal-order rectangle orthogonality passes through finite signed
combinations and then deterministic covariance-null completion. There is no
assumption of chaos orthogonality, simplex density or Picard identification.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped NNReal

noncomputable section

namespace PAM.OrderedWienerCompletionOrthogonality

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Unrelated actual ordered rectangles of different orders are orthogonal in L². -/
theorem inner_rectangleIntegral_of_ne (m n : ℕ) (hmn : m ≠ n)
    (r s : OrderedWienerCompletion.Rectangle V) :
    inner ℝ (OrderedWienerCompletion.rectangleIntegral N m r)
      (OrderedWienerCompletion.rectangleIntegral N n s) = 0 := by
  rw [L2Pairing.inner_eq_integral_mul]
  have hw : (∫ ω, OrderedWienerCompletion.rectangleIntegral N m r ω *
      OrderedWienerCompletion.rectangleIntegral N n s ω ∂μ) =
      ∫ ω, OrderedWienerRectangles.word N r.left r.right r.site m ω *
        OrderedWienerRectangles.word N s.left s.right s.site n ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered
      r.separated m r.site, OrderedWienerLinear.wordLp_ae_eq N s.left s.right s.ordered
      s.separated n s.site] with ω hr hs
    exact congrArg₂ (· * ·) hr hs
  rw [hw]
  exact OrderedWienerCrossOrder.integral_word_mul_of_ne N r.left r.right s.left s.right
    r.site s.site m n (fun i _ ↦ r.ordered i) (fun i _ ↦ s.ordered i)
    (fun i j hij _ ↦ r.separated i j hij) (fun i j hij _ ↦ s.separated i j hij) hmn

/-- Arbitrary finite signed combinations of distinct orders are orthogonal. -/
theorem inner_rawIntegral_of_ne (m n : ℕ) (hmn : m ≠ n)
    (c d : OrderedWienerCompletion.Rectangle V →₀ ℝ) :
    inner ℝ (OrderedWienerCompletion.rawIntegral N m c)
      (OrderedWienerCompletion.rawIntegral N n d) = 0 := by
  simp only [OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_rectangleIntegral_of_ne N m n hmn, mul_zero]
  simp only [Finsupp.sum, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
/-- Every pair in the constructed deterministic arbitrary-grid completions has
zero stochastic pairing when its orders differ. This is proved by continuity
from actual original increment products. -/
theorem inner_integral_of_ne (m n : ℕ) (hmn : m ≠ n)
    (h : OrderedWienerCompletion.Domain G N m) (k : OrderedWienerCompletion.Domain G N n) :
    inner ℝ (OrderedWienerCompletion.integral G N m h)
      (OrderedWienerCompletion.integral G N n k) = 0 := by
  have hc : Continuous (fun p : OrderedWienerCompletion.Domain G N m ×
      OrderedWienerCompletion.Domain G N n ↦
      inner ℝ (OrderedWienerCompletion.integral G N m p.1)
        (OrderedWienerCompletion.integral G N n p.2)) :=
    ((OrderedWienerCompletion.integral G N m).continuous.comp continuous_fst).inner
      ((OrderedWienerCompletion.integral G N n).continuous.comp continuous_snd)
  refine Completion.induction_on₂ h k (isClosed_eq hc continuous_const) ?_
  intro q r
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨d, rfl⟩ := SeparationQuotient.surjective_mk r
  erw [OrderedWienerCompletion.integral_mk G N m c,
    OrderedWienerCompletion.integral_mk G N n d]
  exact inner_rawIntegral_of_ne N m n hmn c d

end PAM.OrderedWienerCompletionOrthogonality
