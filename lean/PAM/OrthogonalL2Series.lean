module

public import PAM.L2Pairing

/-!
# Exact energy of an unconditional orthogonal L² series

This is a Hilbert-space summation lemma. Its orthogonality hypothesis must be
proved for the actual stochastic terms before applying it to a solution.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

noncomputable section

namespace PAM.OrthogonalL2Series

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pairing a convergent orthogonal series with one term selects its energy. -/
theorem inner_sum_term (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hs : HasSum X S) (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0) (i : ι) :
    inner ℝ S (X i) = ‖X i‖ ^ 2 := by
  have hp := (innerSL ℝ (X i)).hasSum hs
  have he : (∑' j, inner ℝ (X i) (X j)) = inner ℝ (X i) (X i) :=
    tsum_eq_single i (fun j hj ↦ ho i j (Ne.symm hj))
  have hval : inner ℝ (X i) S = inner ℝ (X i) (X i) := by
    simpa only [innerSL_apply_apply] using hp.tsum_eq.symm.trans he
  rw [real_inner_comm, hval, real_inner_self_eq_norm_sq]

/-- The exact energy series converges to the energy of the actual L² sum. -/
theorem hasSum_norm_sq (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hs : HasSum X S) (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0) :
    HasSum (fun i ↦ ‖X i‖ ^ 2) (‖S‖ ^ 2) := by
  have hp := (innerSL ℝ S).hasSum hs
  simpa only [innerSL_apply_apply, inner_sum_term X S hs ho,
    real_inner_self_eq_norm_sq] using hp

/-- Parseval equality for an actual orthogonal series, with no completeness assumption. -/
theorem norm_sq_eq_tsum (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hs : HasSum X S) (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0) :
    ‖S‖ ^ 2 = ∑' i, ‖X i‖ ^ 2 :=
  (hasSum_norm_sq X S hs ho).tsum_eq.symm

/-- The scalar second-moment series is genuinely summable and has its exact value. -/
theorem hasSum_secondMoment (X : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hs : HasSum X S) (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0) :
    HasSum (fun i ↦ ∫ ω, (X i ω) ^ 2 ∂μ) (∫ ω, (S ω) ^ 2 ∂μ) := by
  have he (Z : Lp ℝ 2 μ) : (∫ ω, (Z ω) ^ 2 ∂μ) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
    simp only [pow_two]
  simpa only [he] using hasSum_norm_sq X S hs ho

end PAM.OrthogonalL2Series
