module

public import PAM.PredictableStep
public import PAM.IndependentL2
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finite random linear combinations in a real Hilbert space

All expectation exchanges below involve finite sums of products of arbitrary
L² scalar coefficients. No boundedness or separability assumption on the
ambient space is needed.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace PAM.FiniteHilbertEnergy

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual spatial vector of a finite scalar presentation. Sites or
vectors may repeat. -/
def vector (F : Finset ι) (v : ι → E) (H : ι → Ω → ℝ) (ω : Ω) : E :=
  ∑ j ∈ F, H j ω • v j

omit [MeasurableSpace Ω] in
/-- The squared spatial norm expands into its full finite covariance form. -/
theorem norm_vector_sq (F : Finset ι) (v : ι → E) (H : ι → Ω → ℝ) (ω : Ω) :
    ‖vector F v H ω‖ ^ 2 =
      ∑ j ∈ F, ∑ k ∈ F, inner ℝ (v j) (v k) * (H j ω * H k ω) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [vector, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [real_inner_comm (v k) (v j)]
  ring

/-- The spatial squared norm is integrable, by L² Hölder for each pair. -/
theorem integrable_norm_vector_sq (F : Finset ι) (v : ι → E) (H : ι → Ω → ℝ)
    (hH : ∀ j ∈ F, MemLp (H j) 2 μ) :
    Integrable (fun ω ↦ ‖vector F v H ω‖ ^ 2) μ := by
  simp_rw [norm_vector_sq]
  exact integrable_finsetSum F (fun j hj ↦ integrable_finsetSum F
    (fun k hk ↦ ((hH j hj).integrable_mul (hH k hk)).const_mul _))

/-- Expected spatial energy is the finite covariance matrix paired with the
coefficient second moments. All products are integrable before exchange. -/
theorem integral_norm_vector_sq (F : Finset ι) (v : ι → E) (H : ι → Ω → ℝ)
    (hH : ∀ j ∈ F, MemLp (H j) 2 μ) :
    (∫ ω, ‖vector F v H ω‖ ^ 2 ∂μ) =
      ∑ j ∈ F, ∑ k ∈ F, inner ℝ (v j) (v k) * (∫ ω, H j ω * H k ω ∂μ) := by
  simp_rw [norm_vector_sq]
  have hint j (hj : j ∈ F) k (hk : k ∈ F) :
      Integrable (fun ω ↦ inner ℝ (v j) (v k) * (H j ω * H k ω)) μ :=
    ((hH j hj).integrable_mul (hH k hk)).const_mul _
  rw [integral_finsetSum F (fun j hj ↦ integrable_finsetSum F
    (fun k hk ↦ hint j hj k hk))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum F
    (fun k hk ↦ hint j hj k hk)]
  exact Finset.sum_congr rfl (fun k hk ↦ integral_const_mul _ _)

/-- Finite spatial vectors with left-endpoint coefficients give actual
Hilbert-valued strongly predictable time-step processes. -/
theorem stronglyPredictable (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (F : Finset ι) (v : ι → E) (a b : ι → ℝ≥0) (H : ι → Ω → ℝ)
    (hH : ∀ j ∈ F, Measurable[𝓕 (a j)] (H j)) :
    IsStronglyPredictable 𝓕
      (fun t ω ↦ ∑ j ∈ F, PredictableStep.step (a j) (b j) (H j) t ω • v j) := by
  exact Finset.stronglyMeasurable_fun_sum F (fun j hj ↦
    (PredictableStep.stronglyPredictable_step 𝓕 (a j) (b j) (H j) (hH j hj)).smul_const _)

end PAM.FiniteHilbertEnergy
