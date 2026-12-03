module

public import PAM.PredictableFieldLimit
public import PAM.MildSolution

/-!
# Scalar predictable fields from continuous adapted L² families

The family is turned into actual scalar representatives, retaining each
deterministic-time L² class and its uniform finite-horizon moment bound.
The construction supplies no mild identity by itself.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.PredictableFieldLimit

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (X : ℝ≥0 → V → Lp ℝ 2 μ)
variable (hX : ∀ x, Continuous (fun t ↦ X t x))
variable (hA : ∀ t x, AEStronglyMeasurable[
  SpatialNoiseFiltration.completedNatural N.W N.measurable μ t] (X t x) μ)
variable (hbound : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ x, ‖X t x‖ ^ 2 ≤ M)

/-- The actual predictable scalar field associated with a continuous adapted L² family. -/
def field : MildSolution.Field N := by
  have := N.gaussian.isProbabilityMeasure
  let u : ℝ≥0 → V → Ω → ℝ := fun t x ↦
    version (SpatialNoiseFiltration.completedNatural N.W N.measurable μ)
      (fun s ↦ X s x) (hX x) (fun s ↦ hA s x) t
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x
    exact stronglyPredictable_version _ _ _ _
  · intro t x
    exact memLp_version _ _ _ _ t
  · intro T
    rcases hbound T with ⟨M, hM, hb⟩
    refine ⟨M, hM, fun t ht x ↦ ?_⟩
    calc
      (∫ ω, (u t x ω) ^ 2 ∂μ) = ∫ ω, (X t x ω) ^ 2 ∂μ :=
        integral_congr_ae ((version_ae_eq _ _ _ _ t).fun_comp (fun a : ℝ ↦ a ^ 2))
      _ = ‖X t x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
        simp only [pow_two]
      _ ≤ M := hb t ht x

/-- Every scalar section agrees with the original L² family almost everywhere. -/
theorem field_value_ae_eq (t : ℝ≥0) (x : V) :
    (field N X hX hA hbound).value t x =ᵐ[μ] X t x := by
  have := N.gaussian.isProbabilityMeasure
  exact version_ae_eq _ _ _ _ t

/-- Repackaging the actual representatives into L² recovers precisely the original class. -/
theorem field_sectionLp_eq (t : ℝ≥0) (x : V) :
    (field N X hX hA hbound).sectionLp t x = X t x := by
  apply Lp.ext
  exact ((field N X hX hA hbound).sectionLp_ae_eq t x).trans
    (field_value_ae_eq N X hX hA hbound t x)

/-- The predictable representatives retain exactly the second moments of the L² classes. -/
theorem field_secondMoment (t : ℝ≥0) (x : V) :
    (∫ ω, ((field N X hX hA hbound).value t x ω) ^ 2 ∂μ) = ‖X t x‖ ^ 2 := by
  calc
    _ = ∫ ω, (X t x ω) ^ 2 ∂μ := integral_congr_ae
      ((field_value_ae_eq N X hX hA hbound t x).fun_comp (fun a : ℝ ↦ a ^ 2))
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]

end PAM.PredictableFieldLimit
