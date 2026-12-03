module

public import PAM.SimpleIntegralCompletion

/-!
# Transport from an existing induced-seminorm completion

An equally normed linear realization descends through exactly the existing
null quotient and extends onto the closure of its elementary image.
-/

@[expose] public section

open UniformSpace
open scoped Topology

namespace PAM.IsometricCompletionTransport

noncomputable section

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

variable (J : E →ₗ[ℝ] F) (K : E →ₗ[ℝ] H) (hn : ∀ x, ‖K x‖ = ‖J x‖)

/-- The second realization on the original induced-seminorm type copy. -/
def presented : SimpleIntegralCompletion.Presented J →ₗᵢ[ℝ] H where
  __ := K
  norm_map' := hn

/-- Descent through the original covariance-null quotient. -/
def quotient : SimpleIntegralCompletion.NullQuotient J →ₗᵢ[ℝ] H where
  __ := SeparationQuotient.liftCLM (presented J K hn).toContinuousLinearMap
    (fun x y h ↦ dist_eq_zero.mp <| by
      change dist ((presented J K hn) x) ((presented J K hn) y) = 0
      rw [(presented J K hn).isometry.dist_eq]
      exact Metric.inseparable_iff.mp h)
  norm_map' q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hn x

omit [CompleteSpace H] in
/-- Agreement on the original simple data. -/
theorem quotient_mk (x : SimpleIntegralCompletion.Presented J) :
    quotient J K hn (SeparationQuotient.mk x) = K x := rfl

/-- Isometric extension from the existing completion, not a new domain. -/
def completed : SimpleIntegralCompletion.Completed J →ₗᵢ[ℝ] H :=
  (quotient J K hn).fromCompletion

/-- Agreement of the completed realization with every original simple datum. -/
theorem completed_mk (x : SimpleIntegralCompletion.Presented J) :
    completed J K hn ((SeparationQuotient.mk x : SimpleIntegralCompletion.NullQuotient J) :
      SimpleIntegralCompletion.Completed J) = K x := by
  rw [completed, LinearIsometry.fromCompletion_apply_coe, quotient_mk]

omit [CompleteSpace H] in
include hn in
/-- Covariance-null equality is exactly equality in the second realization. -/
theorem mk_eq_mk_iff (x y : SimpleIntegralCompletion.Presented J) :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔ K x = K y := by
  constructor
  · intro h
    exact congrArg (quotient J K hn) h
  · intro h
    exact (quotient J K hn).injective h

/-- Completeness of the source forces the realized image to be closed. -/
theorem isClosed_range : IsClosed (Set.range (completed J K hn)) :=
  (completed J K hn).isometry.isUniformInducing.isComplete_range.isClosed

/-- The image is precisely the closure of the original elementary image. -/
theorem range_completed : Set.range (completed J K hn) = closure (Set.range K) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine Completion.induction_on x
      (isClosed_closure.preimage (completed J K hn).continuous) ?_
    intro q
    obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [completed_mk]
    exact subset_closure ⟨e, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨x, rfl⟩
      exact ⟨((SeparationQuotient.mk x : SimpleIntegralCompletion.NullQuotient J) :
        SimpleIntegralCompletion.Completed J), completed_mk J K hn x⟩
    · exact isClosed_range J K hn

/-- Actual linear isometric equivalence onto the closed realized image. -/
def equivRange : SimpleIntegralCompletion.Completed J ≃ₗᵢ[ℝ]
    LinearMap.range (completed J K hn).toLinearMap :=
  (completed J K hn).equivRange

end

end PAM.IsometricCompletionTransport
