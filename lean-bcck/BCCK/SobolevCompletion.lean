module

public import PAM.IsometricCompletionTransport
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Hilbert completion of an admissible-test transform

This is the algebraic completion dependency of BCCK `def:Sobolev-space`.
The real vector space `E` is arbitrary and `J` must be an actual linear transform
into a complete real Hilbert space. No point evaluations or delta vectors occur.
Identifying `E` with the source's full admissible class `Λγ`, constructing its Riesz
transform, and proving the covariance integral identity remain separate obligations.
This module does not claim a formalization of that analytic identification.
-/

@[expose] public section

open UniformSpace
open scoped Topology

noncomputable section

namespace BCCK.SobolevCompletion

variable {E H : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The existing induced seminorm receives its compatible pulled-back inner product. -/
instance presentedInnerProductSpace (J : E →ₗ[ℝ] H) :
    InnerProductSpace ℝ (PAM.SimpleIntegralCompletion.Presented J) :=
  InnerProductSpace.induced (PAM.SimpleIntegralCompletion.rawIntegral J)

/-- The existing covariance-null quotient, without changing its equivalence relation. -/
abbrev NullQuotient (J : E →ₗ[ℝ] H) := PAM.SimpleIntegralCompletion.NullQuotient J

/-- The existing separated completion, now with its induced Hilbert structure. -/
abbrev Hilbert (J : E →ₗ[ℝ] H) := PAM.SimpleIntegralCompletion.Completed J

/-- Canonical map from the actual test space to its Hilbert completion. -/
def embed (J : E →ₗ[ℝ] H) : E →ₗ[ℝ] Hilbert J :=
  (Completion.toComplL : NullQuotient J →L[ℝ] Hilbert J).toLinearMap.comp
    (SeparationQuotient.mkCLM ℝ (PAM.SimpleIntegralCompletion.Presented J)).toLinearMap

/-- The completion retains exactly the inner product of the actual transform. -/
theorem inner_embed (J : E →ₗ[ℝ] H) (f g : E) :
    inner ℝ (embed J f) (embed J g) = inner ℝ (J f) (J g) := by
  change inner ℝ ((SeparationQuotient.mk f : NullQuotient J) : Hilbert J)
    ((SeparationQuotient.mk g : NullQuotient J) : Hilbert J) = _
  rw [Completion.inner_coe]
  rfl

/-- The Hilbert norm is precisely the transform energy. -/
theorem norm_embed_sq (J : E →ₗ[ℝ] H) (f : E) :
    ‖embed J f‖ ^ 2 = ‖J f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_embed, real_inner_self_eq_norm_sq]

/-- Exactly transform-null directions vanish, including nonzero raw null data. -/
theorem embed_eq_zero_iff (J : E →ₗ[ℝ] H) (f : E) :
    embed J f = 0 ↔ J f = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_embed_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Equality identifies precisely the null relation of the covariance form. -/
theorem embed_eq_embed_iff (J : E →ₗ[ℝ] H) (f g : E) :
    embed J f = embed J g ↔ ‖J (f - g)‖ ^ 2 = 0 := by
  rw [← sub_eq_zero, ← map_sub, embed_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero]

/-- Raw admissible tests are dense in their own Hilbert completion. -/
theorem denseRange_embed (J : E →ₗ[ℝ] H) : DenseRange (embed J) :=
  Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (Completion.continuous_coe _)

variable [CompleteSpace H]

/-- The actual transform extends through the same null quotient and completion. -/
def realization (J : E →ₗ[ℝ] H) : Hilbert J →ₗᵢ[ℝ] H :=
  PAM.IsometricCompletionTransport.completed J J (fun _ ↦ rfl)

/-- The extension agrees with the original transform on every actual test. -/
theorem realization_embed (J : E →ₗ[ℝ] H) (f : E) :
    realization J (embed J f) = J f :=
  PAM.IsometricCompletionTransport.completed_mk J J (fun _ ↦ rfl) f

/-- The realized space is precisely the closed transform image, without surjectivity assumed. -/
theorem range_realization (J : E →ₗ[ℝ] H) :
    Set.range (realization J) = closure (Set.range J) :=
  PAM.IsometricCompletionTransport.range_completed J J (fun _ ↦ rfl)

/-- The extension preserves the completed Hilbert pairing. -/
theorem inner_realization (J : E →ₗ[ℝ] H) (f g : Hilbert J) :
    inner ℝ (realization J f) (realization J g) = inner ℝ f g :=
  (realization J).inner_map_map f g

end BCCK.SobolevCompletion
