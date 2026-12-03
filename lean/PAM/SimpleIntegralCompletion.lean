module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
# Null quotient and completion of a simple integral

Once a simple integral has been defined as a linear map on actual elementary
fields, its L² seminorm supplies a separated quotient and an actual isometric
extension to the completion. This module constructs that extension. Identifying
the induced seminorm with a covariance formula, and proving that a presented
integral descends to actual fields, are separate obligations at application sites.
-/

@[expose] public section

open UniformSpace
open scoped Topology

namespace PAM.SimpleIntegralCompletion

noncomputable section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A type copy carrying the seminorm induced by a supplied linear integral.
Its elements retain all raw data, including zero-seminorm directions. -/
def Presented (_J : E →ₗ[ℝ] F) := E

instance presentedAddCommGroup (J : E →ₗ[ℝ] F) : AddCommGroup (Presented J) :=
  inferInstanceAs (AddCommGroup E)

instance presentedModule (J : E →ₗ[ℝ] F) : Module ℝ (Presented J) :=
  inferInstanceAs (Module ℝ E)

/-- The original integral on the type copy, before null directions are identified. -/
def rawIntegral (J : E →ₗ[ℝ] F) : Presented J →ₗ[ℝ] F := J

instance presentedSeminormedAddCommGroup (J : E →ₗ[ℝ] F) :
    SeminormedAddCommGroup (Presented J) :=
  SeminormedAddCommGroup.induced _ _ (rawIntegral J)

instance presentedNormedSpace (J : E →ₗ[ℝ] F) : NormedSpace ℝ (Presented J) :=
  NormedSpace.induced ℝ _ _ (rawIntegral J)

/-- The simple integral preserves the induced seminorm, before separation. -/
def rawIsometry (J : E →ₗ[ℝ] F) : Presented J →ₗᵢ[ℝ] F where
  __ := rawIntegral J
  norm_map' _ := rfl

/-- The intrinsic null quotient for the induced integral seminorm. -/
abbrev NullQuotient (J : E →ₗ[ℝ] F) := SeparationQuotient (Presented J)

/-- The original simple integral descends to an injective linear isometry on
the separated null quotient. -/
def quotientIntegral (J : E →ₗ[ℝ] F) : NullQuotient J →ₗᵢ[ℝ] F where
  __ := SeparationQuotient.liftCLM (rawIsometry J).toContinuousLinearMap
    (fun x y h ↦ dist_eq_zero.mp <| by
      change dist ((rawIsometry J) x) ((rawIsometry J) y) = 0
      rw [(rawIsometry J).isometry.dist_eq]
      exact Metric.inseparable_iff.mp h)
  norm_map' q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    rfl

/-- The quotient integral agrees with the original integral on every datum. -/
theorem quotientIntegral_mk (J : E →ₗ[ℝ] F) (x : Presented J) :
    quotientIntegral J (SeparationQuotient.mk x) = rawIntegral J x := rfl

/-- Two raw data define the same null class exactly when their actual integral
values agree. This follows from separation and the isometry, not a chosen
representative of the quotient. -/
theorem mk_eq_mk_iff (J : E →ₗ[ℝ] F) (x y : Presented J) :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔ rawIntegral J x = rawIntegral J y := by
  constructor
  · intro h
    exact congrArg (quotientIntegral J) h
  · intro h
    apply (quotientIntegral J).injective
    exact h

/-- Equality in the quotient is equivalent to zero squared integral distance. -/
theorem mk_eq_mk_iff_sq_norm_sub_eq_zero (J : E →ₗ[ℝ] F) (x y : Presented J) :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔
      ‖rawIntegral J (x - y)‖ ^ 2 = 0 := by
  rw [mk_eq_mk_iff, map_sub, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Actual completion of the separated simple-integrand space. -/
abbrev Completed (J : E →ₗ[ℝ] F) := Completion (NullQuotient J)

variable [CompleteSpace F]

/-- The integral on the completed simple space, taking actual values in the
complete target (in the stochastic application, real L²). -/
def integral (J : E →ₗ[ℝ] F) : Completed J →ₗᵢ[ℝ] F :=
  (quotientIntegral J).fromCompletion

/-- The completed integral extends the quotient integral. -/
theorem integral_coe (J : E →ₗ[ℝ] F) (x : NullQuotient J) :
    integral J (x : Completed J) = quotientIntegral J x :=
  (quotientIntegral J).fromCompletion_apply_coe x

/-- The completed integral extends each original simple datum. -/
theorem integral_mk (J : E →ₗ[ℝ] F) (x : Presented J) :
    integral J ((SeparationQuotient.mk x : NullQuotient J) : Completed J) =
      rawIntegral J x := by
  rw [integral_coe, quotientIntegral_mk]

/-- The completed integral preserves the norm exactly. -/
theorem norm_integral (J : E →ₗ[ℝ] F) (x : Completed J) : ‖integral J x‖ = ‖x‖ :=
  (integral J).norm_map x

/-- Every convergent approximation in the actual completion gives convergent
integral values in the complete target. No convergence is postulated for a
sequence in the target alone. -/
theorem tendsto_integral {ι : Type*} (J : E →ₗ[ℝ] F) {l : Filter ι}
    (u : ι → Completed J) (x : Completed J) (hu : Filter.Tendsto u l (𝓝 x)) :
    Filter.Tendsto (fun i ↦ integral J (u i)) l (𝓝 (integral J x)) :=
  (integral J).continuous.continuousAt.tendsto.comp hu

/-- Every completed integrand has actual simple approximations whose integrals
converge in the complete target. The approximating sequence is obtained from
density of the two canonical quotient/completion maps. -/
theorem exists_simple_approximation (J : E →ₗ[ℝ] F) (x : Completed J) :
    ∃ u : ℕ → Presented J,
      Filter.Tendsto
        (fun n ↦ ((SeparationQuotient.mk (u n) : NullQuotient J) : Completed J))
        Filter.atTop (𝓝 x) ∧
      Filter.Tendsto (fun n ↦ rawIntegral J (u n)) Filter.atTop (𝓝 (integral J x)) := by
  have hd : DenseRange
      (fun y : Presented J ↦ ((SeparationQuotient.mk y : NullQuotient J) : Completed J)) :=
    Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
      (Completion.continuous_coe _)
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose u hu using hv
  have hu' : Filter.Tendsto
      (fun n ↦ ((SeparationQuotient.mk (u n) : NullQuotient J) : Completed J))
      Filter.atTop (𝓝 x) :=
    ht.congr' (Filter.Eventually.of_forall (fun n ↦ (hu n).symm))
  refine ⟨u, hu', ?_⟩
  simpa only [integral_mk] using tendsto_integral J _ x hu'

/-- A continuous extension from the quotient is uniquely determined on the
whole completion, by density of the canonical embedding. -/
theorem integral_unique (J : E →ₗ[ℝ] F) (K : Completed J →L[ℝ] F)
    (hK : ∀ x : NullQuotient J, K (x : Completed J) = quotientIntegral J x) :
    K = (integral J).toContinuousLinearMap := by
  ext x
  exact Completion.induction_on x
    (isClosed_eq K.continuous (integral J).continuous)
    (fun y ↦ (hK y).trans (integral_coe J y).symm)

end

end PAM.SimpleIntegralCompletion
