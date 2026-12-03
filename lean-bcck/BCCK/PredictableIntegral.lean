module

public import BCCK.PredictableDensity

/-! # Actual stochastic integral on conventional predictable L²

The proved predictable density places every conventional predictable field in
the physical domain of the independently constructed elementary integral.
The inverse of the actual physical isometry defines its unique integral.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.PredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Conventional predictable fields, with their actual physical range-membership evidence. -/
def intoRange : PredictableSigma.Space basis →ₗᵢ[ℝ]
    (PredictableRowIntegral.field basis).toLinearMap.range where
  toFun f := ⟨PredictableSigma.pullback basis f, PredictableDensity.predictable_in_range basis f⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (PredictableSigma.pullback basis) f g
  map_smul' r f := by
    apply Subtype.ext
    exact map_smul (PredictableSigma.pullback basis) r f
  norm_map' f := (PredictableSigma.pullback basis).norm_map f

/-- Actual lift into the one physical null completion of all genuine elementary rows. -/
def intoCompleted : PredictableSigma.Space basis →ₗᵢ[ℝ] PredictableRowIntegral.Completed basis :=
  (PredictableRowIntegral.field basis).equivRange.symm.toLinearIsometry.comp (intoRange basis)

/-- The lift retains the exact original physical L² field. -/
theorem physical_intoCompleted (f : PredictableSigma.Space basis) :
    PredictableRowIntegral.field basis (intoCompleted basis f) = PredictableSigma.pullback basis f := by
  have h := (PredictableRowIntegral.field basis).equivRange.apply_symm_apply (intoRange basis f)
  exact congrArg Subtype.val h

/-- The actual stochastic integral on all conventional predictable square-integrable fields. -/
def integral : PredictableSigma.Space basis →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  (PredictableRowIntegral.integral basis).comp (intoCompleted basis)

/-- Exact literal expected-square/physical-energy isometry. -/
theorem integral_energy (f : PredictableSigma.Space basis) :
    (∫ ω, integral basis f ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ p, ‖PredictableSigma.pullback basis f p‖ ^ 2
        ∂PredictableSigma.physicalMeasure := by
  have h := PredictableRowIntegral.integral_energy basis (intoCompleted basis f)
  rw [physical_intoCompleted] at h
  exact h

/-- Any physical elementary presentation gives exactly its originally constructed stochastic sum. -/
theorem integral_raw (f : PredictableSigma.Space basis) (x : PredictableRowIntegral.Raw basis)
    (h : PredictableSigma.pullback basis f = PredictableRowIntegral.physical basis x) :
    integral basis f = PredictableRowIntegral.stochastic basis x := by
  have he : intoCompleted basis f =
      ((SeparationQuotient.mk x : PredictableRowIntegral.NullQuotient basis) :
        PredictableRowIntegral.Completed basis) := by
    apply (PredictableRowIntegral.field basis).injective
    rw [physical_intoCompleted, PredictableRowIntegral.field_raw]
    exact h
  change PredictableRowIntegral.integral basis (intoCompleted basis f) = _
  rw [he, PredictableRowIntegral.integral_raw]

/-- Actual predictable-L² convergence gives actual L² convergence of stochastic integrals. -/
theorem tendsto_integral {K : Type*} {l : Filter K} (u : K → PredictableSigma.Space basis)
    (f : PredictableSigma.Space basis) (hu : Tendsto u l (𝓝 f)) :
    Tendsto (fun k ↦ integral basis (u k)) l (𝓝 (integral basis f)) :=
  (integral basis).continuous.continuousAt.tendsto.comp hu

end BCCK.PredictableIntegral
