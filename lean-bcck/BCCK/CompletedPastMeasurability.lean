module

public import BCCK.FutureIntegralOrthogonality
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! # Actual representatives in the completed natural past

The actual augmentation contains every ambient null event. Thus a function
a.e. equal to a past-measurable function is itself past-measurable. This
supplies representative control without assuming right continuity or the
usual conditions for the filtration.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal symmDiff
noncomputable section
namespace BCCK.CompletedPastMeasurability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- All ambient null events in the actual augmented past preserve measurable representatives. -/
theorem measurable_of_ae_eq {E : Type*} [MeasurableSpace E] (s : ℝ) {f g : IsonormalConstruction.Sample ι → E}
    (hg : Measurable[TemporalNoise.filtration basis s] g)
    (hfg : f =ᵐ[IsonormalConstruction.law ι] g) :
    Measurable[TemporalNoise.filtration basis s] f := by
  intro U hU
  let D := (f ⁻¹' U) ∆ (g ⁻¹' U)
  have hnull : IsonormalConstruction.law ι D = 0 := by
    have he : ∀ᵐ ω ∂IsonormalConstruction.law ι, ω ∉ D := by
      filter_upwards [hfg] with ω hω
      simp only [D, mem_symmDiff, mem_preimage, hω, and_not_self, or_self, not_false_eq_true]
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using he
  have hm := TemporalNoise.measurableSet_filtration_of_null basis s D hnull
  have hset : f ⁻¹' U = (g ⁻¹' U) ∆ D := by
    ext ω
    simp only [D, mem_symmDiff, mem_preimage]
    tauto
  rw [hset]
  exact (hg hU).symmDiff hm

omit [CompleteSpace H] in
/-- A.e. strong past measurability of a real L² class controls its actual chosen representative. -/
theorem measurable_of_aestronglyMeasurable (s : ℝ)
    (Z : Lp ℝ 2 (IsonormalConstruction.law ι))
    (hZ : AEStronglyMeasurable[TemporalNoise.filtration basis s]
      (Z : IsonormalConstruction.Sample ι → ℝ) (IsonormalConstruction.law ι)) :
    Measurable[TemporalNoise.filtration basis s] (Z : IsonormalConstruction.Sample ι → ℝ) :=
  measurable_of_ae_eq basis s hZ.measurable_mk hZ.ae_eq_mk

/-- The entire actual future domain is orthogonal to all L² past classes, independently of representatives. -/
theorem future_pairing (s : ℝ≥0) (u : PredictableRowIntegral.Completed basis)
    (hu : u ∈ FutureIntegralOrthogonality.futureDomain basis s)
    (Z : Lp ℝ 2 (IsonormalConstruction.law ι))
    (hZ : AEStronglyMeasurable[TemporalNoise.filtration basis (s : ℝ)]
      (Z : IsonormalConstruction.Sample ι → ℝ) (IsonormalConstruction.law ι)) :
    (∫ ω, PredictableRowIntegral.integral basis u ω * Z ω ∂IsonormalConstruction.law ι) = 0 :=
  FutureIntegralOrthogonality.future_integral_pairing basis s u hu Z
    (measurable_of_aestronglyMeasurable basis (s : ℝ) Z hZ)

/-- The genuine original-law L² conditional expectation of a completed future integral is zero. -/
theorem future_condExpL2_zero (s : ℝ≥0) (u : PredictableRowIntegral.Completed basis)
    (hu : u ∈ FutureIntegralOrthogonality.futureDomain basis s) :
    condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (s : ℝ))
      (PredictableRowIntegral.integral basis u) = 0 := by
  let hm := (TemporalNoise.filtration basis).le (s : ℝ)
  let I := PredictableRowIntegral.integral basis u
  let C := condExpL2 ℝ ℝ hm I
  change C = 0
  apply Subtype.ext
  change (C : Lp ℝ 2 (IsonormalConstruction.law ι)) = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hc := aestronglyMeasurable_condExpL2 (E := ℝ) (𝕜 := ℝ) hm I
  have he := inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hm I
    (C : Lp ℝ 2 (IsonormalConstruction.law ι)) hc
  rw [he, PAM.L2Pairing.inner_eq_integral_mul]
  exact future_pairing basis s u hu C hc

end BCCK.CompletedPastMeasurability
