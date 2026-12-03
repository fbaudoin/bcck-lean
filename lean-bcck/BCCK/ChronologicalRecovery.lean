module
public import BCCK.GivenChronologicalCreation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! # Recovering actual original chronological kernels from their Itô coefficients

The adjoint of the original chronological linear isometry is a genuine left
inverse. Consequently measurable and Bochner-integrable families of original
Itô coefficients recover measurable and integrable families of kernels on the
same given noise. No range, separability or coefficient identity is postulated.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.ChronologicalRecovery
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "I" => GivenChronologicalCreation.orderedIntegral D basis

/-- The actual Hilbert adjoint of the original ordered-integral isometry. -/
def recover (n : ℕ) : Lp ℝ 2 P →L[ℝ] K n := (I n).toContinuousLinearMap.adjoint

/-- Recovery retains EVERY original completed chronological kernel. -/
theorem recover_ordered (n : ℕ) (h : K n) : recover D basis n (I n h) = h := by
  have he := (ContinuousLinearMap.isometry_iff_adjoint_comp_self
    (I n).toContinuousLinearMap).mp (I n).isometry
  exact congrArg (fun L ↦ L h) he

variable {A : Type*} [MeasurableSpace A] (ν : Measure A)

/-- Strong measurability descends through the actual original isometry. -/
theorem stronglyMeasurable_of_ordered (n : ℕ) (u : A → K n)
    (hu : StronglyMeasurable (fun a ↦ I n (u a))) : StronglyMeasurable u := by
  have h := (recover D basis n).continuous.comp_stronglyMeasurable hu
  simpa only [Function.comp_apply, recover_ordered] using h

/-- Bochner integrability descends without a finite parameter measure. -/
theorem integrable_of_ordered (n : ℕ) (u : A → K n)
    (hu : Integrable (fun a ↦ I n (u a)) ν) : Integrable u ν := by
  have h := (recover D basis n).integrable_comp hu
  simpa only [Function.comp_apply, recover_ordered] using h

/-- Recovery commutes with the genuine Bochner integral of original coefficients. -/
theorem recover_integral (n : ℕ) (u : A → K n)
    (hu : Integrable (fun a ↦ I n (u a)) ν) :
    recover D basis n (∫ a, I n (u a) ∂ν) = ∫ a, u a ∂ν := by
  have h := (recover D basis n).integral_comp_comm hu
  simpa only [Function.comp_apply, recover_ordered] using h.symm

end BCCK.ChronologicalRecovery
