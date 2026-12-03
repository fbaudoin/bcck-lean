module
public import BCCK.GivenChronologicalCreation

/-! # Actual all-order original chronological rectangle integrals

The completed ordered integral and full multiple integral retain the literal
original increment word, including scalar order zero. No finite-product law
or stochastic creation identity is supplied as a premise.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChronologicalRectangleIntegral
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise

/-- Every original completed ordered rectangle retains its literal original increment word. -/
theorem ordered_rectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalCreation.orderedIntegral D basis n
      (GivenChronologicalCreation.kernelRectangle D basis n r) =ᵐ[P]
        PAM.OrderedWienerRectangles.word N r.left r.right r.site n := by
  change PAM.OrderedWienerCompletion.integral G N n
    ((GivenChronologicalCreation.kernelEquivalence D basis n).symm
      (GivenChronologicalCreation.kernelEquivalence D basis n
        (PAM.OrderedWienerRows.prefixKernel G N n r))) =ᵐ[P] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  unfold PAM.OrderedWienerRows.prefixKernel
  erw [PAM.OrderedWienerCompletion.integral_mk]
  simp only [PAM.OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_single, one_smul]
  exact PAM.OrderedWienerLinear.wordLp_ae_eq N r.left r.right r.ordered r.separated n r.site

omit [CompleteSpace H] in
/-- The actual empty original pure tensor has exactly scalar unit symmetrization. -/
theorem projection_zero (g : Fin 0 → T) :
    HilbertSymmetrization.projection T 0 (pureHilbert T g) =
      PAM.OrderedWienerFull.scalarKernel T 1 := by
  apply Subtype.ext
  change average T 0 (pureHilbert T g) = PAM.OrderedWienerFull.embedScalar T 1
  exact (average_eq_self T
    ⟨pureHilbert T g, PAM.OrderedWienerFull.mem_symmetric_zero T _⟩).trans (by rfl)

/-- Every full original chronological rectangle integral equals its actual
original increment word. -/
theorem multiple_rectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    MultipleWienerIntegral.integral D basis n (GivenChronologicalCreation.rectangle n r) =ᵐ[P]
      PAM.OrderedWienerRectangles.word N r.left r.right r.site n := by
  cases n with
  | zero =>
    change HilbertWienerTransport.integral D basis 0 (HilbertSymmetrization.projection T 0
      (pureHilbert T (fun i : Fin 0 ↦
        ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)))) =ᵐ[P] _
    rw [projection_zero]
    exact HilbertWienerTransport.integral_zero_ae D basis 1
  | succ n =>
    have h := GivenChronologicalCreation.multiple_integral D basis (n + 1) (Nat.succ_pos n)
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)
    rw [GivenChronologicalCreation.kernelRectangle_val] at h
    rw [h]
    exact ordered_rectangle_ae D basis (n + 1) r

end BCCK.ChronologicalRectangleIntegral
