module
public import BCCK.ChronologicalDivergenceSeries
public import PAM.OrderedWienerChronologicalDensity
/-! # Actual chronological preimages of every positive original scalar chaos

Proved original chronological symmetric-tensor density, on the unchanged
probability space, constructs true chronological kernels with the same scalar
integrals and exact original factorial energy. No preimage is assumed.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.ChronologicalPreimage
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
open FiniteWienerPolynomials

/-- Every positive symmetric kernel has an actual original chronological scalar preimage. -/
theorem exists_kernel (n : ℕ) (f : HilbertWienerTransport.Kernel H (n + 1)) :
    ∃ h : GivenChronologicalCreation.Kernel D basis (n + 1),
      (ChronologicalDivergence.output D basis n h).val =
        HilbertWienerTransport.integral D basis (n + 1) f := by
  obtain ⟨k, hk⟩ := PAM.OrderedWienerChronologicalDensity.exists_ordered_preimage G N
    (Nat.succ_pos n) (HilbertWienerTransport.kernelEquivalence D basis (n + 1) f)
  refine ⟨GivenChronologicalCreation.kernelEquivalence D basis (n + 1) k, ?_⟩
  rw [ChronologicalDivergenceSeries.output_val, GivenChronologicalCreation.integral_lift]
  change PAM.OrderedWienerCompletion.integral G N (n + 1)
    ((GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).symm
      (GivenChronologicalCreation.kernelEquivalence D basis (n + 1) k)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  change _ = PAM.OrderedWienerFull.integral G N (n + 1)
    (HilbertWienerTransport.kernelEquivalence D basis (n + 1) f)
  have he : PAM.OrderedWienerIntegral.symmetricTensor G N (n + 1) k =
      HilbertWienerTransport.kernelEquivalence D basis (n + 1) f := Subtype.ext hk
  rw [← he, PAM.OrderedWienerFull.integral_symmetricTensor G N (n + 1) (Nat.succ_pos n)]

/-- An actual original chronological preimage, chosen after proving existence. -/
def kernel (n : ℕ) (f : HilbertWienerTransport.Kernel H (n + 1)) :
    GivenChronologicalCreation.Kernel D basis (n + 1) := (exists_kernel D basis n f).choose

/-- The constructed preimage retains the same original scalar multiple integral. -/
theorem output_kernel (n : ℕ) (f : HilbertWienerTransport.Kernel H (n + 1)) :
    (ChronologicalDivergence.output D basis n (kernel D basis n f)).val =
      HilbertWienerTransport.integral D basis (n + 1) f :=
  (exists_kernel D basis n f).choose_spec

/-- Original chronological preimages have exactly the original factorial energy. -/
theorem norm_kernel_sq (n : ℕ) (f : HilbertWienerTransport.Kernel H (n + 1)) :
    ‖kernel D basis n f‖ ^ 2 = ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 := by
  rw [← ChronologicalDivergenceSeries.norm_output D basis n]
  change ‖(ChronologicalDivergence.output D basis n (kernel D basis n f)).val‖ ^ 2 = _
  rw [output_kernel, HilbertWienerTransport.norm_integral_sq]

end BCCK.ChronologicalPreimage
