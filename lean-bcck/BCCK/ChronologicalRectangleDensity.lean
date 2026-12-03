module
public import BCCK.GivenChronologicalCreation
/-! # Dense original chronological rectangle kernels

Every finite original kernel sum retains its literal rectangle presentation.
Continuity then proves extensionality on the actual original completed kernel,
using its proved covariance-null completion rather than a density assumption.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ChronologicalRectangleDensity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data H Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "K" => GivenChronologicalCreation.Kernel D basis

/-- The genuine original completion map retains every finite rectangle sum. -/
theorem kernelEquivalence_mk (n : ℕ) (c : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ) :
    GivenChronologicalCreation.kernelEquivalence D basis n
      ((SeparationQuotient.mk c : PAM.OrderedWienerCompletion.NullQuotient G N n) :
        PAM.OrderedWienerCompletion.Domain G N n) =
      c.sum (fun r a ↦ a • GivenChronologicalCreation.kernelRectangle D basis n r) := by
  classical
  apply Subtype.ext
  change GivenChronologicalCreation.tensor D basis n _ = _
  erw [GivenChronologicalCreation.tensor_mk]
  simp only [GivenChronologicalCreation.raw, Finsupp.linearCombination_apply,
    Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
    GivenChronologicalCreation.kernelRectangle_val]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Continuous linear maps on the original kernel agree if they agree on all rectangles. -/
theorem ext_rectangles (n : ℕ) (L R : K n →L[ℝ] Y)
    (h : ∀ r, L (GivenChronologicalCreation.kernelRectangle D basis n r) =
      R (GivenChronologicalCreation.kernelRectangle D basis n r)) : L = R := by
  classical
  apply ContinuousLinearMap.ext
  intro k
  obtain ⟨g, rfl⟩ := (GivenChronologicalCreation.kernelEquivalence D basis n).surjective k
  refine Completion.induction_on g
    (isClosed_eq
      (L.continuous.comp (GivenChronologicalCreation.kernelEquivalence D basis n).continuous)
      (R.continuous.comp (GivenChronologicalCreation.kernelEquivalence D basis n).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [kernelEquivalence_mk]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [map_smul]
  exact congrArg
    (fun y ↦ (show PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ from c) r • y) (h r)
end BCCK.ChronologicalRectangleDensity
