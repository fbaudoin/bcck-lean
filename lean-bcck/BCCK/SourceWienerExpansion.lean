module

public import BCCK.HilbertWienerTransport
public import BCCK.GivenNoiseSigma

/-! # Unique Wiener expansion for the original full given noise information

The actual all-test source sigma algebra is used, on the unchanged original
sample space and law. Its proved L² correspondence supplies the hypotheses
of the constructed actual symmetric integrals; ambient unrelated randomness
is not asserted to have a Wiener expansion.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.SourceWienerExpansion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Every constructed integral is measurable in the original all-W source information, modulo P. -/
theorem aestronglyMeasurable_integral (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D]
      (HilbertWienerTransport.integral D basis n f) P := by
  have hm : HilbertWienerTransport.integral D basis n f ∈
      lpMeas ℝ ℝ (PAM.WienerChaosCompleteness.noiseSigma D.indexedNoise) 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (HilbertWienerTransport.aestronglyMeasurable_integral D basis n f)
  rw [← GivenNoiseSigma.noiseLpMeas_eq D basis] at hm
  exact mem_lpMeas_iff_aestronglyMeasurable.mp hm

/-- Every original all-W-measurable L² class has a unique actual L²-convergent symmetric expansion. -/
theorem existsUnique_expansion (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D] F P) :
    ∃! f : (n : ℕ) → HilbertWienerTransport.Kernel H n,
      HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F := by
  have hm : F ∈ lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr hF
  rw [GivenNoiseSigma.noiseLpMeas_eq D basis] at hm
  exact HilbertWienerTransport.existsUnique_expansion D basis F
    (mem_lpMeas_iff_aestronglyMeasurable.mp hm)

/-- The original unique symmetric kernels have the exact original factorial Parseval energy. -/
theorem existsUnique_kernels (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D] F P) :
    ∃! f : (n : ℕ) → HilbertWienerTransport.Kernel H n,
      HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F ∧
      HasSum (fun n ↦ (n.factorial : ℝ) * ‖f n‖ ^ 2) (‖F‖ ^ 2) := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_expansion D basis F hF
  exact ⟨f, ⟨hf, HilbertWienerTransport.hasSum_energy D basis f F hf⟩,
    fun g hg ↦ huniq g hg.1⟩

end BCCK.SourceWienerExpansion
