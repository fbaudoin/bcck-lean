module
public import BCCK.PredictableChronology
public import BCCK.GaussianGradientNoiseMeasurability

/-! # Every original predictable field uses only original noise information

Literal chronological rectangle fields are genuine original homogeneous rows.
Their actual completion density and every-predictable chronological expansion
place the SAME random temporal reading in original noise-generated vector L².
No ambient-noise completeness or supplied chaos representation is assumed.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped TensorProduct Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.PredictableVectorNoise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "𝓣" => TemporalNoise.Space H

/-- A literal original chronological rectangle is an actual source-noise vector row. -/
theorem rectangle_mem (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    ChronologicalTemporalField.field D basis n
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r) ∈
        WienerVectorNoise.Space D := by
  rw [ChronologicalTemporalField.field_rectangle]
  have hr := WienerVectorNoise.field_mem D basis n
    ((ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n) ⊗ₜ[ℝ]
      HilbertSymmetrization.projection 𝓣 n (GivenChronologicalCreation.rectangle n r) :
        𝓣 ⊗[ℝ] HilbertWienerTransport.Kernel H n) : WienerDivergenceRows.Rows (H := H) n)
  rw [WienerDivergenceRows.field_tmul] at hr
  exact hr

/-- Actual chronological completion preserves the original vector-noise subspace. -/
theorem chronological_mem (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :
    ChronologicalTemporalField.field D basis n h ∈ WienerVectorNoise.Space D := by
  classical
  let M := (WienerVectorNoise.Space D).comap
    (ChronologicalTemporalField.field D basis n).toLinearMap
  have hM : IsClosed (M : Set (GivenChronologicalCreation.Kernel D basis (n + 1))) :=
    (GaussianGradientNoiseMeasurability.isClosed_space D).preimage
      (ChronologicalTemporalField.field D basis n).continuous
  change h ∈ M
  obtain ⟨k, rfl⟩ := (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).surjective h
  refine Completion.induction_on k
    (hM.preimage (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).continuous) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  let c₀ : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ := c
  have he : GivenChronologicalCreation.kernelEquivalence D basis (n + 1)
      ((SeparationQuotient.mk c : PAM.OrderedWienerCompletion.NullQuotient
        HilbertNoisePresentation.unitMass D.indexedNoise (n + 1)) :
          PAM.OrderedWienerCompletion.Domain
            HilbertNoisePresentation.unitMass D.indexedNoise (n + 1)) =
      ∑ r ∈ c₀.support, c₀ r • GivenChronologicalCreation.kernelRectangle D basis (n + 1) r := by
    apply Subtype.ext
    change GivenChronologicalCreation.tensor D basis (n + 1) _ = _
    rw [GivenChronologicalCreation.tensor_mk]
    simp only [GivenChronologicalCreation.raw, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, Submodule.coe_smul, GivenChronologicalCreation.kernelRectangle_val, c₀]
  rw [he]
  apply M.sum_mem
  intro r hr
  exact M.smul_mem (c₀ r) (rectangle_mem D basis n r)

include basis in
/-- EVERY original predictable L² class has an original-noise-measurable temporal reading. -/
theorem reading_mem (u : GivenChronologicalCreation.Target D) :
    ChronologicalDivergenceSeries.reading D u ∈ WienerVectorNoise.Space D := by
  obtain ⟨h, _, hs⟩ := PredictableChronology.exists_expansion D basis u
  have hi := (ChronologicalDivergenceSeries.reading D).toContinuousLinearMap.hasSum hs
  apply (GaussianGradientNoiseMeasurability.isClosed_space D).mem_of_tendsto hi
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro n hn
  exact chronological_mem D basis n (h n)

include basis in
/-- In particular the actual temporal reading is AE strongly measurable in all original W tests. -/
theorem aestronglyMeasurable_reading (u : GivenChronologicalCreation.Target D) :
    AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D]
      (ChronologicalDivergenceSeries.reading D u) P :=
  mem_lpMeas_iff_aestronglyMeasurable.mp (reading_mem D basis u)

end BCCK.PredictableVectorNoise
