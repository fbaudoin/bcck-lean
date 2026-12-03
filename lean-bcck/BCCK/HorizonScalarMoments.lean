module
public import BCCK.GivenScalarIntegral
public import BCCK.GivenWhiteScalarIntegral

/-! # Original scalar sections restricted to the source finite moment window -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section

namespace BCCK.HorizonScalarMoments
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {P : Measure Ω} (T : ℝ≥0) (U : (ℝ × Ω) × X → ℝ)

/-- The source field on the actual finite moment window, extended by zero. -/
def field (q : (ℝ × Ω) × X) : ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator
  (fun _ ↦ U q) q.1.1

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- The original joint representative is preserved on the whole source interval. -/
theorem field_eq (q : (ℝ × Ω) × X) (hq : q.1.1 ∈ Ioc (0 : ℝ) (T : ℝ)) :
    field T U q = U q := indicator_of_mem hq _

/-- The honest windowed representative is jointly measurable. -/
theorem measurable_field (hU : Measurable U) : Measurable (field T U) := by
  have he : field T U = ((fun q : (ℝ × Ω) × X ↦ q.1.1) ⁻¹' Ioc (0 : ℝ) (T : ℝ)).indicator U := by
    funext q
    rfl
  rw [he]
  exact hU.indicator (measurableSet_Ioc.preimage measurable_fst.fst)

variable (p M : ℝ) (hp : 0 < p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)

include hp hi in
omit [MeasurableSpace X] in
/-- A real source moment on the local window becomes a genuine section moment everywhere. -/
theorem integrable_moment (s : ℝ) (y : X) :
    Integrable (fun ω ↦ |field T U ((s,ω),y)| ^ p) P := by
  by_cases h : s ∈ Ioc (0 : ℝ) (T : ℝ)
  · simpa only [field, indicator_of_mem h] using hi s h y
  · simp only [field, indicator_of_notMem h, abs_zero, Real.zero_rpow hp.ne']
    exact integrable_zero _ _ _

include hp hM hb in
omit [MeasurableSpace X] in
/-- Zero extension preserves the actual uniform source moment constant. -/
theorem moment_le (s : ℝ) (y : X) :
    (∫ ω, |field T U ((s,ω),y)| ^ p ∂P) ≤ M := by
  by_cases h : s ∈ Ioc (0 : ℝ) (T : ℝ)
  · simpa only [field, indicator_of_mem h] using hb s h y
  · simpa only [field, indicator_of_notMem h, abs_zero, Real.zero_rpow hp.ne', integral_zero] using hM

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- Every finite-window section retains the actual original sample function. -/
theorem ae_field :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), ∀ ω y, field T U ((s,ω),y) = U ((s,ω),y) :=
  (ae_restrict_mem measurableSet_Ioc).mono (fun s hs ω y ↦ field_eq T U ((s,ω),y) hs)

/-- Original scalar coarse adaptation passes to the windowed representative. -/
theorem adapted_field {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [P.IsComplete] (D : IsonormalData.Data H Ω P) (μ : Measure X)
    (ha : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P) :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ field T U ((s,ω),y)) P := by
  filter_upwards [ha, ae_field T U] with s hs hf
  exact hs.mono (fun y hy ↦ hy.congr (Eventually.of_forall (fun ω ↦ (hf ω y).symm)))

end BCCK.HorizonScalarMoments
