module
public import BCCK.RestartShiftedIncrements
public import PAM.ElementaryHorizon

/-! Additive translation for the actual original intrinsic stochastic integrands. -/

@[expose] public section
open MeasureTheory Set Filter PAM
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartIntrinsicLag

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data H Ω P) (a : ℝ≥0)
    {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise

include basis in
theorem coefficient_measurable (A : IntrinsicSimpleIntegral.Atom N') :
    Measurable[SpatialNoiseFiltration.completedNatural (N).W (N).measurable P (a + A.left)]
      A.coefficient := by
  have h := A.measurable
  rw [← IsonormalFiltration.filtration_eq (D') basis] at h
  rw [← IsonormalFiltration.filtration_eq D basis]
  exact h.mono (RestartNoiseShift.filtration_le D a A.left) le_rfl

/-- Actual shifted atom on the original clock and original noise. -/
def atom (A : IntrinsicSimpleIntegral.Atom N') : IntrinsicSimpleIntegral.Atom N where
  left := a + A.left
  right := a + A.right
  ordered := add_le_add_right A.ordered a
  site := A.site
  coefficient := A.coefficient
  measurable := coefficient_measurable D a basis A
  memLp := A.memLp

/-- Actual finite stochastic integrands translated without resetting the sample. -/
def raw : IntrinsicSimpleIntegral.Raw N' →ₗ[ℝ] IntrinsicSimpleIntegral.Raw N :=
  Finsupp.linearCombination ℝ (fun A ↦ Finsupp.single (atom D a basis A) (1 : ℝ))

private theorem equiv_atomVector (D₀ : IsonormalData.Data H Ω P)
    (A : IntrinsicSimpleIntegral.Atom D₀.indexedNoise) :
    E (ElementarySpatialField.atomVector G D₀.indexedNoise A) = A.site := by
  rw [ElementarySpatialField.atomVector, HilbertNoisePresentation.mass_eq_one, inv_one, one_smul]
  change HilbertNoisePresentation.realization basis (SpatialCovarianceHilbert.embed _
    (SpatialCovarianceHilbert.single _ A.site 1)) = A.site
  rw [HilbertNoisePresentation.realization_embed]
  change (Finsupp.single A.site (1 : ℝ)).sum (fun w c ↦ c • w) = _
  simp

theorem atomField_at (A : IntrinsicSimpleIntegral.Atom N') (t : ℝ≥0) (ω : Ω) :
    E (ElementarySpatialField.atomField G N (atom D a basis A) t ω) =
      if a < t then E (ElementarySpatialField.atomField G N' A (t-a) ω) else 0 := by
  simp only [ElementarySpatialField.atomField,map_smul,equiv_atomVector,atom]
  have hmem : t ∈ Ioc (a+A.left) (a+A.right) ↔ t-a ∈ Ioc A.left A.right := by
    simp only [mem_Ioc,lt_tsub_iff_right,tsub_le_iff_right,add_comm A.left a,add_comm A.right a]
  by_cases ht : a < t
  · by_cases hh : t ∈ Ioc (a+A.left) (a+A.right)
    · simp [PredictableStep.step,ht,hh,hmem.mp hh]
    · simp [PredictableStep.step,ht,hh,hmem.not.mp hh]
  · have hn : t ∉ Ioc (a+A.left) (a+A.right) := by
      intro h
      exact ht ((le_add_of_nonneg_right (show 0 ≤ A.left from zero_le)).trans_lt h.1)
    simp [PredictableStep.step,ht,hn]

/-- Stochastic evaluation of every genuine intrinsic translated atom agrees almost surely. -/
theorem atomIntegral_ae (A : IntrinsicSimpleIntegral.Atom N') :
    IntrinsicSimpleIntegral.atomIntegral N (atom D a basis A) =ᵐ[P]
      IntrinsicSimpleIntegral.atomIntegral N' A := by
  have hR := RestartShiftedIncrements.indexed_ae D a A.right A.site
  have hL := RestartShiftedIncrements.indexed_ae D a A.left A.site
  filter_upwards [hR,hL] with ω hR hL
  simp only [IntrinsicSimpleIntegral.atomIntegral,atom,hR,hL]
  ring

theorem rawField_at (r : IntrinsicSimpleIntegral.Raw N') (t : ℝ≥0) (ω : Ω) :
    E (ElementarySpatialField.fieldMap G N (raw D a basis r) t ω) =
      if a < t then E (ElementarySpatialField.fieldMap G N' r (t-a) ω) else 0 := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq =>
    simp only [map_add,Pi.add_apply,hr,hq]
    split <;> simp
  | single A c =>
    simp only [raw,ElementarySpatialField.fieldMap,Finsupp.linearCombination_single,one_smul,
      Pi.smul_apply,map_smul]
    rw [atomField_at]
    split <;> simp

theorem rawIntegral_ae (r : IntrinsicSimpleIntegral.Raw N') :
    IntrinsicSimpleIntegral.rawIntegralMap N (raw D a basis r) =ᵐ[P]
      IntrinsicSimpleIntegral.rawIntegralMap N' r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq =>
    simpa only [map_add] using hr.add hq
  | single A c =>
    simp only [raw,IntrinsicSimpleIntegral.rawIntegralMap,Finsupp.linearCombination_single,map_smul,one_smul]
    exact (atomIntegral_ae D a basis A).const_smul c

end BCCK.RestartIntrinsicLag
