module
public import BCCK.SpacetimeNoiseClock
public import BCCK.GivenPredictableIntegral
public import PAM.ElementaryHorizon

/-! # Dilation of arbitrary intrinsic elementary predictable fields -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open PAM

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SpacetimeIntrinsicClock

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "D'" => IsonormalTimeTransport.data D
  (SpacetimeNoiseDilation.isometry (a : ℝ) (NNReal.coe_pos.mpr ha) J)
local notation "L" => fun h ↦ (Real.sqrt (a : ℝ))⁻¹ • J h
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise

omit [P.IsComplete] in
private theorem indexed_clock (t : ℝ≥0) (h : H) (ω : Ω) :
    (N').W t h ω = (N).W (a * t) (L h) ω := by
  change D.W (SpacetimeNoiseDilation.isometry (a : ℝ) (NNReal.coe_pos.mpr ha) J
    (ElementaryTemporalIntegral.interval 0 t h)) ω =
      D.W (ElementaryTemporalIntegral.interval 0 (a * t) (L h)) ω
  rw [SpacetimeNoiseDilation.isometry_interval a ha J, mul_zero]

include basis in
/-- The clock transports the original left-endpoint measurability for arbitrary coefficients. -/
theorem coefficient_measurable (A : IntrinsicSimpleIntegral.Atom N') :
    Measurable[SpatialNoiseFiltration.completedNatural (N).W (N).measurable P (a * A.left)]
      A.coefficient := by
  have h := A.measurable
  rw [← IsonormalFiltration.filtration_eq (D') basis] at h
  rw [← IsonormalFiltration.filtration_eq D basis]
  exact h.mono (SpacetimeNoiseDilation.filtration_le_scaled a ha J D A.left) le_rfl

/-- An arbitrary intrinsic atom transported to the original clock and noise. -/
def scaledAtom (A : IntrinsicSimpleIntegral.Atom N') : IntrinsicSimpleIntegral.Atom N where
  left := a * A.left
  right := a * A.right
  ordered := mul_le_mul_of_nonneg_left A.ordered (zero_le : 0 ≤ a)
  site := L A.site
  coefficient := A.coefficient
  measurable := coefficient_measurable D a ha J basis A
  memLp := A.memLp

/-- Transport a finite intrinsic presentation, with its original real weights. -/
def scaledRaw : IntrinsicSimpleIntegral.Raw N' →ₗ[ℝ] IntrinsicSimpleIntegral.Raw N :=
  Finsupp.linearCombination ℝ (fun A ↦ Finsupp.single (scaledAtom D a ha J basis A) (1 : ℝ))

private theorem equiv_atomVector (D₀ : IsonormalData.Data H Ω P)
    (A : IntrinsicSimpleIntegral.Atom D₀.indexedNoise) :
    E (ElementarySpatialField.atomVector G D₀.indexedNoise A) = A.site := by
  rw [ElementarySpatialField.atomVector, HilbertNoisePresentation.mass_eq_one, inv_one, one_smul]
  change HilbertNoisePresentation.realization basis (SpatialCovarianceHilbert.embed _
    (SpatialCovarianceHilbert.single _ A.site 1)) = A.site
  rw [HilbertNoisePresentation.realization_embed]
  change (Finsupp.single A.site (1 : ℝ)).sum (fun w c ↦ c • w) = _
  simp

/-- The original physical field at the scaled time is the normalized spatial image. -/
theorem atomField_scaled (A : IntrinsicSimpleIntegral.Atom N') (t : ℝ≥0) (ω : Ω) :
    E (ElementarySpatialField.atomField G N (scaledAtom D a ha J basis A) (a * t) ω) =
      L (E (ElementarySpatialField.atomField G N' A t ω)) := by
  simp only [ElementarySpatialField.atomField, map_smul, equiv_atomVector, scaledAtom]
  have hmem : a * t ∈ Ioc (a * A.left) (a * A.right) ↔ t ∈ Ioc A.left A.right := by
    simp only [mem_Ioc, mul_lt_mul_iff_of_pos_left ha, mul_le_mul_iff_of_pos_left ha]
  rw [smul_comm (Real.sqrt (a : ℝ))⁻¹]
  by_cases h : t ∈ Ioc A.left A.right <;> simp [PredictableStep.step, h, hmem]

/-- The original raw stochastic atom agrees pointwise after transport. -/
theorem atomIntegral_scaled (A : IntrinsicSimpleIntegral.Atom N') (ω : Ω) :
    IntrinsicSimpleIntegral.atomIntegral N (scaledAtom D a ha J basis A) ω =
      IntrinsicSimpleIntegral.atomIntegral N' A ω := by
  simp only [IntrinsicSimpleIntegral.atomIntegral, scaledAtom]
  rw [indexed_clock D a ha J A.right A.site ω, indexed_clock D a ha J A.left A.site ω]

/-- Transport commutes pointwise with the physical fields of all finite presentations. -/
theorem rawField_scaled_at (r : IntrinsicSimpleIntegral.Raw N') (t : ℝ≥0) (ω : Ω) :
    E (ElementarySpatialField.fieldMap G N (scaledRaw D a ha J basis r) (a * t) ω) =
      L (E (ElementarySpatialField.fieldMap G N' r t ω)) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq =>
    simp only [map_add, Pi.add_apply, smul_add, hr, hq]
  | single A c =>
    simp only [scaledRaw, ElementarySpatialField.fieldMap,
      Finsupp.linearCombination_single, one_smul, Pi.smul_apply, map_smul]
    rw [smul_comm (Real.sqrt (a : ℝ))⁻¹]
    exact congrArg (fun h : H ↦ c • h) (atomField_scaled D a ha J basis A t ω)

/-- The same transport as a pullback by the inverse clock on the entire half-line. -/
theorem rawField_scaled (r : IntrinsicSimpleIntegral.Raw N') (t : ℝ≥0) (ω : Ω) :
    E (ElementarySpatialField.fieldMap G N (scaledRaw D a ha J basis r) t ω) =
      L (E (ElementarySpatialField.fieldMap G N' r (a⁻¹ * t) ω)) := by
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using
    rawField_scaled_at D a ha J basis r (a⁻¹ * t) ω

local notation "μ" => HilbertStepEnergy.timeMeasure.prod P
local notation "C" => fun q : ℝ≥0 × Ω ↦ (a⁻¹ * q.1, q.2)

/-- The real product-L² representatives obey the same clock identity almost everywhere. -/
theorem rawLp_ae_scaled (hclock : QuasiMeasurePreserving C μ μ)
    (r : IntrinsicSimpleIntegral.Raw N') :
    (fun q ↦ E (ElementaryPredictableLp.rawLp G N (scaledRaw D a ha J basis r) q)) =ᵐ[μ]
      (fun q ↦ L (E (ElementaryPredictableLp.rawLp G N' r (C q)))) := by
  have hleft := ElementaryPredictableLp.rawLp_ae_eq G N (scaledRaw D a ha J basis r)
  have hright := hclock.ae_eq_comp (ElementaryPredictableLp.rawLp_ae_eq G N' r)
  filter_upwards [hleft, hright] with q hq hq'
  rw [hq]
  change ElementaryPredictableLp.rawLp G N' r (C q) =
    ElementarySpatialField.fieldMap G N' r (a⁻¹ * q.1) q.2 at hq'
  rw [hq']
  exact rawField_scaled D a ha J basis r q.1 q.2

/-- Transport commutes pointwise with the raw Itô integral of every presentation. -/
theorem rawIntegral_scaled (r : IntrinsicSimpleIntegral.Raw N') :
    IntrinsicSimpleIntegral.rawIntegralMap N (scaledRaw D a ha J basis r) =
      IntrinsicSimpleIntegral.rawIntegralMap N' r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq => simp only [map_add, hr, hq]
  | single A c =>
    simp only [scaledRaw, IntrinsicSimpleIntegral.rawIntegralMap,
      Finsupp.linearCombination_single, one_smul, map_smul]
    exact congrArg (fun f : Ω → ℝ ↦ c • f) (funext (atomIntegral_scaled D a ha J basis A))

/-- The actual intrinsic (L^2) integral commutes with elementary transport. -/
theorem integralMap_scaled (r : IntrinsicSimpleIntegral.Raw N') :
    IntrinsicSimpleIntegral.integralMap N (scaledRaw D a ha J basis r) =
      IntrinsicSimpleIntegral.integralMap N' r := by
  apply Lp.ext
  exact (IntrinsicSimpleIntegral.integralMap_ae_eq N _).trans
    ((rawIntegral_scaled D a ha J basis r).eventuallyEq.trans
      (IntrinsicSimpleIntegral.integralMap_ae_eq N' _).symm)

/-- Transporting an arbitrary clipped atom is clipping at the scaled horizon. -/
theorem scaledAtom_clip (T : ℝ≥0) (A : IntrinsicSimpleIntegral.Atom N') :
    scaledAtom D a ha J basis (ElementaryHorizon.clipAtom N' T A) =
      ElementaryHorizon.clipAtom N (a * T) (scaledAtom D a ha J basis A) := by
  have hmono : Monotone (fun t : ℝ≥0 ↦ a * t) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ a)
  have hr : a * max A.left (min A.right T) = max (a * A.left) (min (a * A.right) (a * T)) := by
    rw [hmono.map_max, hmono.map_min]
  cases A
  simp only [scaledAtom, ElementaryHorizon.clipAtom] at *
  simp only [hr]

/-- Transport commutes with clipping every finite intrinsic presentation. -/
theorem scaledRaw_clip (T : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N') :
    scaledRaw D a ha J basis (ElementaryHorizon.clipRaw N' T r) =
      ElementaryHorizon.clipRaw N (a * T) (scaledRaw D a ha J basis r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r q hr hq => simp only [map_add, hr, hq]
  | single A c =>
    simp only [scaledRaw, ElementaryHorizon.clipRaw, Finsupp.linearCombination_single,
      one_smul, map_smul, scaledAtom_clip]

/-- The terminal raw Itô integral agrees on every observation horizon, pointwise. -/
theorem rawIntegral_scaled_clip (T : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N') :
    IntrinsicSimpleIntegral.rawIntegralMap N
        (ElementaryHorizon.clipRaw N (a * T) (scaledRaw D a ha J basis r)) =
      IntrinsicSimpleIntegral.rawIntegralMap N' (ElementaryHorizon.clipRaw N' T r) := by
  rw [← scaledRaw_clip, rawIntegral_scaled]

/-- The actual intrinsic terminal (L^2) value agrees on every observation horizon. -/
theorem integralMap_scaled_clip (T : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N') :
    IntrinsicSimpleIntegral.integralMap N
        (ElementaryHorizon.clipRaw N (a * T) (scaledRaw D a ha J basis r)) =
      IntrinsicSimpleIntegral.integralMap N' (ElementaryHorizon.clipRaw N' T r) := by
  rw [← scaledRaw_clip, integralMap_scaled]

/-- The finite-horizon integrals of the actual elementary predictable classes agree in \(L^2\). -/
theorem atTime_scaled (T : ℝ≥0) (r : IntrinsicSimpleIntegral.Raw N') :
    HorizonStochasticIntegral.atTime G N (a * T)
      (ElementaryPredictableLp.rawMap G N (scaledRaw D a ha J basis r)) =
    HorizonStochasticIntegral.atTime G N' T (ElementaryPredictableLp.rawMap G N' r) := by
  rw [HorizonAdapted.atTime_rawMap, HorizonAdapted.atTime_rawMap, integralMap_scaled_clip]

/-- The two continuous integral versions of an arbitrary elementary field agree on one
full-measure event at all scaled times. -/
theorem process_scaled (r : IntrinsicSimpleIntegral.Raw N') :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ContinuousIntegralVersion.process G N' (ElementaryPredictableLp.rawMap G N' r) T ω =
      ContinuousIntegralVersion.process G N
        (ElementaryPredictableLp.rawMap G N (scaledRaw D a ha J basis r)) (a * T) ω := by
  apply ContinuousIntegralVersion.indistinguishable_of_continuous
    (Y := fun T ω ↦ ContinuousIntegralVersion.process G N
      (ElementaryPredictableLp.rawMap G N (scaledRaw D a ha J basis r)) (a * T) ω)
  · intro ω
    exact (ContinuousIntegralVersion.continuous_path G N _ ω).comp (continuous_const.mul continuous_id)
  · intro T
    have h := ContinuousIntegralVersion.process_ae_eq G N
      (ElementaryPredictableLp.rawMap G N (scaledRaw D a ha J basis r)) (a * T)
    rw [atTime_scaled D a ha J basis] at h
    exact h

end BCCK.SpacetimeIntrinsicClock
