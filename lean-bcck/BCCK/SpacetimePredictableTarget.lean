module
public import BCCK.SpacetimePredictableClock

/-! # Transport of the actual full predictable coefficient class -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SpacetimeNoiseDilation

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] [SFinite P]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)

local notation "A" => (a:ℝ)
local notation "haR" => NNReal.coe_pos.mpr ha
local notation "D'" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry A haR J)
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "E'" => HilbertNoisePresentation.equivalence basis
local notation "L" => PAM.ElementaryPredictableLp.Target G
local notation "C" => fun q : ℝ≥0 × Ω ↦ (a⁻¹*q.1,q.2)

omit [P.IsComplete] in
include ha in
theorem quasi_product_clock : QuasiMeasurePreserving C ν ν := by
  change QuasiMeasurePreserving ((productClock (Ω := Ω) a ha).symm) ν ν
  refine ⟨(productClock (Ω := Ω) a ha).symm.measurable,?_⟩
  rw [product_clock_pushforward a ha P]
  exact Measure.smul_absolutelyContinuous

def spatialTransport :
    PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N') →L[ℝ]
    PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N) :=
  (E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Real.sqrt A)⁻¹ • J.toContinuousLinearMap.comp (E').toContinuousLinearEquiv.toContinuousLinearMap)

def ambientTransport :
    Lp (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N')) 2 ν
      →ₗᵢ[ℝ]
    Lp (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N)) 2 ν :=
  (PAM.TensorCompletion.mapLp ν (E).symm.toLinearIsometry).comp
    ((productIsometry a ha P J).comp (PAM.TensorCompletion.mapLp ν (E').toLinearIsometry))

omit [P.IsComplete] in
private theorem ambientTransport_ae
    (f : Lp (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N')) 2 ν) :
    (ambientTransport D basis a ha J f : ℝ≥0 × Ω → _) =ᵐ[ν]
      fun q ↦ spatialTransport D basis a ha J (f (C q)) := by
  let g := PAM.TensorCompletion.mapLp ν (E').toLinearIsometry f
  let h := productIsometry a ha P J g
  change (PAM.TensorCompletion.mapLp ν (E).symm.toLinearIsometry h : ℝ≥0 × Ω → _) =ᵐ[ν] _
  have hval := (quasi_product_clock (Ω := Ω) (P := P) a ha).ae_eq_comp
    (PAM.TensorCompletion.mapLp_ae_eq ν (E').toLinearIsometry f)
  filter_upwards [PAM.TensorCompletion.mapLp_ae_eq ν (E).symm.toLinearIsometry h,
    productIsometry_ae a ha P J g,hval] with q hq hh hg
  change g (C q) = (E') (f (C q)) at hg
  change _ = (E).symm ((Real.sqrt A)⁻¹ • J ((E') (f (C q))))
  rw [hq]
  change (E).symm (h q) = _
  rw [hh,hg]

theorem predictable_transport (f : L N') :
    AEStronglyMeasurable[(PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P).predictable]
      (ambientTransport D basis a ha J f.val) ν := by
  let v : Lp (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N')) 2 ν :=
    f.val
  have h : AEStronglyMeasurable[
    (PAM.SpatialNoiseFiltration.completedNatural (N').W (N').measurable P).predictable] v ν :=
    lpMeas.aestronglyMeasurable f
  rw [← IsonormalFiltration.filtration_eq D' basis] at h
  obtain ⟨g,hg,he⟩ := h
  rw [← IsonormalFiltration.filtration_eq D basis]
  refine ⟨fun q ↦ spatialTransport D basis a ha J (g (C q)),?_,?_⟩
  · exact (spatialTransport D basis a ha J).continuous.comp_stronglyMeasurable
      (hg.comp_measurable (measurable_inverse_predictable a ha P J D))
  · exact (ambientTransport_ae D basis a ha J f.val).trans
      (((quasi_product_clock (Ω := Ω) (P := P) a ha).ae_eq_comp he).fun_comp
        (spatialTransport D basis a ha J))

/-- The completed coefficient transport preserves the original predictable L² norm. -/
def transportTarget : L N' →ₗᵢ[ℝ] L N where
  toFun f := ⟨ambientTransport D basis a ha J f.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr (predictable_transport D basis a ha J f)⟩
  map_add' f g := Subtype.ext (map_add (ambientTransport D basis a ha J) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (ambientTransport D basis a ha J) c f.val)
  norm_map' f := (ambientTransport D basis a ha J).norm_map f.val

theorem transportTarget_ae (f : L N') :
    (fun q : ℝ≥0 × Ω ↦ (E) ((transportTarget D basis a ha J f).val q)) =ᵐ[ν]
      fun q ↦ (Real.sqrt A)⁻¹ • J ((E') (f.val (C q))) := by
  filter_upwards [ambientTransport_ae D basis a ha J f.val] with q hq
  change (E) (ambientTransport D basis a ha J f.val q) = _
  rw [hq]
  change (E) ((E).symm ((Real.sqrt A)⁻¹ • J ((E') (f.val (C q))))) = _
  exact (E).apply_symm_apply _

end BCCK.SpacetimeNoiseDilation
