module

public import BCCK.FiniteHorizonScalarProcessL2
public import BCCK.GivenPredictableIntegral

/-! # The continuous Itô primitive as a bounded finite-horizon predictable map -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenItoVolterra

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "Input" => GivenChronologicalCreation.Target D
local notation "Output" => lpMeas ℝ ℝ D.filtration.predictable 2 ν

/-- The actual original continuous Itô process of a predictable class. -/
def process (u : Input) : ℝ≥0 → Ω → ℝ :=
  PAM.ContinuousIntegralVersion.process G D.indexedNoise ((E).symm u)

theorem process_ae (u : Input) (t : ℝ≥0) :
    process D basis u t =ᵐ[P] PAM.HorizonStochasticIntegral.atTime G D.indexedNoise t ((E).symm u) :=
  PAM.ContinuousIntegralVersion.process_ae_eq G D.indexedNoise _ t

theorem continuous_path (u : Input) (ω : Ω) :
    Continuous (fun t ↦ process D basis u t ω) :=
  PAM.ContinuousIntegralVersion.continuous_path G D.indexedNoise _ ω

theorem measurable_process (u : Input) : Measurable (Function.uncurry (process D basis u)) :=
  PAM.ContinuousIntegralVersion.measurable_process G D.indexedNoise _

theorem stronglyAdapted_process (u : Input) :
    StronglyAdapted D.filtration (process D basis u) := by
  rw [IsonormalFiltration.filtration_eq D basis]
  exact PAM.ContinuousIntegralVersion.stronglyAdapted_process G D.indexedNoise _

theorem memLp_process (u : Input) (t : ℝ≥0) : MemLp (process D basis u t) 2 P :=
  PAM.ContinuousIntegralVersion.memLp_process G D.indexedNoise _ t

/-- The terminal variance is bounded by the full original predictable energy. -/
theorem section_sq_le (u : Input) (t : ℝ≥0) :
    (∫ ω, process D basis u t ω ^ 2 ∂P) ≤ ‖u‖ ^ 2 := by
  let w := PAM.HorizonStochasticIntegral.atTime G D.indexedNoise t ((E).symm u)
  have eq : (∫ ω, process D basis u t ω ^ 2 ∂P) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [process_ae D basis u t] with ω hω
    rw [hω, sq]
  rw [eq]
  have h := PAM.HorizonStochasticIntegral.norm_atTime_le G D.indexedNoise t ((E).symm u)
  rw [((E).symm).norm_map] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem memLp_clip (T : ℝ≥0) (u : Input) :
    MemLp (FiniteHorizonScalarProcessL2.clip T (process D basis u)) 2 ν := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact FiniteHorizonScalarProcessL2.memLp_clip P T _ (measurable_process D basis u)
    (memLp_process D basis u) (‖u‖^2) (fun t _ ↦ section_sq_le D basis u t)

theorem predictable_clip (T : ℝ≥0) (u : Input) :
    StronglyMeasurable[D.filtration.predictable]
      (FiniteHorizonScalarProcessL2.clip T (process D basis u)) := by
  have hp := ContinuousAdaptedPredictable.stronglyPredictable_of_continuous
    D.filtration (process D basis u) (stronglyAdapted_process D basis u) (continuous_path D basis u)
  apply hp.indicator
  have he : (Ioc 0 T ×ˢ (univ : Set Ω)) = Prod.fst ⁻¹' Ioc 0 T := by ext q; simp
  rw [he]
  exact (PAM.OrderedWienerFirst.measurable_fst_predictable D.filtration) measurableSet_Ioc

/-- The clipped Itô primitive has its actual predictable product class. -/
def field (T : ℝ≥0) (u : Input) : Output :=
  ⟨(memLp_clip D basis T u).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((predictable_clip D basis T u).aestronglyMeasurable.congr
      (memLp_clip D basis T u).coeFn_toLp.symm)⟩

theorem field_ae (T : ℝ≥0) (u : Input) :
    (field D basis T u).val =ᵐ[ν]
      FiniteHorizonScalarProcessL2.clip T (process D basis u) :=
  (memLp_clip D basis T u).coeFn_toLp

theorem norm_sq_field (T : ℝ≥0) (u : Input) : ‖field D basis T u‖ ^2 ≤ (T:ℝ)*‖u‖^2 := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact FiniteHorizonScalarProcessL2.norm_sq_clip P T _ (measurable_process D basis u)
    (memLp_process D basis u) (‖u‖^2) (fun t _ ↦ section_sq_le D basis u t)

theorem norm_field (T : ℝ≥0) (u : Input) :
    ‖field D basis T u‖ ≤ Real.sqrt (T:ℝ) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt T.coe_nonneg]
  exact norm_sq_field D basis T u

end BCCK.GivenItoVolterra
