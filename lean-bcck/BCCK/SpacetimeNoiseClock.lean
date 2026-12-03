module
public import BCCK.SpacetimeNoiseDilation

/-! # Time windows and past sigma fields for the actual rescaled noise -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SpacetimeNoiseDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)
local notation "dt" => TemporalNoise.timeMeasure
local notation "A" => (a:ℝ)
local notation "haR" => NNReal.coe_pos.mpr ha
local notation "S" => MeasurableEquiv.mulLeft₀ A (ne_of_gt haR)
local notation "T" => SpacetimeNoiseDilation.isometry A haR J

include ha in
theorem quasi_inverse_clock :
    QuasiMeasurePreserving (fun t : ℝ ↦ A⁻¹*t) dt dt := by
  change QuasiMeasurePreserving (S).symm dt dt
  refine ⟨(S).symm.measurable,?_⟩
  rw [TemporalNoiseDilation.pushforward A haR]
  exact Measure.smul_absolutelyContinuous

include ha in
private theorem mul_inverse_mem (u v : ℝ≥0) (t : ℝ) :
    A⁻¹*t ∈ Ioc (u:ℝ) (v:ℝ) ↔ t ∈ Ioc ((a*u:ℝ≥0):ℝ) ((a*v:ℝ≥0):ℝ) := by
  change (↑u < A⁻¹*t ∧ A⁻¹*t ≤ ↑v) ↔ (A*↑u < t ∧ t ≤ A*↑v)
  rw [inv_mul_eq_div,lt_div_iff₀ haR,div_le_iff₀ haR,mul_comm (u:ℝ) A,mul_comm (v:ℝ) A]


/-- A normalized original interval test is exactly its scaled-time test, with the scaled spatial vector. -/
theorem isometry_interval (u v : ℝ≥0) (h : H) :
    T (ElementaryTemporalIntegral.interval u v h) =
      ElementaryTemporalIntegral.interval (a*u) (a*v) ((Real.sqrt A)⁻¹ • J h) := by
  apply Lp.ext
  filter_upwards [isometry_ae A haR J (ElementaryTemporalIntegral.interval u v h),
    (quasi_inverse_clock a ha).ae_eq_comp (ElementaryTemporalIntegral.interval_ae u v h),
    ElementaryTemporalIntegral.interval_ae (a*u) (a*v) ((Real.sqrt A)⁻¹ • J h)] with t ht hi ho
  change ElementaryTemporalIntegral.interval u v h (A⁻¹*t) =
    (Ioc (u:ℝ) (v:ℝ)).indicator (fun _ ↦ h) (A⁻¹*t) at hi
  rw [ht,ho,hi]
  by_cases e : t ∈ Ioc ((a*u:ℝ≥0):ℝ) ((a*v:ℝ≥0):ℝ)
  · rw [indicator_of_mem ((mul_inverse_mem a ha u v t).mpr e),indicator_of_mem e]
  · rw [indicator_of_notMem (fun h' ↦ e ((mul_inverse_mem a ha u v t).mp h')),
      indicator_of_notMem e,map_zero,smul_zero]

/-- A past-supported test is transported into the genuinely corresponding original past. -/
theorem isometry_supported_past (u : ℝ≥0) (h : TemporalNoise.Space H)
    (hh : h ∈ TemporalNoise.supported (Iic (u:ℝ))) :
    T h ∈ TemporalNoise.supported (Iic ((a*u:ℝ≥0):ℝ)) := by
  apply (TemporalNoise.mem_supported_iff _ measurableSet_Iic _).mpr
  have h₁ := (TemporalNoise.mem_supported_iff _ measurableSet_Iic h).mp hh
  filter_upwards [isometry_ae A haR J h,(quasi_inverse_clock a ha).ae h₁] with t ht hs ht'
  have hnot : A⁻¹*t ∉ Iic (u:ℝ) := by
    intro hu
    have he : A⁻¹*t ≤ (u:ℝ) := hu
    rw [inv_mul_eq_div,div_le_iff₀ haR,mul_comm (u:ℝ)] at he
    exact ht' he
  rw [ht,hs hnot,map_zero,smul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)

local notation "D'" => IsonormalTimeTransport.data D T

/-- The original completed filtration contains the rescaled noise past at the matching clock. -/
theorem filtration_le_scaled (u : ℝ≥0) :
    (D').filtration u ≤ D.filtration (a*u) := by
  change PAM.IndependenceCompletion.augment ((D').supportedSigma (Iic (u:ℝ))) P ≤
    PAM.IndependenceCompletion.augment (D.supportedSigma (Iic ((a*u:ℝ≥0):ℝ))) P
  apply PAM.IndependenceCompletion.augment_mono
  apply iSup_le
  intro h
  exact le_iSup_of_le (⟨T h,isometry_supported_past a ha J u h h.property⟩ :
    TemporalNoise.supported (H := H) (Iic ((a*u:ℝ≥0):ℝ))) le_rfl

end BCCK.SpacetimeNoiseDilation
