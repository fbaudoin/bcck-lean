module
public import BCCK.SpacetimeNoiseClock

/-! # Inverse dilation and equality of the actual noise pasts -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.TemporalNoiseDilation

local notation "dt" => TemporalNoise.timeMeasure

/-- Multiplication by the positive clock factor transports null time sets to null sets. -/
theorem quasi_forward_clock (a : ℝ) (ha : 0 < a) :
    QuasiMeasurePreserving (fun t : ℝ ↦ a * t) dt dt := by
  have h := pushforward a⁻¹ (inv_pos.mpr ha)
  change Measure.map (fun t : ℝ ↦ (a⁻¹)⁻¹ * t) dt = _ at h
  rw [inv_inv] at h
  exact ⟨measurable_const.mul measurable_id, h ▸ Measure.smul_absolutelyContinuous⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The two opposite normalized time dilations cancel on actual positive-time L². -/
theorem isometry_inv_apply (a : ℝ) (ha : 0 < a) (f : TemporalNoise.Space H) :
    isometry a ha (isometry a⁻¹ (inv_pos.mpr ha) f) = f := by
  let g := isometry a⁻¹ (inv_pos.mpr ha) f
  have hq : QuasiMeasurePreserving (fun t : ℝ ↦ a⁻¹ * t) dt dt := by
    simpa only [inv_inv] using quasi_forward_clock a⁻¹ (inv_pos.mpr ha)
  apply Lp.ext
  filter_upwards [isometry_ae a ha g,
    hq.ae (isometry_ae a⁻¹ (inv_pos.mpr ha) f)] with t ht hg
  change g (a⁻¹*t) = (Real.sqrt (a⁻¹))⁻¹ • f ((a⁻¹)⁻¹ * (a⁻¹*t)) at hg
  rw [ht, hg, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    Real.sqrt_inv, inv_inv, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]

/-- Positive-time dilation maps onto the original temporal L² space. -/
theorem isometry_surjective (a : ℝ) (ha : 0 < a) :
    Function.Surjective (isometry (H := H) a ha) :=
  fun f ↦ ⟨isometry a⁻¹ (inv_pos.mpr ha) f, isometry_inv_apply a ha f⟩

end BCCK.TemporalNoiseDilation

namespace BCCK.SpacetimeNoiseDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "dt" => TemporalNoise.timeMeasure

/-- Pointwise spatial transport maps onto temporal L² when the spatial isometry is onto. -/
theorem spatial_surjective (J : H →ₗᵢ[ℝ] H) (hJ : Function.Surjective J) :
    Function.Surjective (spatial J) := by
  let E := LinearIsometryEquiv.ofSurjective J hJ
  intro f
  let g := E.symm.toLinearIsometry.toContinuousLinearMap.compLp f
  refine ⟨g, ?_⟩
  apply Lp.ext
  change J.toContinuousLinearMap.compLp g =ᵐ[dt] f
  filter_upwards [J.toContinuousLinearMap.coeFn_compLp g,
    E.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f] with t ht hg
  change g t = E.symm (f t) at hg
  rw [ht]
  change J (g t) = f t
  rw [hg]
  exact E.apply_symm_apply (f t)

/-- Normalized spacetime transport is onto when the spatial isometry is onto. -/
theorem isometry_surjective (a : ℝ) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)
    (hJ : Function.Surjective J) : Function.Surjective (isometry a ha J) :=
  (spatial_surjective J hJ).comp (TemporalNoiseDilation.isometry_surjective a ha)

variable (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)
local notation "A" => (a:ℝ)
local notation "haR" => NNReal.coe_pos.mpr ha
local notation "T" => isometry A haR J

/-- Membership in the original scaled past detects membership in the transported past. -/
theorem supported_past_of_isometry (u : ℝ≥0) (f : TemporalNoise.Space H)
    (hf : T f ∈ TemporalNoise.supported (Iic ((a*u:ℝ≥0):ℝ))) :
    f ∈ TemporalNoise.supported (Iic (u:ℝ)) := by
  apply (TemporalNoise.mem_supported_iff _ measurableSet_Iic _).mpr
  have hs := (TemporalNoise.mem_supported_iff _ measurableSet_Iic _).mp hf
  have hq := TemporalNoiseDilation.quasi_forward_clock A haR
  filter_upwards [hq.ae (isometry_ae A haR J f), hq.ae hs] with t ht hs ht'
  change T f (A*t) = (Real.sqrt A)⁻¹ • J (f (A⁻¹*(A*t))) at ht
  have hn : A*t ∉ Iic ((a*u:ℝ≥0):ℝ) := by
    intro h
    change A*t ≤ A*(u:ℝ) at h
    exact ht' (le_of_mul_le_mul_left h haR)
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt haR), one_mul, hs hn] at ht
  rcases smul_eq_zero.mp ht.symm with h | h
  · exact (inv_ne_zero (Real.sqrt_pos.mpr haR).ne' h).elim
  · exact J.injective (h.trans J.map_zero.symm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)

local notation "D'" => IsonormalTimeTransport.data D T

/-- The given noise and its dilation have equal raw past sigma fields at matching clocks. -/
theorem supportedSigma_eq_scaled (hJ : Function.Surjective J) (u : ℝ≥0) :
    (D').supportedSigma (Iic (u:ℝ)) = D.supportedSigma (Iic ((a*u:ℝ≥0):ℝ)) := by
  apply le_antisymm
  · apply iSup_le
    intro h
    exact le_iSup_of_le
      (⟨T h, isometry_supported_past a ha J u h h.property⟩ :
        TemporalNoise.supported (H := H) (Iic ((a*u:ℝ≥0):ℝ))) le_rfl
  · apply iSup_le
    intro g
    obtain ⟨f, hf⟩ := isometry_surjective A haR J hJ (g : TemporalNoise.Space H)
    have hmem : T f ∈ TemporalNoise.supported (Iic ((a*u:ℝ≥0):ℝ)) :=
      hf.symm ▸ g.property
    let f' : TemporalNoise.supported (H := H) (Iic (u:ℝ)) :=
      ⟨f, supported_past_of_isometry a ha J u f hmem⟩
    refine le_iSup_of_le f' ?_
    change (inferInstance : MeasurableSpace ℝ).comap (D.W g) ≤
      (inferInstance : MeasurableSpace ℝ).comap (D.W (T f))
    rw [hf]

/-- The completed natural past of the given noise equals the transported past at matching times. -/
theorem filtration_eq_scaled [P.IsComplete] (hJ : Function.Surjective J) (u : ℝ≥0) :
    (D').filtration u = D.filtration (a*u) := by
  change PAM.IndependenceCompletion.augment ((D').supportedSigma (Iic (u:ℝ))) P =
    PAM.IndependenceCompletion.augment (D.supportedSigma (Iic ((a*u:ℝ≥0):ℝ))) P
  rw [supportedSigma_eq_scaled a ha J D hJ u]

end BCCK.SpacetimeNoiseDilation
