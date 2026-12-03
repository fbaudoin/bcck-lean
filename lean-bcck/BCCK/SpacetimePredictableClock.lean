module
public import BCCK.SpacetimeNoiseClock
public import BCCK.GivenAdaptedIntegral

/-! # The normalized clock transport on the actual predictable time/sample product -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SpacetimeNoiseDilation

variable (a : ℝ≥0) (ha : 0 < a)

local notation "dN" => PAM.HilbertStepEnergy.timeMeasure
local notation "dR" => TemporalNoise.timeMeasure
local notation "A" => (a:ℝ)
local notation "haR" => NNReal.coe_pos.mpr ha

include ha in
theorem nnreal_clock_pushforward :
    (dN).map (fun t : ℝ≥0 ↦ a⁻¹*t) = ENNReal.ofReal A • dN := by
  let f : ℝ → ℝ := fun t ↦ A⁻¹*t
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ a⁻¹*t
  have hf : Measurable f := measurable_const.mul measurable_id
  have hg : Measurable g := measurable_const.mul measurable_id
  let m := PositiveTimeL2Equivalence.measurePreserving_toNNReal
  have h : g ∘ Real.toNNReal = Real.toNNReal ∘ f := by
    funext t
    change a⁻¹ * t.toNNReal = ((a:ℝ)⁻¹ * t).toNNReal
    rw [← NNReal.coe_inv,Real.toNNReal_mul (show 0 ≤ ((a⁻¹ : ℝ≥0):ℝ) from (a⁻¹ : ℝ≥0).property),
      Real.toNNReal_coe]
  calc
    _ = ((dR).map f).map Real.toNNReal := by
      rw [← m.map_eq,Measure.map_map hg m.measurable,Measure.map_map m.measurable hf,h]
    _ = _ := by
      rw [show (dR).map f = ENNReal.ofReal A • dR from TemporalNoiseDilation.pushforward A haR,
        Measure.map_smul,m.map_eq]
      exact m.measurable.aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]

def productClock : (ℝ≥0 × Ω) ≃ᵐ (ℝ≥0 × Ω) :=
  (MeasurableEquiv.mulLeft₀ a ha.ne').prodCongr (MeasurableEquiv.refl Ω)

local notation "S" => productClock (Ω := Ω) a ha
local notation "μ" => (dN).prod P

theorem product_clock_pushforward :
    (μ).map (S).symm = ENNReal.ofReal A • μ := by
  change (μ).map (Prod.map (fun t : ℝ≥0 ↦ a⁻¹*t) (id : Ω → Ω)) = _
  have hg : Measurable (fun t : ℝ≥0 ↦ a⁻¹*t) := measurable_const.mul measurable_id
  rw [← Measure.map_prod_map dN P (f := fun t : ℝ≥0 ↦ a⁻¹*t) (g := id) hg measurable_id,
    nnreal_clock_pushforward a ha,Measure.map_id,Measure.prod_smul_left]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : H →ₗᵢ[ℝ] H)

/-- The actual pullback on time and samples, normalized to preserve the original L² norm. -/
def productIsometry : Lp H 2 μ →ₗᵢ[ℝ] Lp H 2 μ :=
  (PAM.TensorCompletion.mapLp μ J).comp
    (ScaledMeasureL2.isometry μ S (ENNReal.ofReal A)
      (product_clock_pushforward a ha P) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr haR).ne')

theorem productIsometry_ae (f : Lp H 2 μ) :
    (productIsometry a ha P J f : ℝ≥0 × Ω → H) =ᵐ[μ]
      fun q ↦ (Real.sqrt A)⁻¹ • J (f (a⁻¹*q.1,q.2)) := by
  let g := ScaledMeasureL2.isometry μ S (ENNReal.ofReal A)
    (product_clock_pushforward a ha P) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr haR).ne' f
  change PAM.TensorCompletion.mapLp μ J g =ᵐ[μ] _
  have he := ScaledMeasureL2.isometry_ae μ S (ENNReal.ofReal A)
    (product_clock_pushforward a ha P) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr haR).ne' f
  filter_upwards [PAM.TensorCompletion.mapLp_ae_eq μ J g,he] with q hq hp
  have hreal : (ENNReal.ofReal (a:ℝ)).toReal = (a:ℝ) := ENNReal.toReal_ofReal a.property
  change g q = (Real.sqrt (ENNReal.ofReal (a:ℝ)).toReal)⁻¹ • f ((S).symm q) at hp
  rw [hq,hp,hreal,map_smul]
  rfl

variable [P.IsComplete] (D : IsonormalData.Data H Ω P)
local notation "D'" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry A haR J)

omit [SFinite P] in
/-- Pulling back a predictable process from the rescaled past gives an original predictable process. -/
theorem measurable_inverse_predictable :
    Measurable[D.filtration.predictable,(D').filtration.predictable]
      (fun q : ℝ≥0 × Ω ↦ (a⁻¹*q.1,q.2)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  unfold Filtration.predictable
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨B,hB,rfl⟩ | ⟨s,B,hB,rfl⟩)
  · have hs : (fun q : ℝ≥0 × Ω ↦ (a⁻¹*q.1,q.2)) ⁻¹' ({⊥} ×ˢ B) = {⊥} ×ˢ B := by
      ext q
      simp [ha.ne']
    rw [MeasurableSpace.map_def,hs]
    change MeasurableSet[D.filtration.predictable] ({⊥} ×ˢ B)
    apply measurableSet_predictable_singleton_bot_prod
    have hscale : a*(⊥ : ℝ≥0) = ⊥ := mul_zero a
    have hh := (filtration_le_scaled a ha J D (⊥ : ℝ≥0)) _ hB
    rw [hscale] at hh
    exact hh
  · have hs : (fun q : ℝ≥0 × Ω ↦ (a⁻¹*q.1,q.2)) ⁻¹' (Ioi s ×ˢ B) =
        Ioi (a*s) ×ˢ B := by
      ext q
      have he : s < a⁻¹*q.1 ↔ a*s < q.1 := by
        rw [inv_mul_eq_div,lt_div_iff₀ ha,mul_comm s a]
      simp only [mem_preimage,mem_prod,mem_Ioi,he]
    rw [MeasurableSpace.map_def,hs]
    exact measurableSet_predictable_Ioi_prod ((filtration_le_scaled a ha J D s) _ hB)

end BCCK.SpacetimeNoiseDilation
