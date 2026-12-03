module
public import BCCK.HeatExponentialEnergy

/-! # Reading the original finite half-time lag integral as a real integral -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalRealLagIntegral

theorem integrable_and_lintegral (a T B : ℝ) (ha : -1 < a) (hT : 0 < T) (hB : 0 ≤ B)
    (M : ℝ → ℝ≥0∞) (hm : Measurable (fun s ↦ if 0 < s then M s else 0))
    (hbound : ∀ s ∈ Icc (T/2) T, M s ≤ ENNReal.ofReal B) :
    IntegrableOn (fun u ↦ u^a * (M (T-u)).toReal) (Ioc 0 (T/2)) ∧
      (∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^a) * M (T-u)) =
        ENNReal.ofReal (∫ u in Ioc 0 (T/2), u^a * (M (T-u)).toReal) := by
  let J := Ioc (0:ℝ) (T/2)
  have hlag (u : ℝ) (hu : u ∈ J) : T-u ∈ Icc (T/2) T := by
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hs (u : ℝ) (hu : u ∈ J) : 0 < T-u := (half_pos hT).trans_le (hlag u hu).1
  have ht (u : ℝ) (hu : u ∈ J) : M (T-u) < ⊤ :=
    (hbound _ (hlag u hu)).trans_lt ENNReal.ofReal_lt_top
  have hlag_ae := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T/2))
  have hr : IntegrableOn (fun u : ℝ ↦ u^a) J := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hT)).mpr ha
  have hm' : Measurable (fun u : ℝ ↦ u^a * (if 0 < T-u then M (T-u) else 0).toReal) :=
    (measurable_id.pow_const a).mul (hm.ennreal_toReal.comp (by fun_prop))
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u^a * (M (T-u)).toReal) (volume.restrict J) := by
    apply hm'.aestronglyMeasurable.congr
    filter_upwards [hlag_ae] with u hu
    simp only [ite_eq_left (hs u hu)]
  have hnn : ∀ᵐ u ∂(volume : Measure ℝ).restrict J, 0 ≤ u^a * (M (T-u)).toReal := by
    filter_upwards [hlag_ae] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.1.le _) ENNReal.toReal_nonneg
  have hi : IntegrableOn (fun u ↦ u^a * (M (T-u)).toReal) J := by
    apply (hr.mul_const B).mono' hmeas
    filter_upwards [hlag_ae,hnn] with u hu hp
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_le_toReal (ht u hu).ne ENNReal.ofReal_ne_top).mpr
      (hbound (T-u) (hlag u hu)) |>.trans_eq (ENNReal.toReal_ofReal hB)) (Real.rpow_nonneg hu.1.le _)
  refine ⟨hi,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  apply lintegral_congr_ae
  filter_upwards [hlag_ae] with u hu
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _),ENNReal.ofReal_toReal (ht u hu).ne]

end BCCK.FundamentalRealLagIntegral
