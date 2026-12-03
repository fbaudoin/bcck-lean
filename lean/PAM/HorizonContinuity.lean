module

public import PAM.PredictableRestriction
public import PAM.HilbertStepLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Strong continuity of finite-horizon predictable restrictions

The actual Lebesgue time measure has null singletons, so the cutoff boundary
causes no product-L² discontinuity. No spatial separability is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.HorizonContinuity

variable {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {ν : Measure α} {l : Filter ι} [l.IsCountablyGenerated]

/-- A dominated L² convergence lemma for an arbitrary countably generated filter.
The domination and almost-everywhere convergence are actual proved inputs in the
horizon applications below; no uniform-integrability hypothesis is introduced. -/
theorem tendsto_eLpNorm_zero (g : ι → α → E) (f : α → E) (hf : MemLp f 2 ν)
    (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    (hbound : ∀ i, ∀ x, ‖g i x‖ ≤ ‖f x‖)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i ↦ g i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (g i) 2 ν) l (𝓝 0) := by
  have hfin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν) ≠ ∞ := by
    simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf.eLpNorm_lt_top).ne
  have hp : ∀ᵐ x ∂ν,
      Tendsto (fun i ↦ ‖g i x‖ₑ ^ (2 : ℝ)) l (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa only [enorm, Function.comp_def, nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
      (ENNReal.tendsto_coe.mpr hx.nnnorm)
  have hi : Tendsto (fun i ↦ ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ∂ν) l (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence'
      (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))
      (Eventually.of_forall (fun i ↦ (hg i).enorm.pow_const (2 : ℝ)))
      (Eventually.of_forall (fun i ↦ Eventually.of_forall (fun x ↦
        ENNReal.rpow_le_rpow (by
          apply ENNReal.coe_le_coe.mpr
          exact_mod_cast hbound i x) (by norm_num : (0 : ℝ) ≤ 2))))
      hfin hp
  have hroot := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hi
  convert hroot using 1
  · funext i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hg i)]
    norm_num
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

/-- The boundary of a finite time cutoff is null for the actual product measure. -/
theorem boundary_null (t : ℝ≥0) :
    (HilbertStepEnergy.timeMeasure.prod μ) {p : ℝ≥0 × Ω | p.1 = t} = 0 := by
  have he : {p : ℝ≥0 × Ω | p.1 = t} = {t} ×ˢ (univ : Set Ω) := by
    ext p
    simp
  rw [he, Measure.prod_prod, HilbertStepLp.timeMeasure_singleton, zero_mul]

/-- The L² seminorm of the difference of time cutoffs tends to zero at every
finite horizon; no pointwise condition at the cutoff boundary is imposed. -/
theorem cutoff_eLpNorm_tendsto (t : ℝ≥0) (f : ℝ≥0 × Ω → E)
    (hf : MemLp f 2 (HilbertStepEnergy.timeMeasure.prod μ)) :
    Tendsto (fun u : ℝ≥0 ↦ eLpNorm
      (((Ioc 0 u ×ˢ univ).indicator f) - ((Ioc 0 t ×ˢ univ).indicator f)) 2
        (HilbertStepEnergy.timeMeasure.prod μ)) (𝓝 t) (𝓝 0) := by
  apply tendsto_eLpNorm_zero _ f hf
  · intro u
    exact (hf.aestronglyMeasurable.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)).sub
        (hf.aestronglyMeasurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ))
  · intro u p
    by_cases hu : p ∈ Ioc 0 u ×ˢ univ <;>
      by_cases ht : p ∈ Ioc 0 t ×ˢ univ <;> simp [hu, ht]
  · have hae : ∀ᵐ p : ℝ≥0 × Ω ∂(HilbertStepEnergy.timeMeasure.prod μ), p.1 ≠ t := by
      rw [ae_iff]
      simpa using boundary_null (μ := μ) t
    filter_upwards [hae] with p hp
    rcases lt_or_gt_of_ne hp with hpt | htp
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_nhds hpt] with u hu
      by_cases hp0 : (0 : ℝ≥0) < p.1 <;>
        simp [hp0, hpt.le, hu.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_nhds htp] with u hu
      have hnu : ¬ p.1 ≤ u := not_le.mpr hu
      have hnt : ¬ p.1 ≤ t := not_le.mpr htp
      simp [hnu, hnt]

/-- Increasing finite horizons recover any actual product-L² function in L²;
the time-zero difference is explicitly product null. -/
theorem cutoff_eLpNorm_tendsto_atTop (f : ℝ≥0 × Ω → E)
    (hf : MemLp f 2 (HilbertStepEnergy.timeMeasure.prod μ)) :
    Tendsto (fun u : ℝ≥0 ↦ eLpNorm (((Ioc 0 u ×ˢ univ).indicator f) - f) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) atTop (𝓝 0) := by
  apply tendsto_eLpNorm_zero _ f hf
  · intro u
    exact (hf.aestronglyMeasurable.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)).sub hf.aestronglyMeasurable
  · intro u p
    by_cases hu : p ∈ Ioc 0 u ×ˢ univ <;> simp [hu]
  · have hae : ∀ᵐ p : ℝ≥0 × Ω ∂(HilbertStepEnergy.timeMeasure.prod μ), p.1 ≠ 0 := by
      rw [ae_iff]
      simpa using boundary_null (μ := μ) 0
    filter_upwards [hae] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop p.1] with u hu
    have hp0 : (0 : ℝ≥0) < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
    simp [hp0, hu]

variable [NormedSpace ℝ E]

/-- Finite-horizon restriction is strongly continuous in nonnegative time on the
full predictable product-L² space. This is L² continuity, not sample-path continuity. -/
theorem continuous_horizon (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (f : PredictableHilbertLp.Space E 𝓕 μ) :
    Continuous (fun t : ℝ≥0 ↦ PredictableRestriction.horizon 𝓕 μ t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun u ↦ PredictableRestriction.horizon 𝓕 μ u f) (𝓝 t)
    (𝓝 (PredictableRestriction.horizon 𝓕 μ t f))
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply (cutoff_eLpNorm_tendsto t f.val (Lp.memLp f.val)).congr'
  apply Eventually.of_forall
  intro u
  exact (eLpNorm_congr_ae ((PredictableRestriction.horizon_ae_eq 𝓕 μ u f).sub
    (PredictableRestriction.horizon_ae_eq 𝓕 μ t f))).symm

/-- As the horizon tends to infinity, restrictions converge strongly to the
original full predictable L² class. Time zero is harmless because it is product null. -/
theorem tendsto_horizon_atTop
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (f : PredictableHilbertLp.Space E 𝓕 μ) :
    Tendsto (fun t : ℝ≥0 ↦ PredictableRestriction.horizon 𝓕 μ t f) atTop (𝓝 f) := by
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply (cutoff_eLpNorm_tendsto_atTop f.val (Lp.memLp f.val)).congr'
  apply Eventually.of_forall
  intro u
  exact (eLpNorm_congr_ae ((PredictableRestriction.horizon_ae_eq 𝓕 μ u f).sub
    Filter.EventuallyEq.rfl)).symm

end PAM.HorizonContinuity
