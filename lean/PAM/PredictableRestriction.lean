module

public import PAM.PredictableHilbertLp
public import PAM.HilbertStepLp

/-!
# Finite-horizon restriction in predictable product L²

Restriction acts on product-a.e. classes and preserves predictable representatives.
It is contractive and retains the original nonnegative Lebesgue time measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PredictableRestriction

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (μ : Measure Ω)

/-- Multiplication by a predictable-set indicator in ambient product L². -/
def indicatorLinear (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[𝓕.predictable] s) :
    PredictableHilbertLp.Space E 𝓕 μ →ₗ[ℝ] Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) where
  toFun f := ((Lp.memLp f.val).indicator
    (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)).toLp (s.indicator f.val)
  map_add' f g := by
    apply Lp.ext
    let hf := (Lp.memLp f.val).indicator
      (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)
    let hg := (Lp.memLp g.val).indicator
      (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)
    filter_upwards [((Lp.memLp (f + g).val).indicator
      (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)).coeFn_toLp,
      hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_add f.val g.val,
      Lp.coeFn_add (hf.toLp (s.indicator f.val)) (hg.toLp (s.indicator g.val))]
      with p hp hpf hpg hfg hadd
    calc
      _ = s.indicator (f + g).val p := hp
      _ = s.indicator f.val p + s.indicator g.val p := by
        by_cases hps : p ∈ s
        · simp only [indicator_of_mem hps]
          exact hfg
        · simp only [indicator_of_notMem hps, zero_add]
      _ = _ := (hadd.trans (congrArg₂ (· + ·) hpf hpg)).symm
  map_smul' c f := by
    apply Lp.ext
    let hf := (Lp.memLp f.val).indicator
      (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)
    filter_upwards [((Lp.memLp (c • f).val).indicator
      (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)).coeFn_toLp,
      hf.coeFn_toLp, Lp.coeFn_smul c f.val,
      Lp.coeFn_smul c (hf.toLp (s.indicator f.val))] with p hp hpf hcf hsmul
    calc
      _ = s.indicator (c • f).val p := hp
      _ = c • s.indicator f.val p := by
        by_cases hps : p ∈ s
        · simp only [indicator_of_mem hps]
          exact hcf
        · simp only [indicator_of_notMem hps, smul_zero]
      _ = _ := (hsmul.trans (congrArg (c • ·) hpf)).symm

/-- The restriction has its expected product-a.e. representative. -/
theorem indicatorLinear_ae_eq (s : Set (ℝ≥0 × Ω))
    (hs : MeasurableSet[𝓕.predictable] s) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    indicatorLinear 𝓕 μ s hs f =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] s.indicator f.val :=
  ((Lp.memLp f.val).indicator
    (((PredictableHilbertLp.predictable_le 𝓕) _ hs).nullMeasurableSet)).coeFn_toLp

/-- Restriction cannot increase product-L² norm. -/
theorem norm_indicatorLinear_le (s : Set (ℝ≥0 × Ω))
    (hs : MeasurableSet[𝓕.predictable] s) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    ‖indicatorLinear 𝓕 μ s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [indicatorLinear_ae_eq 𝓕 μ s hs f] with p hp
  rw [hp]
  exact norm_indicator_le_norm_self _ _

/-- A predictable indicator acts continuously and linearly on predictable L² classes. -/
def indicator (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[𝓕.predictable] s) :
    PredictableHilbertLp.Space E 𝓕 μ →L[ℝ] PredictableHilbertLp.Space E 𝓕 μ :=
  ((indicatorLinear 𝓕 μ s hs).mkContinuous 1 (fun f ↦ by
    simpa using norm_indicatorLinear_le 𝓕 μ s hs f)).codRestrict _ (fun f ↦
      by
        change AEStronglyMeasurable[𝓕.predictable]
          (indicatorLinear 𝓕 μ s hs f) (HilbertStepEnergy.timeMeasure.prod μ)
        have hf : AEStronglyMeasurable[𝓕.predictable]
            (f.val : ℝ≥0 × Ω → E) (HilbertStepEnergy.timeMeasure.prod μ) :=
          mem_lpMeas_iff_aestronglyMeasurable.mp f.property
        refine ⟨s.indicator (hf.mk f.val), hf.stronglyMeasurable_mk.indicator hs, ?_⟩
        filter_upwards [indicatorLinear_ae_eq 𝓕 μ s hs f, hf.ae_eq_mk] with p hp hmk
        rw [hp]
        by_cases hps : p ∈ s <;> simp [hps, hmk])

/-- Product-a.e. agreement of predictable restriction with the actual indicator. -/
theorem indicator_ae_eq (s : Set (ℝ≥0 × Ω))
    (hs : MeasurableSet[𝓕.predictable] s) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    (indicator 𝓕 μ s hs f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] s.indicator f.val :=
  indicatorLinear_ae_eq 𝓕 μ s hs f

/-- Restriction to a finite time interval, as an operator on the full predictable space. -/
def interval (a b : ℝ≥0) :
    PredictableHilbertLp.Space E 𝓕 μ →L[ℝ] PredictableHilbertLp.Space E 𝓕 μ :=
  indicator 𝓕 μ (Ioc a b ×ˢ univ)
    (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ)

/-- Restriction to the positive-time horizon `(0,t]`. -/
def horizon (t : ℝ≥0) :
    PredictableHilbertLp.Space E 𝓕 μ →L[ℝ] PredictableHilbertLp.Space E 𝓕 μ :=
  interval 𝓕 μ 0 t

/-- The interval operator retains the original product-a.e. field values. -/
theorem interval_ae_eq (a b : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    (interval 𝓕 μ a b f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc a b ×ˢ univ).indicator f.val :=
  indicator_ae_eq 𝓕 μ _ (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ) f

/-- The horizon operator retains the original field on `(0,t]` product a.e. -/
theorem horizon_ae_eq (t : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    (horizon 𝓕 μ t f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc 0 t ×ˢ univ).indicator f.val := interval_ae_eq 𝓕 μ 0 t f

/-- Interval restriction is contractive. -/
theorem norm_interval_le (a b : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    ‖interval 𝓕 μ a b f‖ ≤ ‖f‖ :=
  norm_indicatorLinear_le 𝓕 μ _ (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ) f

/-- Horizon restriction is contractive. -/
theorem norm_horizon_le (t : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    ‖horizon 𝓕 μ t f‖ ≤ ‖f‖ := norm_interval_le 𝓕 μ 0 t f

/-- The zero horizon is the zero operator, with the endpoint convention explicit. -/
theorem horizon_zero : (horizon 𝓕 μ 0 : PredictableHilbertLp.Space E 𝓕 μ →L[ℝ] _) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [horizon_ae_eq 𝓕 μ 0 f, Lp.coeFn_zero E 2
    (HilbertStepEnergy.timeMeasure.prod μ)] with p hp hz
  exact (hp.trans (by simp)).trans hz.symm

/-- Nested horizon restrictions intersect at the minimum horizon. -/
theorem horizon_horizon (s t : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    horizon 𝓕 μ s (horizon 𝓕 μ t f) = horizon 𝓕 μ (min s t) f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [horizon_ae_eq 𝓕 μ s (horizon 𝓕 μ t f), horizon_ae_eq 𝓕 μ t f,
    horizon_ae_eq 𝓕 μ (min s t) f] with p hp ht hmin
  by_cases h0 : 0 < p.1 <;> by_cases hs : p.1 ≤ s <;> by_cases ht' : p.1 ≤ t <;>
    simp_all

/-- Restricting twice to a horizon is idempotent. -/
theorem horizon_idempotent (t : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    horizon 𝓕 μ t (horizon 𝓕 μ t f) = horizon 𝓕 μ t f := by
  simpa using horizon_horizon 𝓕 μ t t f

/-- Ordered horizon differences are exactly interval restrictions. -/
theorem horizon_sub_horizon {a b : ℝ≥0} (hab : a ≤ b)
    (f : PredictableHilbertLp.Space E 𝓕 μ) :
    horizon 𝓕 μ b f - horizon 𝓕 μ a f = interval 𝓕 μ a b f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [horizon_ae_eq 𝓕 μ b f, horizon_ae_eq 𝓕 μ a f,
    interval_ae_eq 𝓕 μ a b f, Lp.coeFn_sub (horizon 𝓕 μ b f).val
      (horizon 𝓕 μ a f).val] with p hb ha hi hsub
  calc
    _ = (horizon 𝓕 μ b f).val p - (horizon 𝓕 μ a f).val p := hsub
    _ = _ := by
      rw [hb, ha, hi]
      by_cases h0 : 0 < p.1 <;> by_cases hpa : p.1 ≤ a <;> by_cases hpb : p.1 ≤ b <;>
        simp_all [not_lt]; grind

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact restricted product energy for every interval-truncated predictable class. -/
theorem norm_interval_sq (a b : ℝ≥0) (f : PredictableHilbertLp.Space F 𝓕 μ) :
    ‖interval 𝓕 μ a b f‖ ^ 2 = ∫ p in Ioc a b ×ˢ univ, ‖f.val p‖ ^ 2
      ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  change ‖(interval 𝓕 μ a b f).val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards [interval_ae_eq 𝓕 μ a b f] with p hp
  rw [hp]
  by_cases h : p ∈ Ioc a b ×ˢ (univ : Set Ω) <;> simp [h]

/-- Exact finite-horizon product energy, with `(0,t]` endpoints. -/
theorem norm_horizon_sq (t : ℝ≥0) (f : PredictableHilbertLp.Space F 𝓕 μ) :
    ‖horizon 𝓕 μ t f‖ ^ 2 = ∫ p in Ioc 0 t ×ˢ univ, ‖f.val p‖ ^ 2
      ∂(HilbertStepEnergy.timeMeasure.prod μ) := norm_interval_sq 𝓕 μ 0 t f

end InnerProduct

end PAM.PredictableRestriction
