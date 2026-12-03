module

public import PAM.PredictableRestriction

/-!
# Predictable fields with square-integrable finite horizons

This domain retains actual product-a.e. equivalence, while requiring square
integrability only after restriction to each finite positive-time horizon.
It does not impose global square integrability or spatial separability.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.LocallyPredictableLp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (μ : Measure Ω)

/-- Locally square-integrable predictable product-a.e. classes. The ambient
representative need only admit a strongly predictable modification product a.e. -/
def Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (μ : Measure Ω) :
    Submodule ℝ (AEEqFun (ℝ≥0 × Ω) E (HilbertStepEnergy.timeMeasure.prod μ)) where
  carrier := {f | AEStronglyMeasurable[𝓕.predictable] f
    (HilbertStepEnergy.timeMeasure.prod μ) ∧ ∀ t : ℝ≥0,
      MemLp ((Ioc 0 t ×ˢ univ).indicator f) 2 (HilbertStepEnergy.timeMeasure.prod μ)}
  zero_mem' := by
    refine ⟨aestronglyMeasurable_zero.congr AEEqFun.coeFn_zero.symm, ?_⟩
    intro t
    apply (MemLp.zero : MemLp (0 : ℝ≥0 × Ω → E) 2
      (HilbertStepEnergy.timeMeasure.prod μ)).ae_eq
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ≥0 × Ω) (β := E)
      (μ := HilbertStepEnergy.timeMeasure.prod μ)] with p hp
    by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, hp]
  add_mem' := by
    intro f g hf hg
    refine ⟨(hf.1.add hg.1).congr (AEEqFun.coeFn_add f g).symm, ?_⟩
    intro t
    apply ((hf.2 t).add (hg.2 t)).ae_eq
    filter_upwards [AEEqFun.coeFn_add f g] with p hp
    by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, hp]
  smul_mem' := by
    intro c f hf
    refine ⟨(hf.1.const_smul c).congr (AEEqFun.coeFn_smul c f).symm, ?_⟩
    intro t
    apply ((hf.2 t).const_smul c).ae_eq
    filter_upwards [AEEqFun.coeFn_smul c f] with p hp
    by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, hp]

/-- Membership gives strongly predictable measurability up to product-a.e. equality. -/
theorem aestronglyMeasurable (f : Space E 𝓕 μ) :
    AEStronglyMeasurable[𝓕.predictable] f.val (HilbertStepEnergy.timeMeasure.prod μ) :=
  f.property.1

/-- Every finite positive-time restriction belongs to the original ambient L². -/
theorem memLp_horizon (t : ℝ≥0) (f : Space E 𝓕 μ) :
    MemLp ((Ioc 0 t ×ˢ univ).indicator f.val) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := f.property.2 t

/-- Equality in the local domain is exactly equality product a.e. -/
theorem ext_ae {f g : Space E 𝓕 μ}
    (h : f.val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] g.val) : f = g :=
  Subtype.ext (AEEqFun.ext h)

/-- Each local class has an actual strongly predictable representative, without
separability of the entire value space. -/
theorem exists_representative (f : Space E 𝓕 μ) :
    ∃ u : ℝ≥0 → Ω → E, IsStronglyPredictable 𝓕 u ∧
      (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] f.val := by
  obtain ⟨g, hg, heq⟩ := aestronglyMeasurable 𝓕 μ f
  exact ⟨Function.curry g, hg, heq.symm⟩

/-- Embed an actual strongly predictable field with finite L² energy at every horizon. -/
def ofField (u : ℝ≥0 → Ω → E) (hu : IsStronglyPredictable 𝓕 u)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) : Space E 𝓕 μ := by
  let f : AEEqFun (ℝ≥0 × Ω) E (HilbertStepEnergy.timeMeasure.prod μ) :=
    AEEqFun.mk (Function.uncurry u)
    ((hu.mono (PredictableHilbertLp.predictable_le 𝓕)).aestronglyMeasurable)
  refine ⟨f, hu.aestronglyMeasurable.congr (AEEqFun.coeFn_mk _ _).symm, ?_⟩
  intro t
  apply (hlocal t).ae_eq
  filter_upwards [AEEqFun.coeFn_mk (Function.uncurry u)
    ((hu.mono (PredictableHilbertLp.predictable_le 𝓕)).aestronglyMeasurable)] with p hp
  by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, hp, f]

/-- The field constructor retains the original physical field product a.e. -/
theorem ofField_ae_eq (u : ℝ≥0 → Ω → E) (hu : IsStronglyPredictable 𝓕 u)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) :
    (ofField 𝓕 μ u hu hlocal).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      Function.uncurry u := AEEqFun.coeFn_mk _ _

/-- Restrict a local predictable class to a globally L² predictable class. -/
def horizon (t : ℝ≥0) : Space E 𝓕 μ →ₗ[ℝ] PredictableHilbertLp.Space E 𝓕 μ where
  toFun f := ⟨(memLp_horizon 𝓕 μ t f).toLp _, by
    change AEStronglyMeasurable[𝓕.predictable]
      ((memLp_horizon 𝓕 μ t f).toLp _) (HilbertStepEnergy.timeMeasure.prod μ)
    obtain ⟨g, hg, hfg⟩ := aestronglyMeasurable 𝓕 μ f
    exact ⟨(Ioc 0 t ×ˢ univ).indicator g,
      hg.indicator (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ),
      (memLp_horizon 𝓕 μ t f).coeFn_toLp.trans hfg.indicator⟩⟩
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [(memLp_horizon 𝓕 μ t (f + g)).coeFn_toLp,
      (memLp_horizon 𝓕 μ t f).coeFn_toLp, (memLp_horizon 𝓕 μ t g).coeFn_toLp,
      AEEqFun.coeFn_add f.val g.val,
      Lp.coeFn_add ((memLp_horizon 𝓕 μ t f).toLp _)
        ((memLp_horizon 𝓕 μ t g).toLp _)] with p hfg hf hg ha hl
    change ((memLp_horizon 𝓕 μ t (f + g)).toLp _) p =
      (((memLp_horizon 𝓕 μ t f).toLp _) + ((memLp_horizon 𝓕 μ t g).toLp _)) p
    rw [hl, Pi.add_apply, hf, hg, hfg]
    by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, ha]
  map_smul' c f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [(memLp_horizon 𝓕 μ t (c • f)).coeFn_toLp,
      (memLp_horizon 𝓕 μ t f).coeFn_toLp, AEEqFun.coeFn_smul c f.val,
      Lp.coeFn_smul c ((memLp_horizon 𝓕 μ t f).toLp _)] with p hcf hf ha hl
    change ((memLp_horizon 𝓕 μ t (c • f)).toLp _) p =
      (c • ((memLp_horizon 𝓕 μ t f).toLp _)) p
    rw [hl, Pi.smul_apply, hf, hcf]
    by_cases h : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [h, ha]

/-- The global horizon class retains the original local field product a.e. -/
theorem horizon_ae_eq (t : ℝ≥0) (f : Space E 𝓕 μ) :
    (horizon 𝓕 μ t f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (Ioc 0 t ×ˢ univ).indicator f.val := (memLp_horizon 𝓕 μ t f).coeFn_toLp

/-- Restricting a local class and then restricting globally intersects the horizons. -/
theorem horizon_horizon (s t : ℝ≥0) (f : Space E 𝓕 μ) :
    PredictableRestriction.horizon 𝓕 μ s (horizon 𝓕 μ t f) = horizon 𝓕 μ (min s t) f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [PredictableRestriction.horizon_ae_eq 𝓕 μ s (horizon 𝓕 μ t f),
    horizon_ae_eq 𝓕 μ t f, horizon_ae_eq 𝓕 μ (min s t) f] with p hs ht hmin
  by_cases h0 : 0 < p.1 <;> by_cases hst : p.1 ≤ s <;> by_cases htt : p.1 ≤ t <;>
    simp_all

/-- Time zero is exactly the zero restriction. -/
theorem horizon_zero : (horizon 𝓕 μ 0 : Space E 𝓕 μ →ₗ[ℝ] _) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [horizon_ae_eq 𝓕 μ 0 f,
    Lp.coeFn_zero E 2 (HilbertStepEnergy.timeMeasure.prod μ)] with p hp hz
  exact (hp.trans (by simp)).trans hz.symm

/-- The previous globally L² predictable domain embeds in the local domain
through its identical product-a.e. class. -/
def ofGlobal : PredictableHilbertLp.Space E 𝓕 μ →ₗ[ℝ] Space E 𝓕 μ where
  toFun f := ⟨f.val.val, lpMeas.aestronglyMeasurable f,
    fun t ↦ (Lp.memLp f.val).indicator
      ((measurableSet_Ioc (a := 0) (b := t)).prod MeasurableSet.univ).nullMeasurableSet⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The global embedding preserves the exact original representative. -/
theorem ofGlobal_ae_eq (f : PredictableHilbertLp.Space E 𝓕 μ) :
    (ofGlobal 𝓕 μ f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ] f.val := ae_eq_rfl

/-- The previous global domain is injected, with no additional null identification. -/
theorem ofGlobal_injective : Function.Injective
    (ofGlobal 𝓕 μ : PredictableHilbertLp.Space E 𝓕 μ →ₗ[ℝ] _) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun q : Space E 𝓕 μ ↦ q.val) h

/-- Local horizon restriction agrees exactly with the previous global operator. -/
theorem horizon_ofGlobal (t : ℝ≥0) (f : PredictableHilbertLp.Space E 𝓕 μ) :
    horizon 𝓕 μ t (ofGlobal 𝓕 μ f) = PredictableRestriction.horizon 𝓕 μ t f := by
  apply Subtype.ext
  apply Lp.ext
  exact (horizon_ae_eq 𝓕 μ t (ofGlobal 𝓕 μ f)).trans
    (PredictableRestriction.horizon_ae_eq 𝓕 μ t f).symm

omit [NormedSpace ℝ E] in
/-- Indicator L² membership is exactly finite expected quadratic energy on the
original product-measure horizon, for any strongly measurable field. -/
theorem memLp_horizon_iff_integrableOn_norm_sq (u : ℝ≥0 × Ω → E)
    (hu : AEStronglyMeasurable u (HilbertStepEnergy.timeMeasure.prod μ)) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ univ).indicator u) 2 (HilbertStepEnergy.timeMeasure.prod μ) ↔
      IntegrableOn (fun p ↦ ‖u p‖ ^ 2) (Ioc 0 t ×ˢ univ)
        (HilbertStepEnergy.timeMeasure.prod μ) := by
  rw [memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet]
  exact memLp_two_iff_integrable_sq_norm hu.restrict

/-- Every local class has finite expected quadratic energy at every finite horizon. -/
theorem integrableOn_norm_sq (t : ℝ≥0) (f : Space E 𝓕 μ) :
    IntegrableOn (fun p ↦ ‖f.val p‖ ^ 2) (Ioc 0 t ×ˢ univ)
      (HilbertStepEnergy.timeMeasure.prod μ) :=
  (memLp_horizon_iff_integrableOn_norm_sq μ f.val f.val.aestronglyMeasurable t).mp
    (memLp_horizon 𝓕 μ t f)

/-- A strongly predictable field enters the local domain from precisely finite
expected quadratic energy on each finite horizon. -/
def ofFieldOfEnergy (u : ℝ≥0 → Ω → E) (hu : IsStronglyPredictable 𝓕 u)
    (henergy : ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2‖ ^ 2)
      (Ioc 0 t ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ)) : Space E 𝓕 μ :=
  ofField 𝓕 μ u hu (fun t ↦
    (memLp_horizon_iff_integrableOn_norm_sq μ (Function.uncurry u)
      (hu.mono (PredictableHilbertLp.predictable_le 𝓕)).aestronglyMeasurable t).mpr
        (henergy t))

/-- The finite-energy constructor preserves the actual field product a.e. -/
theorem ofFieldOfEnergy_ae_eq (u : ℝ≥0 → Ω → E) (hu : IsStronglyPredictable 𝓕 u)
    (henergy : ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2‖ ^ 2)
      (Ioc 0 t ×ˢ univ) (HilbertStepEnergy.timeMeasure.prod μ)) :
    (ofFieldOfEnergy 𝓕 μ u hu henergy).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      Function.uncurry u := ofField_ae_eq 𝓕 μ u hu _

/-- Integer horizons determine the actual product-a.e. class. The only omitted
time slice is zero, which is null for the original Lebesgue product measure. -/
theorem ext_horizon_nat [SFinite μ] {f g : Space E 𝓕 μ}
    (h : ∀ n : ℕ, horizon 𝓕 μ n f = horizon 𝓕 μ n g) : f = g := by
  apply ext_ae 𝓕 μ
  have hh (n : ℕ) : (Ioc 0 (n : ℝ≥0) ×ˢ univ).indicator f.val =ᵐ[
      HilbertStepEnergy.timeMeasure.prod μ] (Ioc 0 (n : ℝ≥0) ×ˢ univ).indicator g.val := by
    have he : (horizon 𝓕 μ n f).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
        (horizon 𝓕 μ n g).val := by rw [h n]
    exact ((horizon_ae_eq 𝓕 μ n f).symm.trans he).trans (horizon_ae_eq 𝓕 μ n g)
  have hz : ∀ᵐ p : ℝ≥0 × Ω ∂HilbertStepEnergy.timeMeasure.prod μ,
      p ∉ ({0} ×ˢ (univ : Set Ω)) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      HilbertStepLp.initial_slice_null (μ := μ) (univ : Set Ω)
  filter_upwards [ae_all_iff.mpr hh, hz] with p hp hp0
  obtain ⟨n, hn⟩ := exists_nat_ge p.1
  have hp0' : 0 < p.1 := bot_lt_iff_ne_bot.mpr (by simpa using hp0)
  simpa only [indicator_of_mem (show p ∈ Ioc 0 (n : ℝ≥0) ×ˢ (univ : Set Ω) from
    ⟨⟨hp0', hn⟩, mem_univ _⟩)] using hp n

/-- All finite horizons determine a local predictable class. -/
theorem ext_horizon [SFinite μ] {f g : Space E 𝓕 μ}
    (h : ∀ t : ℝ≥0, horizon 𝓕 μ t f = horizon 𝓕 μ t g) : f = g :=
  ext_horizon_nat 𝓕 μ (fun n ↦ h n)

end PAM.LocallyPredictableLp
