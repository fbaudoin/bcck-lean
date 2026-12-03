module
public import BCCK.PositiveTimeL2Equivalence
public import BCCK.NestedL2Sections
public import BCCK.NestedL2Rectangles
public import BCCK.ElementaryTemporalIntegral

/-! # Original scalar realization of normed-space time rows

The supplied normed-space scalar action is retained. Pointwise actual
isometries are lifted without inferring a second inner-product parent module.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.NormedTimeRowRealization
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace Z] (η : Measure Z) [SigmaFinite η]
  (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)

/-- Actual pointwise original L² isometry with the supplied scalar action. -/
def timeMap : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    Lp (Lp ℝ 2 η) 2 PAM.HilbertStepEnergy.timeMeasure where
  toLinearMap := J.toContinuousLinearMap.compLpₗ 2 PAM.HilbertStepEnergy.timeMeasure
  norm_map' f := by
    change ‖J.toContinuousLinearMap.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)
    filter_upwards [J.toContinuousLinearMap.coeFn_compLp f] with t ht
    rw [ht]
    exact J.norm_map (f t)

/-- The actual original positive-real-time reading of a nonnegative-time row. -/
def positive : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    TemporalNoise.Space (Lp ℝ 2 η) :=
  (PositiveTimeL2Equivalence.forward (Lp ℝ 2 η)).comp (timeMap η J)

/-- Genuine original scalar positive-time/product realization. -/
def product : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    Lp ℝ 2 (TemporalNoise.timeMeasure.prod η) :=
  (NestedL2Equivalence.equivalence TemporalNoise.timeMeasure η).toLinearIsometry.comp (positive η J)

/-- Actual original finite interval row under the supplied normed-space structure. -/
def interval (a b : ℝ≥0) (v : V) : Lp V 2 PAM.HilbertStepEnergy.timeMeasure :=
  indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
    (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v

omit [SigmaFinite η] in
/-- Pointwise realization retains the actual original interval class. -/
theorem timeMap_interval (a b : ℝ≥0) (v : V) :
    timeMap η J (interval a b v) = indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (J v) := by
  apply Lp.ext
  filter_upwards [J.toContinuousLinearMap.coeFn_compLp (interval a b v),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := a) (b := b))
      (hμs := by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (c := v),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := a) (b := b))
      (hμs := by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (c := J v)]
      with t ht hv hJ
  change J.toContinuousLinearMap.compLp (interval a b v) t = _
  change interval a b v t = (Ioc a b).indicator (fun _ ↦ v) t at hv
  rw [ht, hv, hJ]
  by_cases h : t ∈ Ioc a b <;> simp [h]

omit [SigmaFinite η] in
/-- Original nonnegative intervals become their literal positive-real interval classes. -/
theorem positive_interval (a b : ℝ≥0) (v : V) :
    positive η J (interval a b v) = ElementaryTemporalIntegral.interval a b (J v) := by
  unfold positive
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [timeMap_interval]
  change Lp.compMeasurePreserving Real.toNNReal
    PositiveTimeL2Equivalence.measurePreserving_toNNReal (indicatorConstLp 2 _ _ _) = _
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  have he : Real.toNNReal ⁻¹' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext r
    simp only [mem_preimage, mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
  simp only [he, ElementaryTemporalIntegral.interval]

/-- Literal original scalar interval representative in actual product measure. -/
theorem product_interval_ae (a b : ℝ≥0) (v : V) :
    product η J (interval a b v) =ᵐ[TemporalNoise.timeMeasure.prod η]
      (fun q ↦ (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ J v q.2) q.1) := by
  change NestedL2Embedding.embedding TemporalNoise.timeMeasure η
    (positive η J (interval a b v)) =ᵐ[_] _
  rw [positive_interval]
  exact NestedL2Rectangles.embedding_indicator_ae TemporalNoise.timeMeasure η
    measurableSet_Ioc (ElementaryTemporalIntegral.timeMeasure_Ioc_ne_top a b) _

omit [SigmaFinite η] in
/-- Actual lifted rows keep their original pointwise isometry classes a.e. -/
theorem timeMap_ae (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    (timeMap η J f : ℝ≥0 → Lp ℝ 2 η) =ᵐ[PAM.HilbertStepEnergy.timeMeasure]
      (fun t ↦ J (f t)) :=
  J.toContinuousLinearMap.coeFn_compLp f

omit [SigmaFinite η] in
/-- Actual positive-real sections retain the original nonnegative-time row values. -/
theorem positive_ae (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    (positive η J f : ℝ → Lp ℝ 2 η) =ᵐ[TemporalNoise.timeMeasure]
      (fun r : ℝ ↦ J (f r.toNNReal)) := by
  have hs := PositiveTimeL2Equivalence.measurePreserving_toNNReal.quasiMeasurePreserving.ae_eq_comp
    (timeMap_ae η J f)
  filter_upwards [Lp.coeFn_compMeasurePreserving (timeMap η J f)
    PositiveTimeL2Equivalence.measurePreserving_toNNReal, hs] with r hr hs
  exact hr.trans hs

/-- Genuine scalar joint representatives recover actual original row sections. -/
theorem product_sections (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    ∀ᵐ r ∂TemporalNoise.timeMeasure,
      (fun z ↦ product η J f (r, z)) =ᵐ[η] (J (f r.toNNReal) : Z → ℝ) := by
  have hs := NestedL2Sections.embedding_sections TemporalNoise.timeMeasure η (positive η J f)
  filter_upwards [hs, positive_ae η J f] with r hs ht
  change (fun z ↦ product η J f (r, z)) =ᵐ[η] (positive η J f r : Z → ℝ) at hs
  rw [ht] at hs
  exact hs

variable {A : Type*} [MeasurableSpace A] (ρ : Measure A) (e : A → ℝ × Z)
  (he : MeasurePreserving e ρ (TemporalNoise.timeMeasure.prod η))

/-- Genuine scalar reading under the proved actual coordinate measure transport. -/
def read : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ] Lp ℝ 2 ρ :=
  (Lp.compMeasurePreservingₗᵢ ℝ e he).comp (product η J)

/-- The actual coordinate reading of every original finite interval row. -/
theorem read_interval_ae (a b : ℝ≥0) (v : V) :
    read η J ρ e he (interval a b v) =ᵐ[ρ]
      (fun w ↦ (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ J v (e w).2) (e w).1) := by
  have hp := product_interval_ae η J a b v
  filter_upwards [Lp.coeFn_compMeasurePreserving (product η J (interval a b v)) he,
    he.quasiMeasurePreserving.ae_eq_comp hp] with w hw hh
  exact hw.trans hh

/-- Actual coordinate reading retains the original scalar product-space representative. -/
theorem read_ae (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    read η J ρ e he f =ᵐ[ρ] (fun w ↦ product η J f (e w)) :=
  Lp.coeFn_compMeasurePreserving _ he

end BCCK.NormedTimeRowRealization
