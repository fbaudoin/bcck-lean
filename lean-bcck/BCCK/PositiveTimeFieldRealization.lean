module
public import BCCK.PositiveTimeL2Equivalence
public import BCCK.NestedL2Sections
public import BCCK.NestedL2Rectangles
public import BCCK.ElementaryTemporalIntegral
public import PAM.TensorLpIndicator

/-! # Actual positive-real scalar realization of original nonnegative-time Hilbert rows

An actual Hilbert-to-scalar-L² isometry is lifted pointwise, transported by
the genuine original time equivalence, and realized on the scalar product
measure. Interval and section identities retain actual representatives.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.PositiveTimeFieldRealization
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Z] (η : Measure Z) [SigmaFinite η]
  (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)

/-- Pointwise realization on the unchanged original nonnegative-time measure. -/
def timeMap : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    Lp (Lp ℝ 2 η) 2 PAM.HilbertStepEnergy.timeMeasure :=
  PAM.TensorCompletion.mapLp PAM.HilbertStepEnergy.timeMeasure J

/-- Actual positive-real-time reading of original Hilbert row values. -/
def positive : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    TemporalNoise.Space (Lp ℝ 2 η) :=
  (PositiveTimeL2Equivalence.forward (Lp ℝ 2 η)).comp (timeMap η J)

/-- Original scalar positive-time/product realization of every Hilbert row class. -/
def product : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    Lp ℝ 2 (TemporalNoise.timeMeasure.prod η) :=
  (NestedL2Equivalence.equivalence TemporalNoise.timeMeasure η).toLinearIsometry.comp
    (positive η J)

/-- A literal original finite interval row. -/
def interval (a b : ℝ≥0) (v : V) : Lp V 2 PAM.HilbertStepEnergy.timeMeasure :=
  indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
    (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v

omit [SigmaFinite η] in
/-- Pointwise realization retains every literal original finite interval. -/
theorem timeMap_interval (a b : ℝ≥0) (v : V) :
    timeMap η J (interval a b v) = indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (J v) := by
  exact PAM.TensorCompletion.mapLp_indicator PAM.HilbertStepEnergy.timeMeasure J _ _ v

omit [SigmaFinite η] in
/-- The same original interval is read as its actual positive-real interval class. -/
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

omit [SigmaFinite η] in
/-- Actual positive-time representatives retain the original Hilbert row sections. -/
theorem positive_ae (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    (positive η J f : ℝ → Lp ℝ 2 η) =ᵐ[TemporalNoise.timeMeasure]
      (fun r : ℝ ↦ J (f r.toNNReal)) := by
  have hs := PositiveTimeL2Equivalence.measurePreserving_toNNReal.quasiMeasurePreserving.ae_eq_comp
    (PAM.TensorCompletion.mapLp_ae_eq PAM.HilbertStepEnergy.timeMeasure J f)
  filter_upwards [Lp.coeFn_compMeasurePreserving (timeMap η J f)
    PositiveTimeL2Equivalence.measurePreserving_toNNReal, hs] with r hr hs
  exact hr.trans hs

/-- Genuine joint scalar representatives recover the original row classes sectionwise a.e. -/
theorem product_sections (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    ∀ᵐ r ∂TemporalNoise.timeMeasure,
      (fun z ↦ product η J f (r, z)) =ᵐ[η] (J (f r.toNNReal) : Z → ℝ) := by
  have hs := NestedL2Sections.embedding_sections TemporalNoise.timeMeasure η (positive η J f)
  filter_upwards [hs, positive_ae η J f] with r hs ht
  change (fun z ↦ product η J f (r, z)) =ᵐ[η] (positive η J f r : Z → ℝ) at hs
  rw [ht] at hs
  exact hs

/-- Literal actual scalar product representative of every finite interval row. -/
theorem product_interval_ae (a b : ℝ≥0) (v : V) :
    product η J (interval a b v) =ᵐ[TemporalNoise.timeMeasure.prod η]
      (fun q ↦ (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ J v q.2) q.1) := by
  change NestedL2Embedding.embedding TemporalNoise.timeMeasure η
    (positive η J (interval a b v)) =ᵐ[_] _
  rw [positive_interval]
  exact NestedL2Rectangles.embedding_indicator_ae TemporalNoise.timeMeasure η
    measurableSet_Ioc (ElementaryTemporalIntegral.timeMeasure_Ioc_ne_top a b) _

end BCCK.PositiveTimeFieldRealization
