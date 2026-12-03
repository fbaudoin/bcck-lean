module

public import BCCK.PredictableRowIntegral
public import Mathlib.Probability.Process.Predictable

/-! # The conventional predictable sigma algebra with original positive-time measure

Nonnegative time supplies the bottom required by Mathlib's predictable sigma
algebra. Its measure is the actual pushforward of original positive real time
and the constructed complete Gaussian probability law, without replacing that
law or assuming finite time horizon.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableSigma
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The same completed natural filtration indexed by nonnegative times. -/
def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (IsonormalConstruction.Sample ι)) where
  seq t := TemporalNoise.filtration basis (t : ℝ)
  mono' := fun _ _ h ↦ (TemporalNoise.filtration basis).mono h
  le' t := (TemporalNoise.filtration basis).le (t : ℝ)

/-- The conventional predictable sigma algebra, not an intrinsic closure definition. -/
@[instance_reducible]
def sigma : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := (filtration basis).predictable

omit [CompleteSpace H] in
/-- All predictable events are measurable in the original time-probability product. -/
theorem sigma_le : sigma basis ≤ (inferInstance : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι)) := by
  apply MeasurableSpace.generateFrom_le
  intro s hs
  rcases hs with ⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩
  · exact (measurableSet_singleton (0 : ℝ≥0)).prod ((filtration basis).le 0 A hA)
  · exact measurableSet_Ioi.prod ((filtration basis).le t A hA)

/-- Actual transport of positive real time to nonnegative time. -/
def lift (p : ℝ × IsonormalConstruction.Sample ι) : ℝ≥0 × IsonormalConstruction.Sample ι :=
  (p.1.toNNReal, p.2)

omit [CompleteSpace H] in
/-- The time transport is measurable for the conventional predictable sigma algebra. -/
theorem measurable_lift : @Measurable _ _ inferInstance (sigma basis) lift := by
  have hm : Measurable (lift : ℝ × IsonormalConstruction.Sample ι →
      ℝ≥0 × IsonormalConstruction.Sample ι) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hm.mono le_rfl (sigma_le basis)

/-- The actual original product measure. -/
abbrev physicalMeasure := TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)

/-- The conventional predictable space with the literal pushforward of original physical measure. -/
def measure : @Measure (ℝ≥0 × IsonormalConstruction.Sample ι) (sigma basis) :=
  @Measure.map _ _ inferInstance (sigma basis) lift physicalMeasure

omit [CompleteSpace H] in
/-- The transport is genuinely measure preserving, not a postulated norm equality. -/
theorem measurePreserving_lift : @MeasurePreserving _ _ inferInstance (sigma basis)
    lift physicalMeasure (measure basis) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := sigma basis
  exact ⟨measurable_lift basis, rfl⟩

/-- Genuine conventional predictable Hilbert-valued L². -/
abbrev Space := @Lp (ℝ≥0 × IsonormalConstruction.Sample ι) H (sigma basis) _ 2 (measure basis)

/-- Pullback embeds conventional predictable L² isometrically into original physical L². -/
def pullback : Space basis →ₗᵢ[ℝ] Lp H 2 (physicalMeasure (ι := ι)) := by
  letI : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := sigma basis
  exact Lp.compMeasurePreservingₗᵢ ℝ lift (measurePreserving_lift basis)

omit [CompleteSpace H] in
/-- The chosen physical representative really pulls back the conventional predictable representative. -/
theorem pullback_ae (f : Space basis) :
    (pullback basis f : ℝ × IsonormalConstruction.Sample ι → H) =ᵐ[physicalMeasure]
      (fun p ↦ f (lift p)) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := sigma basis
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_lift basis)

/-- Conventional predictable L² realizes a closed subspace of original physical L². -/
theorem isClosed_range_pullback : IsClosed (Set.range (pullback basis)) :=
  (pullback basis).isometry.isUniformInducing.isComplete_range.isClosed

omit [CompleteSpace H] in
/-- Predictable rectangles use the same completed past as the constructed row integral. -/
theorem measurableSet_box (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) :
    MeasurableSet[sigma basis] (Ioc a b ×ˢ S) :=
  measurableSet_predictable_Ioc_prod a b hS

/-- Literal pullback of a predictable interval rectangle to original real time. -/
theorem preimage_box (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι)) :
    lift ⁻¹' (Ioc a b ×ˢ S) = Ioc (a : ℝ) b ×ˢ S := by
  ext p
  simp only [mem_preimage, mem_prod, mem_Ioc, lift,
    Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]

omit [CompleteSpace H] in
/-- The predictable rectangle has the original product measure, hence finite measure. -/
theorem measure_box (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) :
    measure basis (Ioc a b ×ˢ S) =
      TemporalNoise.timeMeasure (Ioc (a : ℝ) b) * IsonormalConstruction.law ι S := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := sigma basis
  rw [measure, Measure.map_apply (measurable_lift basis) (measurableSet_box basis a b S hS),
    preimage_box, physicalMeasure, Measure.prod_prod]

omit [CompleteSpace H] in
/-- Bounded predictable rectangles have genuinely finite measure even on infinite time-space. -/
theorem measure_box_ne_top (a b : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) :
    measure basis (Ioc a b ×ˢ S) ≠ ∞ := by
  rw [measure_box basis a b S hS]
  exact ENNReal.mul_ne_top (ElementaryTemporalIntegral.timeMeasure_Ioc_ne_top a b)
    (measure_ne_top _ _)

/-- An actual predictable event supplies an actual square-integrable row coefficient. -/
def eventCoefficient (a : ℝ≥0) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) :
    ElementaryTemporalIntegral.coefficients basis a :=
  ⟨S.indicator (fun _ ↦ (1 : ℝ)), measurable_const.indicator hS,
    (memLp_const (1 : ℝ)).indicator ((TemporalNoise.filtration basis).le (a : ℝ) S hS).nullMeasurableSet⟩

/-- Every conventional predictable rectangle is realized by the actual elementary integral domain. -/
theorem box_in_range (a b : ℝ≥0) (hab : a ≤ b) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    pullback basis (indicatorConstLp 2 (measurableSet_box basis a b S hS)
      (measure_box_ne_top basis a b S hS) v) ∈ Set.range (PredictableRowIntegral.field basis) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := sigma basis
  let r : PredictableRowIntegral.Row basis :=
    ⟨a, b, hab, v, eventCoefficient basis a S hS⟩
  have he : pullback basis (indicatorConstLp 2 (measurableSet_box basis a b S hS)
      (measure_box_ne_top basis a b S hS) v) =
      ElementaryTemporalIntegral.fieldMap basis a b v r.coefficient := by
    change Lp.compMeasurePreserving lift (measurePreserving_lift basis) _ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    apply Lp.ext
    have hfin : physicalMeasure (lift ⁻¹' (Ioc a b ×ˢ S)) ≠ ∞ := by
      rw [(measurePreserving_lift basis).measure_preimage
        ((measurableSet_box basis a b S hS).nullMeasurableSet)]
      exact measure_box_ne_top basis a b S hS
    filter_upwards [indicatorConstLp_coeFn (p := 2)
        (hs := (measurableSet_box basis a b S hS).preimage (measurable_lift basis))
        (hμs := hfin) (c := v),
      ElementaryTemporalIntegral.fieldMap_ae basis a b v r.coefficient] with p hp hr
    rw [hp, hr, preimage_box]
    by_cases ht : p.1 ∈ Ioc (a : ℝ) b <;> by_cases hω : p.2 ∈ S
      <;> simp [ElementaryTemporalIntegral.elementaryField, r, eventCoefficient, ht, hω]
  rw [he, PredictableRowIntegral.range_field_span]
  exact subset_closure (Submodule.subset_span ⟨r, rfl⟩)

end BCCK.PredictableSigma
