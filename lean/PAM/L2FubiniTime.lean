module

public import PAM.L2Fubini
public import PAM.OrderedWienerFirst

/-!
# Onto L² Fubini for nonnegative time and a finite sample measure

The constant full filtration has exactly the product measurable space. The
proved predictable rectangle density therefore proves onto-ness of the
constructed product realization. No extra separability assumption is used.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.L2Fubini

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- The constant full filtration generates exactly the product measurable space. -/
theorem predictable_top_eq :
    (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)).predictable =
      (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := ⊤
  apply le_antisymm
  · exact PredictableHilbertLp.predictable_le 𝓕
  · have hf : @Measurable (ℝ≥0 × Ω) ℝ≥0 𝓕.predictable inferInstance Prod.fst :=
      OrderedWienerFirst.measurable_fst_predictable 𝓕
    have hs : @Measurable (ℝ≥0 × Ω) Ω 𝓕.predictable inferInstance Prod.snd := by
      intro A hA
      have he : (Prod.snd : ℝ≥0 × Ω → Ω) ⁻¹' A = ({0} ×ˢ A) ∪ (Ioi 0 ×ˢ A) := by
        ext p
        simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_Ioi]
        constructor
        · intro hp
          by_cases ht : p.1 = 0
          · exact Or.inl ⟨ht, hp⟩
          · exact Or.inr ⟨lt_of_le_of_ne bot_le (Ne.symm ht), hp⟩
        · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
      have hm := (measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) hA).union
        (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := 0) hA)
      exact he.symm ▸ hm
    have hi : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) 𝓕.predictable inferInstance id :=
      hf.prodMk hs
    exact hi

variable (μ : Measure Ω) [IsFiniteMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A literal finite product rectangle is the realization of its scalar-time
indicator and its original random-vector indicator. -/
theorem row_rectangle (a b : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A)
    (v : E) (hprod : (HilbertStepEnergy.timeMeasure.prod μ) (Ioc a b ×ˢ A) ≠ ∞) :
    row HilbertStepEnergy.timeMeasure μ
      (indicatorConstLp 2 hA (measure_ne_top μ A) v)
      (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)) =
      indicatorConstLp 2 (measurableSet_Ioc.prod hA) hprod v := by
  apply Lp.ext
  filter_upwards [row_ae_eq HilbertStepEnergy.timeMeasure μ
      (indicatorConstLp 2 hA (measure_ne_top μ A) v)
      (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)),
    (Measure.quasiMeasurePreserving_fst (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioc (a := a) (b := b))
        (hμs := by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (c := (1 : ℝ))),
    (Measure.quasiMeasurePreserving_snd (μ := HilbertStepEnergy.timeMeasure) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hA) (hμs := measure_ne_top μ A) (c := v)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioc.prod hA)
      (hμs := hprod) (c := v)] with p hp ht hω hi
  simp only [Function.comp_apply] at ht hω
  rw [hp, ht, hω, hi]
  by_cases hs : p.1 ∈ Ioc a b <;> by_cases hA : p.2 ∈ A <;> simp [hs, hA]

/-- The original completed tensor product realization is onto product L² for
nonnegative time and any finite sample measure. -/
theorem surjective_realize_time :
    Function.Surjective (realize (E := E) HilbertStepEnergy.timeMeasure μ) := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := ⊤
  let R := LinearMap.range (realize (E := E) HilbertStepEnergy.timeMeasure μ).toLinearMap
  have hR : IsClosed (R : Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))) :=
    isClosed_range_realize _ μ
  have hrect : ∀ s ∈ PredictableRectangles.rectangles 𝓕,
      ∀ (hs : MeasurableSet s)
        (hfin : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞), ∀ v : E,
      indicatorConstLp 2 hs hfin v ∈ R := by
    rintro s (⟨a, b, A, _, hA, rfl⟩ | ⟨A, hA, rfl⟩) hs hfin v
    · refine ⟨((indicatorConstLp 2 hA (measure_ne_top μ A) v ⊗ₜ[ℝ]
          indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
            (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) (1 : ℝ) :
          Lp E 2 μ ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
          Completion (Lp E 2 μ ⊗[ℝ] Lp ℝ 2 HilbertStepEnergy.timeMeasure)), ?_⟩
      rw [LinearIsometry.coe_toLinearMap, realize_tmul]
      exact row_rectangle μ a b A hA v hfin
    · have hz : indicatorConstLp 2 hs hfin v = 0 := by
        apply norm_eq_zero.mp
        rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real,
          HilbertStepLp.initial_slice_null]
        norm_num
      rw [hz]
      exact R.zero_mem
  intro f
  apply PredictableLpDensity.mem_of_aestronglyMeasurable 𝓕 R hR hrect f
  change AEStronglyMeasurable[(⊤ : Filtration ℝ≥0
    (inferInstance : MeasurableSpace Ω)).predictable] f _
  rw [predictable_top_eq]
  exact Lp.aestronglyMeasurable f

/-- The actual uncurry map is onto full product L². -/
theorem surjective_uncurry_time :
    Function.Surjective (uncurry (E := E) HilbertStepEnergy.timeMeasure μ) := by
  intro f
  obtain ⟨h, hh⟩ := surjective_realize_time μ f
  refine ⟨ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure h, ?_⟩
  change realize HilbertStepEnergy.timeMeasure μ
    ((ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure).symm
      (ScalarTensorLp.equivalence (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure h)) = f
  rw [LinearIsometryEquiv.symm_apply_apply, hh]

/-- Genuine L² Fubini isometric equivalence, from product classes to iterated
classes. Strong measurability is intrinsic to the constructed L² classes. -/
def equivalence : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) ≃ₗᵢ[ℝ]
    Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure :=
  (LinearIsometryEquiv.ofSurjective (uncurry HilbertStepEnergy.timeMeasure μ)
    (surjective_uncurry_time μ)).symm

/-- Fubini uncurrying a literal finite scalar-time/random-vector row is exact. -/
theorem equivalence_symm_row (r : Lp E 2 μ) (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    (equivalence (E := E) μ).symm (ScalarTensorLp.row (S := Lp E 2 μ) HilbertStepEnergy.timeMeasure r h) =
      row HilbertStepEnergy.timeMeasure μ r h :=
  uncurry_row _ μ r h

end PAM.L2Fubini
