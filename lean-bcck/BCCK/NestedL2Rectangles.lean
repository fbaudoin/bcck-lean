module

public import BCCK.NestedL2Embedding

/-! # Actual rectangle representatives in the nested L² embedding

Finite-measure product rectangles are in the canonical embedding's range.
This identifies concrete generators; density and surjectivity are separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.NestedL2Rectangles
open NestedL2Representative NestedL2Embedding
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (ν : Measure T) (μ : Measure X) [SFinite ν] [SFinite μ]

/-- The product representative of a temporal indicator times a genuine spatial L² vector. -/
theorem embedding_indicator_ae {s : Set T} (hs : MeasurableSet s) (hνs : ν s ≠ ∞)
    (v : Lp ℝ 2 μ) :
    (embedding ν μ (indicatorConstLp 2 hs hνs v) : T × X → ℝ) =ᵐ[ν.prod μ]
      (fun p ↦ s.indicator (fun _ ↦ v p.2) p.1) := by
  let f := Lp.simpleFunc.indicatorConst (E := Lp ℝ 2 μ) 2 hs hνs v
  let G : SimpleFunc T (Lp ℝ 2 μ) :=
    (SimpleFunc.const T v).piecewise s hs (SimpleFunc.const T 0)
  have he : embedding ν μ (indicatorConstLp 2 hs hνs v) = elementary ν μ f :=
    embedding_elementary ν μ f
  rw [he]
  have hc : Lp.simpleFunc.toSimpleFunc f =ᵐ[ν] G :=
    Lp.simpleFunc.toSimpleFunc_indicatorConst hs hνs v
  have hG : physical μ G =ᵐ[ν.prod μ]
      (fun p ↦ s.indicator (fun _ ↦ v p.2) p.1) := by
    have hz : ∀ᵐ x ∂μ, (0 : Lp ℝ 2 μ) x = 0 := Lp.coeFn_zero ℝ 2 μ
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_physical μ G)
      (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).indicator
        (hs.preimage measurable_fst)))).mpr
    apply Filter.Eventually.of_forall
    intro t
    filter_upwards [hz] with x hx
    by_cases ht : t ∈ s
    · simp [physical, G, ht]
    · simpa [physical, G, ht] using hx
  exact (realize_ae ν μ (Lp.simpleFunc.toSimpleFunc f) _).trans
    ((physical_congr ν μ _ _ hc).trans hG)

/-- Every original finite-measure scalar rectangle is an actual nested L² image. -/
theorem rectangle_in_range {s : Set T} {u : Set X}
    (hs : MeasurableSet s) (hu : MeasurableSet u) (hνs : ν s ≠ ∞) (hμu : μ u ≠ ∞)
    (c : ℝ) :
    indicatorConstLp 2 (hs.prod hu) (by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hνs hμu) c ∈
      Set.range (embedding ν μ) := by
  let v := indicatorConstLp 2 hu hμu c
  refine ⟨indicatorConstLp 2 hs hνs v, ?_⟩
  apply Lp.ext
  have hv : (fun p : T × X ↦ v p.2) =ᵐ[ν.prod μ]
      (fun p ↦ u.indicator (fun _ ↦ c) p.2) :=
    by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
        ((measurable_const.indicator hu).comp measurable_snd))).mpr
      exact Filter.Eventually.of_forall (fun _ ↦ indicatorConstLp_coeFn)
  filter_upwards [embedding_indicator_ae ν μ hs hνs v,
    indicatorConstLp_coeFn (p := 2) (hs := hs.prod hu)
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hνs hμu) (c := c), hv]
    with p hp hr hvp
  rw [hp, hr]
  by_cases ht : p.1 ∈ s <;> by_cases hx : p.2 ∈ u
    <;> simp_all [Set.mem_prod]

end BCCK.NestedL2Rectangles
