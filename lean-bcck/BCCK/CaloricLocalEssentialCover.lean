module

public import BCCK.CaloricSliceEssential
public import BCCK.CaloricInteriorCover

/-! # Countable spatial covers for essential bounds at each original time -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.CaloricLocalEssentialCover
open CaloricWindowBounds

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HereditarilyLindelofSpace X] (μ : Measure X)

/-- A local bound on honest spatial neighborhoods holds almost everywhere
on the region. The subcover is chosen separately for each time section. -/
theorem ae_of_local {U : Set X} (hU : MeasurableSet U) (P : X → Prop)
    (h : ∀ x ∈ U, ∃ r > 0, ∀ᵐ y ∂μ.restrict (Metric.ball x r), P y) :
    ∀ᵐ y ∂μ.restrict U, P y := by
  classical
  have hcover (x : U) := h x x.property
  choose r hr hAE using hcover
  let W : U → Set X := fun x ↦ Metric.ball x (r x)
  have hs : U ⊆ ⋃ x, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨J,hJ,hsub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover W
    (fun _ ↦ Metric.isOpen_ball) hs
  let : Countable J := hJ.to_subtype
  have hmem (x : J) : ∀ᵐ y ∂μ, y ∈ W x.val → P y :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (hAE x.val)
  filter_upwards [(ae_all_iff.mpr hmem).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ := μ) hU] with x hAE' hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hsub hx)
  exact hAE' ⟨i,hi⟩ hxi

/-- All-time essential bounds follow from fixed-time spatial neighborhoods,
retaining the original definition of the time-window supremum. -/
theorem limsup_le_of_local (I : Set ℝ) (U : Set X) [NeBot (window μ I U)] (hU : MeasurableSet U)
    (u : ℝ × X → ℝ) (hb : Bounded (window μ I U) u) (B : ℝ)
    (h : ∀ t ∈ I, ∀ x ∈ U, ∃ r > 0, ∀ᵐ y ∂μ.restrict (Metric.ball x r), u (t,y) ≤ B) :
    (window μ I U).limsup u ≤ B := by
  apply limsup_le_of_le hb.2.isCoboundedUnder_flip
  exact eventually_window.mpr (fun t ht ↦ ae_of_local μ hU (fun y ↦ u (t,y) ≤ B) (h t ht))

end BCCK.CaloricLocalEssentialCover
