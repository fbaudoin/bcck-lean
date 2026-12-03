module

public import BCCK.CaloricContinuousVersion

/-! # The continuous caloric version agrees with the original continuous heat rows -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace BCCK.CaloricVersionRead
open CaloricInteriorGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsOpenPosMeasure] (dw : ℝ) (D : Cylinder X)

/-- On a fixed time slice, full support identifies the continuous version
at every spatial point with the same continuous original function. -/
theorem eq_at (v : region dw D → ℝ) (hv : Continuous v) (t : ℝ)
    (ht : t ∈ Ioo (D.time-D.radius^dw) D.time) (g : X → ℝ) (hg : Continuous g)
    (he : ∀ᵐ x ∂μ.restrict (Metric.ball D.center D.radius),
      ∃ hx : (t,x) ∈ region dw D, v ⟨(t,x),hx⟩ = g x)
    (x : X) (hx : x ∈ Metric.ball D.center D.radius) : v ⟨(t,x),⟨ht,hx⟩⟩ = g x := by
  classical
  let U := Metric.ball D.center D.radius
  let V (x : U) : region dw D := ⟨(t,x.val),⟨ht,x.property⟩⟩
  let f (x : X) := if h : x ∈ U then v (V ⟨x,h⟩) else 0
  have hV : Continuous V :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ee : (fun x : U ↦ f x) = v ∘ V := by
      funext x
      simp only [f,dite_eq_left x.property,Function.comp_apply]
    change Continuous (fun x : U ↦ f x)
    rw [ee]
    exact hv.comp hV
  have hep : f =ᵐ[μ.restrict U] g := by
    filter_upwards [he,ae_restrict_mem (μ := μ) Metric.isOpen_ball.measurableSet] with y hy hyU
    obtain ⟨h,hh⟩ := hy
    simpa only [f,dite_eq_left hyU,V] using hh
  have hall := Measure.eqOn_open_of_ae_eq hep Metric.isOpen_ball hf hg.continuousOn
  have hxU : x ∈ U := hx
  simpa only [f,dite_eq_left hxU,V] using hall hxU

end BCCK.CaloricVersionRead
