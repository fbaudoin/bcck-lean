module
public import BCCK.ConditionalSpatialMoments

/-! # Fixed-pair modifications preserve original spatial averages -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.KernelAverageCongruence

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [SFinite P]
  (K L : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K) (hL : Measurable L)
  (x : X) (he : ∀ y, (fun ω ↦ K ((x,y),ω)) =ᵐ[P] (fun ω ↦ L ((x,y),ω)))

include hK hL he in
/-- Every fixed row is preserved as an actual spatial class almost surely. -/
theorem row :
    ∀ᵐ ω ∂P, (fun y ↦ K ((x,y),ω)) =ᵐ[μ] fun y ↦ L ((x,y),ω) := by
  have hm : Measurable (fun q : X × Ω ↦ K ((x,q.1),q.2)) := hK.comp (by fun_prop)
  have hm' : Measurable (fun q : X × Ω ↦ L ((x,q.1),q.2)) := hL.comp (by fun_prop)
  exact (Measure.ae_ae_comm (μ := μ) (ν := P)
    (measurableSet_eq_fun hm hm')).mp (ae_of_all μ he)

include hK hL he in
/-- Fixed-pair modifications preserve every literal random input average on the original Ω. -/
theorem average_ae (f : X × Ω → ℝ≥0∞) :
    (fun ω ↦ ConditionalSpatialMoments.average μ K x f (ω,ω)) =ᵐ[P]
      (fun ω ↦ ConditionalSpatialMoments.average μ L x f (ω,ω)) := by
  filter_upwards [row μ P K L hK hL x he] with ω h
  exact lintegral_congr_ae (h.mono (fun y hy ↦ congrArg (· * f (y,ω)) hy))

/-- Fixed-coordinate modifications of a jointly measurable input preserve its original average. -/
theorem input_ae (f g : X × Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ y, (fun ω ↦ f (y,ω)) =ᵐ[P] fun ω ↦ g (y,ω)) :
    (fun ω ↦ ConditionalSpatialMoments.average μ K x f (ω,ω)) =ᵐ[P]
      (fun ω ↦ ConditionalSpatialMoments.average μ K x g (ω,ω)) := by
  have he := (Measure.ae_ae_comm (μ := μ) (ν := P)
    (measurableSet_eq_fun hf hg)).mp (ae_of_all μ h)
  filter_upwards [he] with ω hw
  exact lintegral_congr_ae (hw.mono (fun y hy ↦ congrArg (K ((x,y),ω) * ·) hy))

end BCCK.KernelAverageCongruence
