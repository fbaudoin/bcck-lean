module
public import BCCK.PositiveIntegralMoment

/-! # Exact moment comparisons for a nonnegative spatial average under independent sampling -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.ConditionalSpatialMoments

variable {X A Ω : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure A) (Q : Measure Ω) [IsProbabilityMeasure Q]
  (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K) (x : X)
  (f : X × A → ℝ≥0∞) (hf : Measurable f)

/-- The literal random spatial average with separately sampled data and kernel. -/
def average (q : A × Ω) : ℝ≥0∞ :=
  NonnegativeKernelOperator.apply μ K (fun y ↦ f (y,q.1)) (x,q.2)
local notation "U" => average μ K x f

include hK hf in
/-- The random-kernel spatial average is jointly measurable before integrating either sample. -/
theorem measurable_average : Measurable U := by
  let g : (A × Ω) × X → ℝ≥0∞ := fun w ↦ K ((x,w.2),w.1.2) * f (w.2,w.1.1)
  have hg : Measurable g := (hK.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  exact hg.lintegral_prod_right'

include hK hf in
/-- Replacing an independently sampled kernel by its mean gives the exact Jensen lower bound. -/
theorem lower (p : X → X → ℝ≥0∞)
    (hm : ∀ y, (∫⁻ ω, K ((x,y),ω) ∂Q) = p x y)
    (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ a, (∫⁻ y, p x y * f (y,a) ∂μ) ^ q ∂P) ≤
      ∫⁻ w, U w ^ q ∂P.prod Q := by
  have hU := measurable_average μ K hK x f hf
  rw [lintegral_prod _ (hU.pow_const q).aemeasurable]
  apply lintegral_mono
  intro a
  have hm' := NonnegativeKernelOperator.mean μ Q K hK p x hm (fun y ↦ f (y,a))
    (hf.comp (measurable_id.prodMk measurable_const))
  have hmeas : Measurable (fun ω ↦ U (a,ω)) := hU.comp (measurable_const.prodMk measurable_id)
  have h := PositiveIntegralMoment.probability_jensen Q q hq _ hmeas
  have he : (∫⁻ ω, U (a,ω) ∂Q) = ∫⁻ y, p x y * f (y,a) ∂μ := hm'
  rwa [he] at h

include hK hf in
/-- The uniform sectional moment majorant gives the exact conditional smoothing bound. -/
theorem upper (H : X → ℝ≥0∞) (hH : Measurable H)
    (hH₀ : ∀ y, H y ≠ 0) (hHtop : ∀ y, H y ≠ ⊤)
    (q : ℝ) (hq : 1 ≤ q)
    (h : ∀ y, (∫⁻ ω, K ((x,y),ω) ^ q ∂Q) ≤ H y ^ q) :
    (∫⁻ w, U w ^ q ∂P.prod Q) ≤
      ∫⁻ a, (∫⁻ y, H y * f (y,a) ∂μ) ^ q ∂P := by
  have hU := measurable_average μ K hK x f hf
  rw [lintegral_prod _ (hU.pow_const q).aemeasurable]
  apply lintegral_mono
  intro a
  exact PositiveIntegralMoment.kernel_moment μ Q q hq K hK x H (fun y ↦ f (y,a))
    hH (hf.comp (measurable_id.prodMk measurable_const)) hH₀ hHtop h
end BCCK.ConditionalSpatialMoments
