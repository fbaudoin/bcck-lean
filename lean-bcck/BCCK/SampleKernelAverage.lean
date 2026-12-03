module
public import BCCK.KernelAverageCongruence

/-! # Original samplewise spatial averagings with jointly measurable random inputs -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SampleKernelAverage

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ]
  (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K)
  (f : X × Ω → ℝ≥0∞) (hf : Measurable f)

/-- The actual profile resulting from a literal same-sample spatial integral. -/
def apply (q : X × Ω) : ℝ≥0∞ :=
  ∫⁻ y, K ((q.1,y),q.2)*f (y,q.2) ∂μ

include hK hf in
/-- The actual output is jointly measurable in original space and sample. -/
theorem measurable_apply : Measurable (apply μ K f) := by
  let g : (X × Ω) × X → ℝ≥0∞ := fun q ↦ K ((q.1.1,q.2),q.1.2)*f (q.2,q.1.2)
  have hg : Measurable g := (hK.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  exact hg.lintegral_prod_right'

variable (P : Measure Ω) [SFinite P]
  (L : (X × X) × Ω → ℝ≥0∞) (hL : Measurable L)
  (g : X × Ω → ℝ≥0∞) (hg : Measurable g)

include hK hL hf hg in
/-- Kernel and input modifications preserve the literal output at each fixed original point. -/
theorem congr_ae (he : ∀ x y, (fun ω ↦ K ((x,y),ω)) =ᵐ[P] fun ω ↦ L ((x,y),ω))
    (hf' : ∀ y, (fun ω ↦ f (y,ω)) =ᵐ[P] fun ω ↦ g (y,ω)) (x : X) :
    (fun ω ↦ apply μ K f (x,ω)) =ᵐ[P] fun ω ↦ apply μ L g (x,ω) :=
  (KernelAverageCongruence.average_ae μ P K L hK hL x (he x) f).trans
    (KernelAverageCongruence.input_ae μ P L x f g hf hg hf')

end BCCK.SampleKernelAverage
