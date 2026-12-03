module
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Literal Tonelli operators for original nonnegative measurable kernels -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.NonnegativeKernelOperator

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [SFinite P]

/-- Literal extended nonnegative spatial averaging on the original measure. -/
def apply (K : (X × X) × Ω → ℝ≥0∞) (f : X → ℝ≥0∞) (q : X × Ω) : ℝ≥0∞ :=
  ∫⁻ y, K ((q.1,y),q.2) * f y ∂μ

/-- Genuine joint measurability for arbitrary nonnegative original profiles. -/
theorem measurable_apply (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K)
    (f : X → ℝ≥0∞) (hf : Measurable f) : Measurable (apply μ K f) := by
  let g : (X × Ω) × X → ℝ≥0∞ := fun w ↦ K ((w.1.1,w.2),w.1.2) * f w.2
  have hg : Measurable g := by
    apply (hK.comp ?_).mul (hf.comp measurable_snd)
    fun_prop
  exact hg.lintegral_prod_right'

/-- Tonelli gives the actual expectation of every nonnegative original spatial profile. -/
theorem mean (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K)
    (p : X → X → ℝ≥0∞) (x : X) (hp : ∀ y, (∫⁻ ω, K ((x,y),ω) ∂P) = p x y)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, apply μ K f (x,ω) ∂P) = ∫⁻ y, p x y * f y ∂μ := by
  let h (ω : Ω) (y : X) := K ((x,y),ω) * f y
  have hm : Measurable (Function.uncurry h) := by
    apply (hK.comp ?_).mul (hf.comp measurable_snd)
    fun_prop
  change (∫⁻ ω, ∫⁻ y, h ω y ∂μ ∂P) = _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ ω, K ((x,y),ω) * f y ∂P) = _
  have hk : Measurable (fun ω ↦ K ((x,y),ω)) := hK.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const (f y) hk,hp y]

/-- Deterministic Tonelli reassociation of the two actual nonnegative kernels. -/
theorem reassociate (K₁ K₂ : (X × X) × Ω → ℝ≥0∞)
    (h₁ : Measurable K₁) (h₂ : Measurable K₂) (f : X → ℝ≥0∞) (hf : Measurable f)
    (x : X) (ω : Ω) :
    (∫⁻ y, (∫⁻ z, K₂ ((x,z),ω) * K₁ ((z,y),ω) ∂μ) * f y ∂μ) =
      ∫⁻ z, K₂ ((x,z),ω) * (apply μ K₁ f (z,ω)) ∂μ := by
  let h (y z : X) := K₂ ((x,z),ω) * K₁ ((z,y),ω) * f y
  have hm : Measurable (Function.uncurry h) := by
    apply ((h₂.comp ?_).mul (h₁.comp ?_)).mul (hf.comp measurable_fst) <;> fun_prop
  calc
    _ = ∫⁻ y, ∫⁻ z, h y z ∂μ ∂μ := by
      apply lintegral_congr
      intro y
      exact (lintegral_mul_const (f y) ((h₂.comp (by fun_prop)).mul (h₁.comp (by fun_prop)))).symm
    _ = ∫⁻ z, ∫⁻ y, h y z ∂μ ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      simp only [h,apply,mul_assoc]
      exact lintegral_const_mul _ ((h₁.comp (by fun_prop)).mul hf)
/-- Fixed-pair kernel composition gives the full extended nonnegative profile composition. -/
theorem flow (K₀ K₁ K₂ : (X × X) × Ω → ℝ≥0∞)
    (h₀ : Measurable K₀) (h₁ : Measurable K₁) (h₂ : Measurable K₂)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X)
    (hk : ∀ y, (fun ω ↦ K₀ ((x,y),ω)) =ᵐ[P]
      (fun ω ↦ ∫⁻ z, K₂ ((x,z),ω) * K₁ ((z,y),ω) ∂μ)) :
    (fun ω ↦ apply μ K₀ f (x,ω)) =ᵐ[P]
      (fun ω ↦ ∫⁻ z, K₂ ((x,z),ω) * (apply μ K₁ f (z,ω)) ∂μ) := by
  let a : X × Ω → ℝ≥0∞ := fun q ↦ K₀ ((x,q.1),q.2)
  let b : X × Ω → ℝ≥0∞ := fun q ↦ ∫⁻ z, K₂ ((x,z),q.2) * K₁ ((z,q.1),q.2) ∂μ
  have ha : Measurable a := h₀.comp (by fun_prop)
  have hb : Measurable b := by
    let g : (X × Ω) × X → ℝ≥0∞ := fun q ↦ K₂ ((x,q.2),q.1.2) * K₁ ((q.2,q.1.1),q.1.2)
    have hmg : Measurable g := (h₂.comp (by fun_prop)).mul (h₁.comp (by fun_prop))
    exact hmg.lintegral_prod_right'
  have hs := (Measure.ae_ae_comm (μ := μ) (ν := P)
    (measurableSet_eq_fun ha hb)).mp (ae_of_all μ hk)
  filter_upwards [hs] with ω hω
  calc
    _ = ∫⁻ y, b (y,ω) * f y ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hω] with y hy
      exact congrArg (fun z ↦ z * f y) hy
    _ = _ := reassociate μ K₁ K₂ h₁ h₂ f hf x ω
end BCCK.NonnegativeKernelOperator
