module
public import BCCK.KernelAverageCongruence

/-! # Spatial composition of jointly measurable versions on the same sample space -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.KernelFlowVersion
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [SFinite P]
  (K₀ K₁ K₂ Z₀ Z₁ Z₂ : (X × X) × Ω → ℝ≥0∞)
  (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
  (hZ₀ : Measurable Z₀) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
  (h₀ : ∀ x y, (fun ω ↦ Z₀ ((x,y),ω)) =ᵐ[P] fun ω ↦ K₀ ((x,y),ω))
  (h₁ : ∀ x y, (fun ω ↦ Z₁ ((x,y),ω)) =ᵐ[P] fun ω ↦ K₁ ((x,y),ω))
  (h₂ : ∀ x y, (fun ω ↦ Z₂ ((x,y),ω)) =ᵐ[P] fun ω ↦ K₂ ((x,y),ω))
  (hFlow : ∀ x y, (fun ω ↦ K₀ ((x,y),ω)) =ᵐ[P]
    fun ω ↦ ∫⁻ z, K₁ ((x,z),ω)*K₂ ((z,y),ω) ∂μ)

include hK₁ hK₂ hZ₁ hZ₂ h₀ h₁ h₂ hFlow in
/-- The literal composed integral is preserved under genuine fixed-pair versions. -/
theorem fixed_pair (x y : X) :
    (fun ω ↦ Z₀ ((x,y),ω)) =ᵐ[P]
      fun ω ↦ ∫⁻ z, Z₁ ((x,z),ω)*Z₂ ((z,y),ω) ∂μ := by
  let f : X × Ω → ℝ≥0∞ := fun q ↦ Z₂ ((q.1,y),q.2)
  let g : X × Ω → ℝ≥0∞ := fun q ↦ K₂ ((q.1,y),q.2)
  have hf : Measurable f := hZ₂.comp (by fun_prop)
  have hg : Measurable g := hK₂.comp (by fun_prop)
  have hinput := KernelAverageCongruence.input_ae μ P Z₁ x f g hf hg (fun z ↦ h₂ z y)
  have hrow := KernelAverageCongruence.average_ae μ P Z₁ K₁ hZ₁ hK₁ x (h₁ x) g
  exact (h₀ x y).trans ((hFlow x y).trans (hinput.trans hrow).symm)

include hK₁ hK₂ hZ₀ hZ₁ hZ₂ h₀ h₁ h₂ hFlow in
/-- For each fixed initial row, composition holds on a probability-one
event for almost every spatial endpoint. -/
theorem row (x : X) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂μ, Z₀ ((x,y),ω) = ∫⁻ z, Z₁ ((x,z),ω)*Z₂ ((z,y),ω) ∂μ := by
  have hm : Measurable (fun q : X × Ω ↦ Z₀ ((x,q.1),q.2)) := hZ₀.comp (by fun_prop)
  have hR : Measurable (fun q : X × Ω ↦ ∫⁻ z, Z₁ ((x,z),q.2)*Z₂ ((z,q.1),q.2) ∂μ) := by
    have h : Measurable (fun q : (X × Ω) × X ↦
        Z₁ ((x,q.2),q.1.2) * Z₂ ((q.2,q.1.1),q.1.2)) :=
      (hZ₁.comp (by fun_prop)).mul (hZ₂.comp (by fun_prop))
    exact h.lintegral_prod_right'
  exact (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun hm hR)).mp
    (ae_of_all μ (fixed_pair μ P K₀ K₁ K₂ Z₀ Z₁ Z₂ hK₁ hK₂ hZ₁ hZ₂
      h₀ h₁ h₂ hFlow x))

include hK₁ hK₂ hZ₀ hZ₁ hZ₂ h₀ h₁ h₂ hFlow in
/-- Operators on all nonnegative measurable inputs keep the same exact composition law. -/
theorem profile (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (fun ω ↦ NonnegativeKernelOperator.apply μ Z₀ f (x,ω)) =ᵐ[P]
      fun ω ↦ ∫⁻ z, Z₁ ((x,z),ω) * NonnegativeKernelOperator.apply μ Z₂ f (z,ω) ∂μ :=
  NonnegativeKernelOperator.flow μ P Z₀ Z₂ Z₁ hZ₀ hZ₂ hZ₁ f hf x
    (fixed_pair μ P K₀ K₁ K₂ Z₀ Z₁ Z₂ hK₁ hK₂ hZ₁ hZ₂ h₀ h₁ h₂ hFlow x)

end BCCK.KernelFlowVersion
