module
public import BCCK.AdmissiblePotential

/-! # Nonnegative scaling of the literal extended absolute covariance potential -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.AbsolutePotentialScaling

/-- The original extended potential keeps the exact positive scalar, even at infinite values. -/
theorem nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (ψ : X → ℝ) (hψ : Measurable ψ) (A : ℝ) (hA : 0 ≤ A) (x : X) :
    AdmissibleTests.absolutePotential μ K (fun y ↦ A*ψ y) x =
      ENNReal.ofReal A*AdmissibleTests.absolutePotential μ K ψ x := by
  let f := fun y ↦ K x y*ENNReal.ofReal |ψ y|
  have hf : Measurable f := (hK.comp (measurable_const.prodMk measurable_id)).mul
    (measurable_norm.comp hψ).ennreal_ofReal
  calc
    _ = ∫⁻ y, ENNReal.ofReal A*f y ∂μ := by
      apply lintegral_congr
      intro y
      change K x y*ENNReal.ofReal |A*ψ y| = _
      rw [abs_mul,abs_of_nonneg hA,ENNReal.ofReal_mul hA]
      dsimp only [f]
      ring
    _ = _ := lintegral_const_mul _ hf
end BCCK.AbsolutePotentialScaling
