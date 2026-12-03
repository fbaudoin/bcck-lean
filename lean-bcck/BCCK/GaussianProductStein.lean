module
public import BCCK.CylinderPolynomialGrowth
public import BCCK.GivenGaussianStein
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Original given-W integration by parts with actual cylinder products

The ordinary product rule and proved polynomial-growth calculus derive the
full product test identity on the SAME original noise and probability space.
No row-adjoint identity or Malliavin-domain conclusion is assumed.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.GaussianProductStein
open CylinderPolynomialGrowth
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

/-- Actual original Gaussian product integration by parts, with growth and every
integrability derived from the ordinary constituent cylinders. -/
theorem integral_noise_mul_product (n : ℕ) (h : Fin (n + 1) → TemporalNoise.Space H)
    (f g : (Fin (n + 1) → ℝ) → ℝ)
    (Lf Lg : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (Lf z) z) (hg : ∀ z, HasFDerivAt g (Lg z) z)
    (hLf : Continuous Lf) (hLg : Continuous Lg)
    (hfb : Growth f) (hgb : Growth g) (hLfb : Growth Lf) (hLgb : Growth Lg)
    (i : Fin (n + 1)) :
    (∫ ω, D.W (h i) ω *
      (f (fun j ↦ D.W (h j) ω) * g (fun j ↦ D.W (h j) ω)) ∂P) =
      ∫ ω, g (fun j ↦ D.W (h j) ω) *
          Lf (fun j ↦ D.W (h j) ω) (fun j ↦ inner ℝ (h j) (h i)) +
        f (fun j ↦ D.W (h j) ω) *
          Lg (fun j ↦ D.W (h j) ω) (fun j ↦ inner ℝ (h j) (h i)) ∂P := by
  let L := fun z ↦ f z • Lg z + g z • Lf z
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun z ↦ (hf z).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun z ↦ (hg z).continuousAt)
  have hL : Continuous L := (hfc.smul hLg).add (hgc.smul hLf)
  have hd (z) : HasFDerivAt (fun x ↦ f x * g x) (L z) z := (hf z).mul (hg z)
  have hp : Growth (fun z ↦ f z * g z) := hfb.mul hgb
  have hlp : Growth L := (hfb.smul hLgb).add (hgb.smul hLfb)
  obtain ⟨C, _, k, hb⟩ := hp
  obtain ⟨C', _, k', hb'⟩ := hlp
  have he := GivenGaussianStein.integral_noise_mul D n h (fun z ↦ f z * g z) L hd hL
    C C' k k' hb hb' i
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall (fun ω ↦ ?_)))
  simp only [L, add_apply, smul_apply, smul_eq_mul]
  ring

end BCCK.GaussianProductStein
