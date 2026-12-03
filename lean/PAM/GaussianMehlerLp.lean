module

public import PAM.ProductAverage
public import PAM.GaussianCopyLaw

/-!
# Actual Gaussian Mehler averaging on finite-exponent Lp spaces

The covariance law may be correlated or degenerate. A literal copied-coordinate integral defines
an Lp contraction for each finite exponent at least one. At exponent two it agrees with the
previous finite-product adjoint construction. No increase of exponent is proved here.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace PAM.GaussianCopyLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
variable (ν : Measure E) [IsGaussian ν]
variable (hcenter : ∀ L : StrongDual ℝ E, (∫ x, L x ∂ν) = 0)
variable (a : ℝ) (ha : |a| ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Actual independent-copy Mehler averaging on a centered Gaussian law. -/
def lpOperator (hpt : p ≠ ⊤) : Lp ℝ p ν →L[ℝ] Lp ℝ p ν :=
  (ProductAverage.operator hpt).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (mix a)
      (measurePreserving_mix ν hcenter a ha)).toContinuousLinearMap

include hcenter ha in
/-- Every input Lp class has genuinely integrable copied sections a.e. -/
theorem integrable_sections (f : Lp ℝ p ν) :
    ∀ᵐ x ∂ν, Integrable (fun y ↦ f (a • x + Real.sqrt (1 - a ^ 2) • y)) ν :=
  ProductAverage.integrable_sections (Fact.out : 1 ≤ p)
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_mix ν hcenter a ha))

/-- The continuous operator is the literal copied-coordinate integral on arbitrary Lp classes. -/
theorem lpOperator_ae_eq (hpt : p ≠ ⊤) (f : Lp ℝ p ν) :
    lpOperator ν hcenter a ha hpt f =ᵐ[ν]
      (fun x ↦ ∫ y, f (a • x + Real.sqrt (1 - a ^ 2) • y) ∂ν) := by
  have he := ProductAverage.operator_ae_eq hpt
    (Lp.compMeasurePreserving (mix a) (measurePreserving_mix ν hcenter a ha) f)
  have hr := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mix ν hcenter a ha))
  filter_upwards [he, hr] with x hx hrx
  exact hx.trans (integral_congr_ae hrx)

/-- Same-exponent contraction with constant one for correlated and singular Gaussian laws. -/
theorem norm_lpOperator_le (hpt : p ≠ ⊤) (f : Lp ℝ p ν) :
    ‖lpOperator ν hcenter a ha hpt f‖ ≤ ‖f‖ := by
  change ‖ProductAverage.value hpt
    (Lp.compMeasurePreserving (mix a) (measurePreserving_mix ν hcenter a ha) f)‖ ≤ _
  exact (ProductAverage.norm_value_le hpt _).trans_eq
    (Lp.norm_compMeasurePreserving f (measurePreserving_mix ν hcenter a ha))

end PAM.GaussianCopyLaw

namespace PAM.GaussianMehler

variable {ι : Type*} [Fintype ι] (v : ι → ℝ≥0)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Finite-product Gaussian averaging on the original coordinate variances, including zeros. -/
def lpOperator (a : ℝ) (ha : |a| ≤ 1) (hpt : p ≠ ⊤) :
    Lp ℝ p (Measure.pi (fun i ↦ gaussianReal 0 (v i))) →L[ℝ]
      Lp ℝ p (Measure.pi (fun i ↦ gaussianReal 0 (v i))) :=
  (ProductAverage.operator hpt).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (mixPi a)
      (measurePreserving_mixPi a ha v)).toContinuousLinearMap

/-- Literal section integrals represent the finite-product Gaussian Lp operator. -/
theorem lpOperator_ae_eq (a : ℝ) (ha : |a| ≤ 1) (hpt : p ≠ ⊤)
    (f : Lp ℝ p (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :
    lpOperator v a ha hpt f =ᵐ[Measure.pi (fun i ↦ gaussianReal 0 (v i))]
      (fun x ↦ ∫ y, f (mixPi a (x, y)) ∂Measure.pi (fun i ↦ gaussianReal 0 (v i))) := by
  have he := ProductAverage.operator_ae_eq hpt
    (Lp.compMeasurePreserving (mixPi a) (measurePreserving_mixPi a ha v) f)
  have hr := Measure.ae_ae_of_ae_prod
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mixPi a ha v))
  filter_upwards [he, hr] with x hx hrx
  exact hx.trans (integral_congr_ae hrx)

/-- Dimension-independent contraction at the same finite exponent. -/
theorem norm_lpOperator_le (a : ℝ) (ha : |a| ≤ 1) (hpt : p ≠ ⊤)
    (f : Lp ℝ p (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :
    ‖lpOperator v a ha hpt f‖ ≤ ‖f‖ := by
  change ‖ProductAverage.value hpt
    (Lp.compMeasurePreserving (mixPi a) (measurePreserving_mixPi a ha v) f)‖ ≤ _
  exact (ProductAverage.norm_value_le hpt _).trans_eq
    (Lp.norm_compMeasurePreserving f (measurePreserving_mixPi a ha v))

/-- The earlier adjoint-defined Gaussian L2 operator equals actual copied averaging. -/
theorem operator_eq_lpOperator (a : ℝ) (ha : |a| ≤ 1) :
    operator v a ha = lpOperator v a ha (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro g
  rw [inner_operator]
  change _ = inner ℝ g (ProductAverage.operator (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.compMeasurePreserving (mixPi a) (measurePreserving_mixPi a ha v) f))
  rw [ProductAverage.inner_operator]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_mixPi a ha v)]
    with z hz
  rw [hz]
  rfl

/-- A strong a.e. section formula for every representative of an L2 class. -/
theorem operator_ae_eq_integral (a : ℝ) (ha : |a| ≤ 1)
    (f : Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :
    operator v a ha f =ᵐ[Measure.pi (fun i ↦ gaussianReal 0 (v i))]
      (fun x ↦ ∫ y, f (mixPi a (x, y)) ∂Measure.pi (fun i ↦ gaussianReal 0 (v i))) := by
  rw [operator_eq_lpOperator]
  exact lpOperator_ae_eq v a ha _ f

/-- The strong formula also holds for any actual function representing the input L2 class. -/
theorem operator_ae_eq_integral_of_ae_eq (a : ℝ) (ha : |a| ≤ 1)
    (F : Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) (f : (ι → ℝ) → ℝ)
    (hF : F =ᵐ[Measure.pi (fun i ↦ gaussianReal 0 (v i))] f) :
    operator v a ha F =ᵐ[Measure.pi (fun i ↦ gaussianReal 0 (v i))]
      (fun x ↦ ∫ y, f (mixPi a (x, y)) ∂Measure.pi (fun i ↦ gaussianReal 0 (v i))) :=
  (operator_ae_eq_integral v a ha F).trans (ProductAverage.average_congr_ae
    ((measurePreserving_mixPi a ha v).quasiMeasurePreserving.ae_eq_comp hF))

end PAM.GaussianMehler
