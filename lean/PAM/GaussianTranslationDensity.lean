module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Translation densities for finite Gaussian laws

The scalar density identity is the square-completion change of measure. All laws
here are actual Gaussian measures, without a variational assumption.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace PAM.GaussianTranslationDensity

/-- The logarithm of the scalar standard-Gaussian translation density. -/
def scalarLogDensity (a x : ℝ) : ℝ := a * x - a ^ 2 / 2

/-- The scalar standard-Gaussian translation density, as a nonnegative real. -/
def scalarDensity (a x : ℝ) : ℝ := Real.exp (scalarLogDensity a x)

lemma measurable_scalarDensity (a : ℝ) : Measurable (scalarDensity a) := by
  unfold scalarDensity scalarLogDensity
  fun_prop

lemma scalarDensity_pos (a x : ℝ) : 0 < scalarDensity a x := Real.exp_pos _

lemma integrable_scalarDensity (a : ℝ) : Integrable (scalarDensity a) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).mul_const
    (Real.exp (-(a ^ 2 / 2)))
  unfold scalarDensity scalarLogDensity
  simpa only [Real.exp_sub, Real.exp_neg, div_eq_mul_inv] using h

lemma gaussianPDFReal_shift (a x : ℝ) :
    gaussianPDFReal a 1 x = gaussianPDFReal 0 1 x * scalarDensity a x := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, scalarDensity, scalarLogDensity]
  have h : -(x - a) ^ 2 / (2 * 1) = -x ^ 2 / (2 * 1) + (a * x - a ^ 2 / 2) := by
    ring
  rw [h, Real.exp_add]
  ring

lemma gaussianPDF_shift (a x : ℝ) :
    gaussianPDF a 1 x = gaussianPDF 0 1 x * ENNReal.ofReal (scalarDensity a x) := by
  change ENNReal.ofReal (gaussianPDFReal a 1 x) = _
  rw [gaussianPDFReal_shift, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- Exact Cameron--Martin density for a scalar standard Gaussian translation. -/
theorem gaussianReal_shift_withDensity (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (scalarDensity a x)) := by
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_mul]
  · congr 1
    funext x
    exact gaussianPDF_shift a x
  · exact measurable_gaussianPDF 0 1
  · exact (measurable_scalarDensity a).ennreal_ofReal

/-- Scalar translated expectation, with the exact unnormalised density. -/
theorem integral_gaussianReal_shift (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal a 1 =
      ∫ x, scalarDensity a x * f x ∂gaussianReal 0 1 := by
  rw [gaussianReal_shift_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_scalarDensity a).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (scalarDensity_pos _ _).le, smul_eq_mul]

lemma integral_scalarDensity (a : ℝ) :
    ∫ x, scalarDensity a x ∂gaussianReal 0 1 = 1 := by
  simpa using (integral_gaussianReal_shift a (fun _ ↦ 1)).symm

/-- The exact entropy cost is half the squared shift. -/
theorem integral_scalarLogDensity_shift (a : ℝ) :
    ∫ x, scalarLogDensity a x ∂gaussianReal a 1 = a ^ 2 / 2 := by
  simp only [scalarLogDensity]
  rw [integral_sub ((IsGaussian.integrable_fun_id (μ := gaussianReal a 1)).const_mul a)
      (integrable_const _), integral_const_mul, integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul]
  ring

variable {ι : Type*} [Fintype ι]

/-- Standard Gaussian coordinates, including the empty index type. -/
def standardProduct : Measure (ι → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)

instance isGaussian_standardProduct : IsGaussian (standardProduct : Measure (ι → ℝ)) := by
  apply (isGaussian_map_equiv_iff
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm).mp
  change IsGaussian ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map (WithLp.toLp 2))
  rw [map_pi_eq_stdGaussian]
  infer_instance

instance isProbabilityMeasure_standardProduct :
    IsProbabilityMeasure (standardProduct : Measure (ι → ℝ)) := by
  unfold standardProduct
  infer_instance

/-- The exact product translation density. -/
def productDensity (a x : ι → ℝ) : ℝ := ∏ i, scalarDensity (a i) (x i)

lemma productDensity_pos (a x : ι → ℝ) : 0 < productDensity a x := by
  exact Finset.prod_pos (fun _ _ ↦ scalarDensity_pos _ _)

lemma measurable_productDensity (a : ι → ℝ) : Measurable (productDensity a) := by
  unfold productDensity
  exact Finset.measurable_prod _ (fun i _ ↦ (measurable_scalarDensity (a i)).comp
    (measurable_pi_apply i))

lemma integrable_productDensity (a : ι → ℝ) :
    Integrable (productDensity a) standardProduct := by
  exact Integrable.fintype_prod (fun i ↦ integrable_scalarDensity (a i))

/-- The actual product Gaussian has the product of its scalar translation densities. -/
theorem product_shift_withDensity (a : ι → ℝ) :
    Measure.pi (fun i ↦ gaussianReal (a i) 1) = standardProduct.withDensity
      (fun x ↦ ENNReal.ofReal (productDensity a x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_productDensity a).restrict
      (Filter.Eventually.of_forall (fun x ↦ (productDensity_pos a x).le))]
  change ENNReal.ofReal (∫ x, ∏ i, scalarDensity (a i) (x i)
    ∂(Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg
      (fun x ↦ (scalarDensity_pos (a i) x).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_shift_withDensity (a i), withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_scalarDensity (a i)).restrict
      (Filter.Eventually.of_forall (fun x ↦ (scalarDensity_pos (a i) x).le))]

/-- Actual translation of the finite standard Gaussian product. -/
theorem standardProduct_map_add (a : ι → ℝ) :
    standardProduct.map (fun x ↦ x + a) = Measure.pi (fun i ↦ gaussianReal (a i) 1) := by
  change (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
    (fun x i ↦ x i + a i) = _
  rw [Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    (f := fun i (x : ℝ) ↦ x + a i) (fun _ ↦ (by fun_prop))]
  simp only [gaussianReal_map_add_const, zero_add]

/-- Change of measure for arbitrary real expectations under the actual finite shift. -/
theorem integral_product_shift (a : ι → ℝ) (f : (ι → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi (fun i ↦ gaussianReal (a i) 1))) :
    ∫ x, f (x + a) ∂standardProduct =
      ∫ x, productDensity a x * f x ∂standardProduct := by
  rw [← integral_map (by fun_prop) (by rwa [standardProduct_map_add]),
    standardProduct_map_add, product_shift_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_productDensity a).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (productDensity_pos _ _).le, smul_eq_mul]

/-- The log-density in finite coordinates; its entropy cost is independent of dimension. -/
def productLogDensity (a x : ι → ℝ) : ℝ := ∑ i, scalarLogDensity (a i) (x i)

lemma productDensity_eq_exp (a x : ι → ℝ) :
    productDensity a x = Real.exp (productLogDensity a x) := by
  simp only [productDensity, scalarDensity, productLogDensity, Real.exp_sum]

lemma integral_productLogDensity_shift (a : ι → ℝ) :
    ∫ x, productLogDensity a x ∂Measure.pi (fun i ↦ gaussianReal (a i) 1) =
      (∑ i, (a i) ^ 2) / 2 := by
  unfold productLogDensity
  have hi (i : ι) : Integrable (scalarLogDensity (a i)) (gaussianReal (a i) 1) := by
    exact ((IsGaussian.integrable_fun_id (μ := gaussianReal (a i) 1)).const_mul
      (a i)).sub (integrable_const _)
  rw [integral_finsetSum _ (fun i _ ↦ integrable_comp_eval (hi i))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_comp_eval (hi i).aestronglyMeasurable, integral_scalarLogDensity_shift]

lemma productLogDensity_euclidean (a : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    productLogDensity (WithLp.ofLp a) x =
      inner ℝ a (WithLp.toLp 2 x) - ‖a‖ ^ 2 / 2 := by
  simp only [productLogDensity, scalarLogDensity, Finset.sum_sub_distrib,
    Finset.sum_div, PiLp.inner_apply, Real.inner_apply,
    PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- Actual Euclidean standard-Gaussian translation, with exact Cameron--Martin density. -/
theorem stdGaussian_map_add_withDensity (a : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ x + a) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2))) := by
  have ht : Measurable (@WithLp.toLp 2 (ι → ℝ)) := by fun_prop
  have hD : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2))) := by fun_prop
  have hp :
      (standardProduct.withDensity
        (fun x ↦ ENNReal.ofReal (productDensity (WithLp.ofLp a) x))).map
          (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2))) := by
    ext s hs
    rw [Measure.map_apply ht hs, withDensity_apply _ (ht hs),
      withDensity_apply _ hs, ← map_pi_eq_stdGaussian,
      setLIntegral_map hs hD ht]
    apply lintegral_congr
    intro x
    rw [productDensity_eq_exp, productLogDensity_euclidean]
  calc
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ x + a) =
        (standardProduct.map (WithLp.toLp 2)).map (fun x ↦ x + a) := by
          rw [show standardProduct.map (WithLp.toLp 2) =
            stdGaussian (EuclideanSpace ℝ ι) from map_pi_eq_stdGaussian]
    _ = (standardProduct.map (fun x ↦ x + WithLp.ofLp a)).map
        (WithLp.toLp 2) := by
          rw [Measure.map_map (by fun_prop) ht, Measure.map_map ht (by fun_prop)]
          rfl
    _ = _ := by rw [standardProduct_map_add, product_shift_withDensity]; exact hp

/-- The actual shifted Euclidean Gaussian pays exactly half the squared shift. -/
theorem integral_stdGaussian_logDensity_shift (a : EuclideanSpace ℝ ι) :
    ∫ x, (inner ℝ a x - ‖a‖ ^ 2 / 2)
      ∂(stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ x + a) = ‖a‖ ^ 2 / 2 := by
  have hi : Integrable (fun x ↦ inner ℝ a x) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (innerSL ℝ a).integrable_comp IsGaussian.integrable_id
  have hm : (∫ x, inner ℝ a x ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    exact integral_strongDual_stdGaussian (innerSL ℝ a)
  have heq : (fun x ↦ inner ℝ a (x + a) - ‖a‖ ^ 2 / 2) =
      (fun x ↦ inner ℝ a x + ‖a‖ ^ 2 / 2) := by
    ext x
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    ring
  rw [integral_map (by fun_prop) (by fun_prop), heq,
    integral_add hi (integrable_const _), hm]
  simp

end PAM.GaussianTranslationDensity
