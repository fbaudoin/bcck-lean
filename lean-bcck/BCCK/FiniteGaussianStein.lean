module
public import PAM.GaussianStein
public import PAM.GaussianTranslationDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual finite-product Gaussian integration by parts

Coordinate splitting and genuine Fubini derive finite-dimensional Gaussian
integration by parts from the scalar theorem. Actual integrability conditions
are explicit, and polynomial growth is proved sufficient for them. The
original given-noise cylinder correspondence remains a separate application.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.FiniteGaussianStein

/-- Genuine finite independent standard Gaussian law, including dimension zero. -/
abbrev law (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)

/-- Polynomial growth gives genuine integrability under the actual finite Gaussian
law; dimension zero and constant growth are both included. -/
theorem integrable_of_polynomial_growth (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (law n)) (C : ℝ) (k : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) : Integrable f (law n) := by
  let : IsGaussian (law n) := PAM.GaussianTranslationDensity.isGaussian_standardProduct
  have hn : MemLp (fun z : Fin n → ℝ ↦ 1 + ‖z‖) (k : ℝ≥0∞) (law n) :=
    (memLp_const (1 : ℝ)).add ((IsGaussian.memLp_id (law n) k (by simp)).norm)
  have hi : Integrable (fun z : Fin n → ℝ ↦ (1 + ‖z‖) ^ k) (law n) := by
    convert hn.integrable_norm_pow' using 1
    ext z
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖)]
  exact (hi.const_mul C).mono' hf (Filter.Eventually.of_forall hb)

/-- Actual coordinate Gaussian integration by parts, with genuine integrability
and ordinary scalar derivatives of every literal coordinate slice. -/
theorem integral_coordinate_mul (n : ℕ) (i : Fin (n + 1))
    (f df : (Fin (n + 1) → ℝ) → ℝ)
    (hd : ∀ (z : Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun t ↦ f (i.insertNth t z)) (df (i.insertNth x z)) x)
    (hf : Integrable f (law (n + 1)))
    (hdf : Integrable df (law (n + 1)))
    (hxf : Integrable (fun z ↦ z i * f z) (law (n + 1))) :
    (∫ z, z i * f z ∂law (n + 1)) = ∫ z, df z ∂law (n + 1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hp : MeasurePreserving e ((gaussianReal 0 1).prod (law n)) (law (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i).symm
  have hfs : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ f (e q))
      ((gaussianReal 0 1).prod (law n)) := hp.integrable_comp_of_integrable hf
  have hds : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ df (e q))
      ((gaussianReal 0 1).prod (law n)) := hp.integrable_comp_of_integrable hdf
  have hxs : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ q.1 * f (e q))
      ((gaussianReal 0 1).prod (law n)) := by
    simpa only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_apply_same] using
      hp.integrable_comp_of_integrable hxf
  calc
    _ = ∫ q : ℝ × (Fin n → ℝ), q.1 * f (e q)
        ∂(gaussianReal 0 1).prod (law n) := by
      convert (hp.integral_comp' (fun z ↦ z i * f z)).symm using 1
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_apply_same]
    _ = ∫ z, ∫ x, x * f (e (x, z)) ∂gaussianReal 0 1 ∂law n := integral_prod_symm _ hxs
    _ = ∫ z, ∫ x, df (e (x, z)) ∂gaussianReal 0 1 ∂law n := by
      apply integral_congr_ae
      filter_upwards [hfs.prod_left_ae, hds.prod_left_ae, hxs.prod_left_ae] with z hfz hdz hxz
      apply PAM.GaussianStein.integral_mul_eq_integral_deriv _ _ _ hfz hdz hxz
      intro x
      exact hd z x
    _ = ∫ q : ℝ × (Fin n → ℝ), df (e q)
        ∂(gaussianReal 0 1).prod (law n) := (integral_prod_symm _ hds).symm
    _ = _ := hp.integral_comp' df

/-- Conventional polynomial growth of a function and its coordinate derivative
DISCHARGES every actual Gaussian integrability condition in the coordinate formula. -/
theorem integral_coordinate_mul_of_growth (n : ℕ) (i : Fin (n + 1))
    (f df : (Fin (n + 1) → ℝ) → ℝ)
    (hd : ∀ (z : Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun t ↦ f (i.insertNth t z)) (df (i.insertNth x z)) x)
    (hf : AEStronglyMeasurable f (law (n + 1)))
    (hdf : AEStronglyMeasurable df (law (n + 1)))
    (C C' : ℝ) (k k' : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k)
    (hdb : ∀ z, ‖df z‖ ≤ C' * (1 + ‖z‖) ^ k') :
    (∫ z, z i * f z ∂law (n + 1)) = ∫ z, df z ∂law (n + 1) := by
  apply integral_coordinate_mul n i f df hd
    (integrable_of_polynomial_growth _ f hf C k hb)
    (integrable_of_polynomial_growth _ df hdf C' k' hdb)
  apply integrable_of_polynomial_growth _ (fun z ↦ z i * f z)
    ((measurable_pi_apply i).aestronglyMeasurable.mul hf) C (k + 1)
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hb 0)
  intro z
  have hp : 0 ≤ C * (1 + ‖z‖) ^ k := by positivity
  calc
    ‖z i * f z‖ = ‖z i‖ * ‖f z‖ := norm_mul _ _
    _ ≤ ‖z‖ * (C * (1 + ‖z‖) ^ k) :=
      mul_le_mul (norm_le_pi_norm z i) (hb z) (norm_nonneg _) (norm_nonneg _)
    _ ≤ (1 + ‖z‖) * (C * (1 + ‖z‖) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    _ = C * (1 + ‖z‖) ^ (k + 1) := by rw [pow_succ]; ring

end BCCK.FiniteGaussianStein
