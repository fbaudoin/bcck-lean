module
public import BCCK.EuclideanGaussianCoordinateLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Uniform Euclidean Gaussian displacement moments -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.EuclideanGaussianHeat

/-- The heat row is exactly the translated, dilated standard Gaussian law. -/
theorem transition_eq_stdGaussian_map {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Space n) :
    transition t x = (stdGaussian (Space n)).map
      (fun z ↦ x + Real.sqrt (2*t) • z) := by
  let a := Real.sqrt (2*t)
  let f (i : Fin n) (z : ℝ) := x i + a * z
  have hsq : a ^ 2 = 2*t := by
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
  have hf (i : Fin n) : Measurable (f i) := by
    dsimp [f]
    fun_prop
  have hmap (i : Fin n) : (gaussianReal 0 1).map (f i) =
      gaussianReal (x i) (2*t).toNNReal := by
    have he : f i = (fun z : ℝ ↦ x i + z) ∘ (fun z : ℝ ↦ a*z) := rfl
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp only [mul_zero, mul_one, zero_add]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t)]
    exact hsq
  let : ∀ i : Fin n, SigmaFinite ((gaussianReal 0 1).map (f i)) :=
    fun i ↦ hmap i ▸ inferInstance
  have hπ := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (fun i ↦ (hf i).aemeasurable)
  rw [transition_eq_gaussianPi t ht x, ← map_pi_eq_stdGaussian]
  rw [← show (fun i : Fin n ↦ (gaussianReal 0 1).map (f i)) =
    (fun i ↦ gaussianReal (x i) (2*t).toNNReal) from funext hmap, ← hπ]
  have hfpi : Measurable (fun z : Fin n → ℝ ↦ fun i ↦ f i (z i)) :=
    Measurable.of_eval (fun i ↦ (hf i).comp (measurable_pi_apply i))
  have hlp : Measurable (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  have hscale : Measurable (fun z : Space n ↦ x + Real.sqrt (2*t) • z) := by fun_prop
  rw [Measure.map_map hlp hfpi, Measure.map_map hscale hlp]
  congr 1

private theorem standard_fourth_finite (n : ℕ) :
    (∫⁻ z : Space n, (edist 0 z)^(4:ℝ) ∂stdGaussian (Space n)) < ∞ := by
  have h := IsGaussian.memLp_id (stdGaussian (Space n)) 4 (by norm_num)
  have he := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ∞)
    h.aestronglyMeasurable).mp h.eLpNorm_lt_top
  simpa [edist_comm 0, edist_zero_right, enorm_eq_nnnorm] using he

private theorem displacement_fourth {n : ℕ} (t : ℝ) (ht : 0 < t) (x z : Space n) :
    (edist x (x + Real.sqrt (2*t) • z))^(4:ℝ) =
      (4:ℝ≥0∞) * (ENNReal.ofReal t)^(2:ℝ) * (edist 0 z)^(4:ℝ) := by
  have hs : Real.sqrt (2*t) ^ 2 = 2*t := Real.sq_sqrt (by positivity)
  simp only [ENNReal.rpow_ofNat, edist_dist, dist_eq_norm]
  rw [show x - (x + Real.sqrt (2*t) • z) = -(Real.sqrt (2*t) • z) by abel,
    show (0:Space n)-z = -z by simp, norm_neg, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ht.le,
    ← ENNReal.ofReal_pow (norm_nonneg z), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, show Real.sqrt (2*t)^4 = (Real.sqrt (2*t)^2)^2 by ring, hs]
  ring

/-- Fourth displacement moments have a finite uniform constant times elapsed time squared. -/
theorem row_fourth (n : ℕ) : ∃ C : ℝ≥0, ∀ t : ℝ≥0, 0 < t → ∀ x : Space n,
    (∫⁻ y, (edist x y)^(4:ℝ) ∂transition t x) ≤
      (C:ℝ≥0∞)*(t:ℝ≥0∞)^(2:ℝ) := by
  let M := ∫⁻ z : Space n, (edist 0 z)^(4:ℝ) ∂stdGaussian (Space n)
  have hM : M < ∞ := standard_fourth_finite n
  let C : ℝ≥0∞ := 4*M
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hM.ne
  refine ⟨C.toNNReal, ?_⟩
  intro t ht x
  rw [transition_eq_stdGaussian_map (t:ℝ) (by exact_mod_cast ht) x,
    lintegral_map (by fun_prop) (by fun_prop), ENNReal.coe_toNNReal hC]
  simp_rw [displacement_fourth (t:ℝ) (by exact_mod_cast ht) x]
  rw [lintegral_const_mul _ (by fun_prop)]
  rw [ENNReal.ofReal_coe_nnreal]
  change 4*(t:ℝ≥0∞)^(2:ℝ)*M ≤ 4*M*(t:ℝ≥0∞)^(2:ℝ)
  exact (by ac_rfl : 4*(t:ℝ≥0∞)^(2:ℝ)*M = 4*M*(t:ℝ≥0∞)^(2:ℝ)).le

end BCCK.EuclideanGaussianHeat
