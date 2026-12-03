module
public import BCCK.EuclideanGaussianScalar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The normalized heat density on finite-dimensional Euclidean space -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal EuclideanSpace
noncomputable section

namespace BCCK.EuclideanGaussianHeat

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

local notation "q" => EuclideanGaussianScalar.pdf

/-- Heat increments have variance twice elapsed time in each coordinate. -/
def kernel {n : ℕ} (t : ℝ) (x y : Space n) : ℝ :=
  ∏ i : Fin n, q (2*t) (x i) (y i)

/-- The exact normalized Gaussian formula in the Euclidean metric. -/
theorem kernel_formula {n : ℕ} (t : ℝ) (ht : 0 < t) (x y : Space n) :
    kernel t x y = (Real.sqrt (4 * Real.pi * t))⁻¹ ^ n *
      Real.exp (-(dist x y)^2/(4*t)) := by
  have hvar : 0 < 2*t := by positivity
  have ha : 2 * Real.pi * (2*t) = 4 * Real.pi * t := by ring
  have hb : 2 * (2*t) = 4*t := by ring
  unfold kernel
  simp_rw [EuclideanGaussianScalar.pdf_formula (2*t) _ _ hvar, ha, hb]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 1
  congr 1
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem positive {n : ℕ} (t : ℝ) (ht : 0 < t) (x y : Space n) : 0 < kernel t x y := by
  apply Finset.prod_pos
  intro i _
  exact EuclideanGaussianScalar.pdf_pos _ _ _ (by positivity)

theorem symmetric {n : ℕ} (t : ℝ) (ht : 0 < t) (x y : Space n) :
    kernel t x y = kernel t y x := by
  simp only [kernel]
  apply Finset.prod_congr rfl
  intro i _
  exact EuclideanGaussianScalar.pdf_symmetric _ _ _ (by positivity)

/-- The density has a genuinely integrable row with respect to Euclidean Lebesgue measure. -/
theorem integrable_row {n : ℕ} (t : ℝ) (x : Space n) : Integrable (kernel t x) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact Integrable.fintype_prod (f := fun i y ↦ q (2*t) (x i) y)
    (fun i ↦ EuclideanGaussianScalar.pdf_integrable _ _)

/-- At each positive time, the density integrates to exactly one at every start. -/
theorem row_mass {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Space n) :
    (∫ y, kernel t x y) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ y : Fin n → ℝ, ∏ i, q (2*t) (x i) (y i)) = 1
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [EuclideanGaussianScalar.pdf_mass _ _ (by positivity : 0 < 2*t), Finset.prod_const_one]

/-- The normalized Euclidean transition probability at positive time. -/
def transition {n : ℕ} (t : ℝ) (x : Space n) : Measure (Space n) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (kernel t x y))

theorem transition_probability {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Space n) :
    IsProbabilityMeasure (transition t x) where
  measure_univ := by
    rw [transition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_row t x)
        (Filter.Eventually.of_forall fun y ↦ (positive t ht x y).le),
      row_mass t ht x, ENNReal.ofReal_one]

/-- The literal real set integral is the probability of a measurable target. -/
theorem transition_density {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Space n)
    (A : Set (Space n)) (hA : MeasurableSet A) :
    (transition t x).real A = ∫ y in A, kernel t x y := by
  rw [Measure.real, transition, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_row t x).integrableOn
      (Filter.Eventually.of_forall fun y ↦ (positive t ht x y).le),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ (positive t ht x y).le)]

/-- Chapman–Kolmogorov with absolute integrability at every pair of endpoints. -/
theorem chapman {n : ℕ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : Space n) :
    Integrable (fun z ↦ kernel s x z * kernel t z y) ∧
      (∫ z, kernel s x z * kernel t z y) = kernel (s+t) x y := by
  have hs' : 0 < 2*s := by positivity
  have ht' : 0 < 2*t := by positivity
  have hcoordinate (i : Fin n) := EuclideanGaussianScalar.chapman (2*s) (2*t) (x i) (y i) hs' ht'
  constructor
  · rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp only [Function.comp_def, kernel, ← Finset.prod_mul_distrib]
    exact Integrable.fintype_prod (f := fun i z ↦ q (2*s) (x i) z * q (2*t) z (y i))
      (fun i ↦ (hcoordinate i).1)
  · rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp only [kernel, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_volume_eq_prod (fun i z ↦ q (2*s) (x i) z * q (2*t) z (y i))]
    simp_rw [(hcoordinate _).2, show 2*s+2*t = 2*(s+t) by ring]

end BCCK.EuclideanGaussianHeat
