module

public import BCCK.GasketHeatDerivativeOffDiagonal
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Positive-time heat integration of bounded Borel functions and its derivative -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketBoundedHeatDerivative
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure

local notation "μ" => normalized
local notation "r" => (hausdorff/walk)
local notation "q" => (1/(walk-1))
local notation "p" => GasketCanonicalHeat.kernel

/-- A single integrable density controls all first derivatives on a neighborhood
of a fixed positive time. -/
private theorem local_envelope (t : ℝ) (ht : 0 < t) :
    ∃ K u : ℝ, 0 < K ∧ 0 < u ∧ ∀ s ∈ Ioo (t/2) (2*t), ∀ x y : Space,
      |deriv (fun a : ℝ ↦ p a x y) s| ≤ K*p u x y := by
  obtain ⟨J,b,hJ,hb,hD⟩ := GasketHeatDerivativeOffDiagonal.subgaussian_derivative
  obtain ⟨V,σ,hV,hσ,hE⟩ := GasketHeatDerivativeOffDiagonal.profile_comparison b hb
  have ht' : 0 < 2*t := mul_pos two_pos ht
  have hu : 0 < σ*(2*t) := mul_pos (by linarith) ht'
  have hq : 0 < q := one_div_pos.mpr (by linarith [two_le_walk])
  have hr : 0 < r := div_pos positive_hausdorff positive_walk
  let c := J*(t/2)^(-r-1)/((2*t)^(-r))
  have hc : 0 < c := div_pos (mul_pos hJ (Real.rpow_pos_of_pos (half_pos ht) _))
    (Real.rpow_pos_of_pos ht' _)
  refine ⟨c*V,σ*(2*t),mul_pos hc hV,hu,fun s hs x y ↦ ?_⟩
  have hs' : 0 < s := (half_pos ht).trans hs.1
  have hd : 0 ≤ (distance x y)^walk := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hQ : ((distance x y)^walk/(2*t))^q ≤ ((distance x y)^walk/s)^q :=
    Real.rpow_le_rpow (div_nonneg hd ht'.le)
      (div_le_div_of_nonneg_left hd hs' hs.2.le) hq.le
  calc
    _ ≤ J*s^(-r-1)*Real.exp (-b*((distance x y)^walk/s)^q) := hD s hs' x y
    _ ≤ (J*(t/2)^(-r-1))*Real.exp (-b*((distance x y)^walk/(2*t))^q) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos ht) hs.1.le (by linarith)) hJ.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hQ (neg_nonpos.mpr hb.le)))
        (Real.exp_pos _).le (by positivity)
    _ = c*((2*t)^(-r)*Real.exp (-b*((distance x y)^walk/(2*t))^q)) := by
      dsimp only [c]
      field_simp [(Real.rpow_pos_of_pos ht' (-r)).ne']
    _ ≤ c*(V*p (σ*(2*t)) x y) := mul_le_mul_of_nonneg_left (hE _ ht' x y) hc.le
    _ = _ := by ring

/-- The canonical bounded heat evolution differentiates under the original
normalized Hausdorff integral at every positive time and starting point. -/
theorem hasDerivAt_heat_integral (t : ℝ) (ht : 0 < t) (x : Space)
    (f : Space → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ y, |f y| ≤ B) :
    Integrable (fun y ↦ deriv (fun s : ℝ ↦ p s x y) t * f y) μ ∧
    HasDerivAt (fun s : ℝ ↦ ∫ y, p s x y * f y ∂μ)
      (∫ y, deriv (fun s : ℝ ↦ p s x y) t * f y ∂μ) t := by
  obtain ⟨K,u,hK,hu,hb⟩ := local_envelope t ht
  obtain ⟨A,L,hA,hL,hD⟩ := GasketCanonicalHeatDerivatives.uniform_derivatives
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hn : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hrow (s : ℝ) : Measurable (p s x) :=
    GasketCanonicalHeat.measurable_kernel.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun y ↦ p t x y * f y) μ :=
    (GasketCanonicalHeat.integrable_row t ht x).mul_bdd hf.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hB y)
  let F := fun s y ↦ p s x y * f y
  let F' := fun s y ↦ deriv (fun a : ℝ ↦ p a x y) s * f y
  let bound := fun y ↦ (K*B)*p u x y
  have hbound : Integrable bound μ := (GasketCanonicalHeat.integrable_row u hu x).const_mul _
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) hn
    (Eventually.of_forall fun s ↦ ((hrow s).mul hf).aestronglyMeasurable) hi
    ((GasketHeatDerivativeOffDiagonal.measurable_derivative_row t ht x).mul hf).aestronglyMeasurable
    ?_ hbound ?_
  · apply Eventually.of_forall
    intro y s hs
    change ‖deriv (fun a : ℝ ↦ p a x y) s * f y‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ (K*p u x y)*B := mul_le_mul (hb s hs x y) (hB y) (abs_nonneg _)
        (mul_nonneg hK.le (GasketCanonicalHeat.nonnegative_kernel u hu x y))
      _ = _ := by dsimp only [bound]; ring
  · apply Eventually.of_forall
    intro y s hs
    have hs' : 0 < s := (half_pos ht).trans hs.1
    exact ((hD s hs' x y).1.hasDerivAt).mul_const (f y)

/-- The bounded-data heat derivative has a uniform norm bound of order `1/t`. -/
theorem bounded_heat_derivative :
    ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ (x : Space) (f : Space → ℝ),
      Measurable f → ∀ B : ℝ, (∀ y, |f y| ≤ B) →
      |deriv (fun s : ℝ ↦ ∫ y, p s x y * f y ∂μ) t| ≤ (A/t)*B := by
  obtain ⟨A,hA,hD⟩ := GasketHeatDerivativeOffDiagonal.integrable_derivative_bound
  refine ⟨A,hA,fun t ht x f hf B hB ↦ ?_⟩
  obtain ⟨hi,hd⟩ := hasDerivAt_heat_integral t ht x f hf B hB
  obtain ⟨hrow,hI⟩ := hD t ht x
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  rw [hd.deriv, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖deriv (fun a : ℝ ↦ p a x y) t * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |deriv (fun a : ℝ ↦ p a x y) t| * B ∂μ := by
      apply integral_mono hi.norm (hrow.abs.mul_const B)
      intro y
      change ‖deriv (fun a : ℝ ↦ p a x y) t * f y‖ ≤
        |deriv (fun a : ℝ ↦ p a x y) t| * B
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
    _ = (∫ y, |deriv (fun a : ℝ ↦ p a x y) t| ∂μ)*B := integral_mul_const B _
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hB0

end BCCK.GasketBoundedHeatDerivative
