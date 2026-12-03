module

public import BCCK.NestedL2Equivalence

/-! # Joint scalar realizations of temporal covariance-Hilbert fields

An actual spatial L² isometry, such as the constructed singular Riesz
completion realization, induces an actual temporal product-L² isometry.
No point-evaluation functional on the spatial Hilbert space is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.HilbertFieldRealization
variable {T X H : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (ν : Measure T) (μ : Measure X) (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- The actual spatial realization applied to original temporal L² classes. -/
def nestedLinear : Lp H 2 ν →ₗ[ℝ] Lp (Lp ℝ 2 μ) 2 ν :=
  J.toContinuousLinearMap.compLpₗ 2 ν

/-- Pointwise composition is used only on a.e. Hilbert classes. -/
theorem nestedLinear_ae (f : Lp H 2 ν) :
    (nestedLinear ν μ J f : T → Lp ℝ 2 μ) =ᵐ[ν] (fun t ↦ J (f t)) :=
  J.toContinuousLinearMap.coeFn_compLp f

/-- Exact temporal norm preservation follows from the genuine spatial isometry. -/
theorem norm_nestedLinear (f : Lp H 2 ν) : ‖nestedLinear ν μ J f‖ = ‖f‖ := by
  have he : ‖nestedLinear ν μ J f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [nestedLinear_ae ν μ J f] with t ht
    rw [ht, J.inner_map_map]
  nlinarith [norm_nonneg (nestedLinear ν μ J f), norm_nonneg f]

/-- The actual temporal lift is a genuine linear isometry. -/
def nested : Lp H 2 ν →ₗᵢ[ℝ] Lp (Lp ℝ 2 μ) 2 ν where
  __ := nestedLinear ν μ J
  norm_map' := norm_nestedLinear ν μ J

variable [SigmaFinite ν] [SigmaFinite μ]

/-- Canonical actual product-space realization of every temporal covariance-Hilbert field. -/
def product : Lp H 2 ν →ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  (NestedL2Equivalence.equivalence ν μ).toLinearIsometry.comp (nested ν μ J)

/-- Its chosen scalar representatives are genuinely jointly measurable. -/
theorem measurable_product (f : Lp H 2 ν) :
    Measurable (product ν μ J f : T × X → ℝ) :=
  (Lp.stronglyMeasurable (product ν μ J f)).measurable

/-- The original covariance-Hilbert temporal pairing is the literal scalar product-space pairing. -/
theorem inner_product (f g : Lp H 2 ν) :
    inner ℝ f g = ∫ q, product ν μ J f q * product ν μ J g q ∂ν.prod μ := by
  rw [← (product ν μ J).inner_map_map f g, PAM.L2Pairing.inner_eq_integral_mul]

/-- The actual scalar realization has exactly the source-shaped temporal squared energy. -/
theorem norm_product_sq (f : Lp H 2 ν) :
    (∫ q, product ν μ J f q ^ 2 ∂ν.prod μ) = ∫ t, ‖f t‖ ^ 2 ∂ν := by
  have h : (∫ q, product ν μ J f q ^ 2 ∂ν.prod μ) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_product ν μ J]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun q ↦ by simp only [pow_two])
  rw [h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The same exact temporal Hilbert pairing in time-then-space form, with genuine product Fubini. -/
theorem inner_eq_double (f g : Lp H 2 ν) :
    inner ℝ f g = ∫ t, ∫ x, product ν μ J f (t, x) * product ν μ J g (t, x) ∂μ ∂ν := by
  rw [inner_product ν μ J]
  exact integral_prod _ (PAM.L2Pairing.integrable_mul (product ν μ J f) (product ν μ J g))

/-- Complete covariance-Hilbert fields have a genuinely closed actual product-space image. -/
theorem isClosed_range [CompleteSpace H] : IsClosed (Set.range (product ν μ J)) :=
  (product ν μ J).isometry.isUniformInducing.isComplete_range.isClosed

end BCCK.HilbertFieldRealization
