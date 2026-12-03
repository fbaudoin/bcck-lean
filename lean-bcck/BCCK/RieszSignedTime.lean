module

public import BCCK.RieszBoundedTests

/-! # Genuine signed spatial/time Fubini for bounded integrable Riesz tests

At each fixed spatial point, absolute time/spatial integrability is proved
from the original two test norms. The extended Riesz kernel is retained;
no finite diagonal value or globally integrable spatial heat mass is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszSignedTime

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hp hn hmass hu in
/-- The fixed-point signed time/spatial integrand is absolutely integrable in the actual product. -/
theorem integrable_row (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    Integrable (fun q : ℝ × X ↦ q.1 ^ (γ - 1) * p q.1 x q.2 * f q.2)
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hF : Measurable (fun q : ℝ × X ↦ q.1 ^ (γ - 1) * p q.1 x q.2 * f q.2) :=
    ((measurable_fst.pow_const _).mul
      (hp.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
        (hfm.comp measurable_snd)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hm : AEStronglyMeasurable (p t x) μ :=
      (hp.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hi := hf.bdd_mul (c := C * t ^ (-r)) hm
      (Filter.Eventually.of_forall (fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
        exact hu t ht x y))
    simpa only [mul_assoc] using hi.const_mul (t ^ (γ - 1))
  · apply (RieszBoundedTests.weighted_heat_bound
      μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.le (γ - 1)), abs_of_nonneg (hn t ht x _),
      RieszBoundedTests.heatAction, integral_const_mul, mul_assoc]

include hp hn hmass hu in
/-- The literal signed extended Riesz potential equals the actual normalized signed heat-time integral. -/
theorem potential_eq_time (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    (∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ) =
      (Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (γ - 1) * (∫ y, p t x y * f y ∂μ) := by
  have hprod := integrable_row μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x
  have he : ∀ᵐ y ∂μ, (RieszKernel.kernel γ p x y).toReal * f y =
      (Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * p t x y * f y := by
    filter_upwards [hprod.prod_left_ae] with y hy
    by_cases hz : f y = 0
    · simp only [hz, mul_zero, integral_zero]
    · have hi : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * p t x y) (Ioi 0) := by
        change Integrable (fun t : ℝ ↦ t ^ (γ - 1) * p t x y)
          (volume.restrict (Ioi 0))
        have h := hy.mul_const (f y)⁻¹
        simpa only [mul_assoc, mul_inv_cancel₀ hz, mul_one] using h
      have hnonneg : 0 ≤ (Real.Gamma γ)⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * p t x y :=
        mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
          (integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (Real.rpow_nonneg ht.le _) (hn t ht x y)))
      rw [RieszKernel.eq_of_integrable γ hγ p x y hi (fun t ht ↦ hn t ht x y),
        ENNReal.toReal_ofReal hnonneg, integral_mul_const]
      ring
  rw [integral_congr_ae he, integral_const_mul,
    ← integral_integral_swap hprod]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [show (fun y ↦ t ^ (γ - 1) * p t x y * f y) =
      (fun y ↦ t ^ (γ - 1) * (p t x y * f y)) by funext y; ring,
    integral_const_mul]

end BCCK.RieszSignedTime
