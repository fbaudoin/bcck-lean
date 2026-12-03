module

public import BCCK.GasketCompactCrossingPower
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Symmetric cancellation of heat exchanges within the original compact gasket -/

@[expose] public section
open Function Set MeasureTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCompactHeatExchange
open GasketDilationSpace GasketNormalizedMeasure GasketSpatialCovers
open GasketCompactBoundaryDistance GasketCanonicalHeat GasketTransition

local notation "K" => embeddedCompact
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local instance : SigmaFinite normalized := sigmaFinite

/-- Restricted integrals for the actual transition have the literal density. -/
theorem row_setIntegral (t : ℝ≥0) (ht : 0 < t) (x : Space)
    (A : Set Space) (hA : MeasurableSet A) (f : Space → ℝ) :
    (∫ y in A, f y ∂transition t x) = ∫ y in A, p t x y*f y ∂μ := by
  rw [transition_pos t ht x,setIntegral_withDensity_eq_setIntegral_toReal_smul
    (density_row t x) (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) f hA]
  apply setIntegral_congr_fun hA
  intro y hy
  change (ENNReal.ofReal (p t x y)).toReal * f y = _
  rw [ENNReal.toReal_ofReal (nonnegative_kernel t ht x y)]

private theorem kernel_slice_measurable (t : ℝ≥0) :
    Measurable (fun z : Space × Space ↦ p t z.1 z.2) :=
  GasketCanonicalHeat.measurable_kernel.comp (measurable_const.prodMk measurable_id)

/-- The exact exchange pairs inside the compact gasket cancel by symmetry. -/
theorem exchange (t : ℝ≥0) (ht : 0 < t) (g : Space → ℝ) (hg : Measurable g)
    (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B) :
    (∫ x in K, g x - (∫ y, p t x y*g y ∂μ) ∂μ) =
      ∫ x in K, ∫ y in Kᶜ, (g x - g y) ∂transition t x ∂μ := by
  let L (x y : Space) := p t x y*(g x-g y)
  let ν := normalized.restrict K
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, compact_mass]; exact ENNReal.one_lt_top⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb GasketInfinitePaths.zero)
  have hdiff (x y : Space) : ‖g x-g y‖ ≤ 2*B :=
    (norm_sub_le _ _).trans (by linarith [hb x,hb y])
  have hL : Measurable (uncurry L) :=
    (kernel_slice_measurable t).mul ((hg.comp measurable_fst).sub (hg.comp measurable_snd))
  have hrow (x : Space) : Integrable (L x) μ :=
    (integrable_row t ht x).mul_bdd (measurable_const.sub hg).aestronglyMeasurable
      (Eventually.of_forall (hdiff x))
  have hbounded (A : Set Space) (x : Space) : ‖∫ y in A, L x y ∂μ‖ ≤ 2*B := by
    calc
      _ ≤ ∫ y in A, ‖L x y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in A, p t x y*(2*B) ∂μ := by
        apply integral_mono (hrow x).norm.integrableOn
          ((integrable_row t ht x).mul_const (2*B)).integrableOn
        intro y
        change ‖p t x y*(g x-g y)‖ ≤ p t x y*(2*B)
        rw [norm_mul,Real.norm_of_nonneg (nonnegative_kernel t ht x y)]
        exact mul_le_mul_of_nonneg_left (hdiff x y) (nonnegative_kernel t ht x y)
      _ ≤ ∫ y, p t x y*(2*B) ∂μ := setIntegral_le_integral
        ((integrable_row t ht x).mul_const (2*B)) (Eventually.of_forall fun y ↦
          mul_nonneg (nonnegative_kernel t ht x y) (by positivity))
      _ = _ := by rw [integral_mul_const,integral_one t ht x,one_mul]
  have hI (A : Set Space) : Integrable (fun x ↦ ∫ y in A, L x y ∂μ) ν := by
    apply Integrable.of_bound (hL.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) (2*B)
    exact Eventually.of_forall (hbounded A)
  have hwhole (x : Space) :
      g x - (∫ y, p t x y*g y ∂μ) = (∫ y in K, L x y ∂μ) +
        ∫ y in Kᶜ, L x y ∂μ := by
    rw [integral_add_compl measurable_embedded (hrow x)]
    have hA : Integrable (fun y ↦ p t x y*g x) μ :=
      (integrable_row t ht x).mul_const (g x)
    have hB' : Integrable (fun y ↦ p t x y*g y) μ :=
      (integrable_row t ht x).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb)
    have he : L x = fun y ↦ p t x y*g x-p t x y*g y := by
      funext y
      exact mul_sub _ _ _
    rw [he, integral_sub hA hB',integral_mul_const,integral_one t ht x,one_mul]
  have hs (x y : Space) : L x y = - L y x := by
    dsimp only [L]
    rw [symmetric_kernel t x y]
    ring
  obtain ⟨C,hC,hup⟩ := uniform_upper_bound
  have hprod : Integrable (uncurry L) (ν.prod ν) := by
    apply Integrable.of_bound hL.aestronglyMeasurable (C*(t:ℝ)^(-GasketDimensions.hausdorff/GasketDimensions.walk)*(2*B))
    apply Eventually.of_forall
    intro z
    change ‖p t z.1 z.2*(g z.1-g z.2)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (nonnegative_kernel t ht z.1 z.2)]
    exact mul_le_mul (hup t ht z.1 z.2) (hdiff z.1 z.2) (norm_nonneg _)
      (by positivity)
  have hzero : (∫ x, ∫ y, L x y ∂ν ∂ν) = 0 := by
    have hsw : (∫ x, ∫ y, L x y ∂ν ∂ν) = -(∫ x, ∫ y, L x y ∂ν ∂ν) := by
      calc
        _ = ∫ y, ∫ x, L x y ∂ν ∂ν := integral_integral_swap hprod
        _ = _ := by
          rw [← integral_neg]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro y
          change (∫ x, L x y ∂ν) = -(∫ x, L y x ∂ν)
          rw [← integral_neg]
          exact integral_congr_ae (Eventually.of_forall (fun x ↦ hs x y))
    linarith
  calc
    _ = (∫ x in K, ∫ y in K, L x y ∂μ ∂μ) +
          ∫ x in K, ∫ y in Kᶜ, L x y ∂μ ∂μ := by
      simp_rw [hwhole]
      exact integral_add (hI K) (hI (Kᶜ))
    _ = ∫ x in K, ∫ y in Kᶜ, L x y ∂μ ∂μ := by
      change (∫ x, ∫ y, L x y ∂ν ∂ν) + _ = _
      rw [hzero,zero_add]
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      exact (row_setIntegral t ht x (Kᶜ) measurable_embedded.compl _).symm

/-- A Euclidean Hölder bound controls the exchange by the same weighted
crossing quantity estimated from collar volume and transition moments. -/
theorem exchange_bound (t : ℝ≥0) (ht : 0 < t) (g : Space → ℝ) (hg : Measurable g)
    (B : ℝ) (hb : ∀ z, ‖g z‖ ≤ B) (κ D : ℝ) (hκ : 0 < κ) (hD : 0 ≤ D)
    (hLip : ∀ x y, |g x-g y| ≤ D*(dist x y)^κ) :
    ENNReal.ofReal |∫ x in K, g x-(∫ y, p t x y*g y ∂μ) ∂μ| ≤
      ENNReal.ofReal D * GasketCompactCrossingPower.crossing κ t := by
  rw [exchange t ht g hg B hb,← Real.norm_eq_abs,ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm _).trans
  have hinner (x : Space) :
      ‖∫ y in Kᶜ, g x-g y ∂transition t x‖ₑ ≤
        ENNReal.ofReal D * (∫⁻ y in Kᶜ, edist x y^κ ∂transition t x) := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    have hm : Measurable (fun y : Space ↦ edist x y^κ) :=
      (measurable_const.edist measurable_id).pow_const κ
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro y
    change ‖g x-g y‖ₑ ≤ ENNReal.ofReal D * edist x y^κ
    rw [← ofReal_norm,Real.norm_eq_abs,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg hκ.le]
    rw [← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (hLip x y)
  apply (lintegral_mono hinner).trans
  have hE : ENNReal.ofReal D ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hE, GasketCompactCrossingPower.crossing]

end BCCK.GasketCompactHeatExchange
