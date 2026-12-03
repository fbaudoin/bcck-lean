module

public import BCCK.RieszKernel
public import BCCK.AdmissibleTests
public import PAM.MellinPowerIntegral
public import Mathlib.MeasureTheory.Group.LIntegral

/-! # Actual positive-order Riesz convolution

The beta/Gamma normalization and positive-time convolution are proved from
literal integrals, without assuming their target identity. Extended-real
integrals retain possible infinite diagonal values. Applying these lemmas to
BCCK's actual heat kernel still requires its standing heat/geometry interfaces.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.RieszConvolution

/-- The positive dilation maps the unit interval exactly onto its scaled interval. -/
private theorem dilation_image (r : ℝ) (hr : 0 < r) :
    (fun u : ℝ ↦ r * u) '' Ioo (0 : ℝ) 1 = Ioo 0 r := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_pos hr hu.1, by simpa using mul_lt_mul_of_pos_left hu.2 hr⟩
  · intro ht
    refine ⟨t / r, ⟨div_pos ht.1 hr, (div_lt_one hr).mpr ht.2⟩, ?_⟩
    exact mul_div_cancel₀ t hr.ne'

/-- The exact real beta integral on a positive time-simplex section. -/
theorem beta_section (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) :
    (∫ s in Ioo (0 : ℝ) r, s ^ (γ - 1) * (r - s) ^ (γ - 1)) =
      r ^ (2 * γ - 1) * (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ)) := by
  have hd (u : ℝ) (_hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun v : ℝ ↦ r * v) r (Ioo 0 1) u :=
    ((hasDerivAt_const u r).mul (hasDerivAt_id u)).hasDerivWithinAt |>.congr_deriv (by simp)
  have hinj : InjOn (fun u : ℝ ↦ r * u) (Ioo (0 : ℝ) 1) := by
    intro u _ v _ h
    exact (mul_left_cancel₀ hr.ne' h)
  rw [← dilation_image r hr,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  have he (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      |r| • ((r * u) ^ (γ - 1) * (r - r * u) ^ (γ - 1)) =
      r ^ (2 * γ - 1) * (u ^ (γ - 1) * (1 - u) ^ (γ - 1)) := by
    rw [abs_of_pos hr, smul_eq_mul, show r - r * u = r * (1 - u) by ring,
      Real.mul_rpow hr.le hu.1.le, Real.mul_rpow hr.le (sub_nonneg.mpr hu.2.le)]
    have hp : r * (r ^ (γ - 1) * r ^ (γ - 1)) = r ^ (2 * γ - 1) := by
      rw [← Real.rpow_add hr]
      calc
        _ = r ^ (1 : ℝ) * r ^ ((γ - 1) + (γ - 1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
    calc
      _ = (r * (r ^ (γ - 1) * r ^ (γ - 1))) *
          (u ^ (γ - 1) * (1 - u) ^ (γ - 1)) := by ring
      _ = _ := by rw [hp]
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul,
    PAM.MellinPowerIntegral.beta_identity γ γ hγ hγ]
  congr 2
  exact congrArg Real.Gamma (by ring)

/-- The simplex-section real integrand is genuinely integrable. -/
theorem integrable_beta_section (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (γ - 1) * (r - s) ^ (γ - 1)) (Ioo 0 r) := by
  by_contra hn
  have he := beta_section γ r hγ hr
  rw [integral_undef hn] at he
  have hp : 0 < r ^ (2 * γ - 1) *
      (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ)) :=
    mul_pos (Real.rpow_pos_of_pos hr _) (div_pos
      (mul_pos (Real.Gamma_pos_of_pos hγ) (Real.Gamma_pos_of_pos hγ))
      (Real.Gamma_pos_of_pos (mul_pos two_pos hγ)))
  linarith

/-- The same simplex-section beta identity holds as an extended-real lower integral. -/
theorem lintegral_beta_section (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) :
    (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1))) =
      ENNReal.ofReal (r ^ (2 * γ - 1) *
        (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ))) := by
  rw [← beta_section γ r hγ hr]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (integrable_beta_section γ r hγ hr)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)

/-- Positive-time translation of a lower integral, requiring no finiteness assumption. -/
theorem lintegral_Ioi_add (f : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), f (s + t)) = ∫⁻ r in Ioi s, f r := by
  have he := lintegral_add_left_eq_self (μ := volume) ((Ioi s).indicator f) s
  rw [lintegral_indicator measurableSet_Ioi] at he
  rw [← lintegral_indicator measurableSet_Ioi]
  convert he using 1
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · simp [indicator_of_mem, ht, show s < s + t by linarith]
  · simp [indicator_of_notMem, ht, show ¬s < s + t by linarith]

/-- Tonelli and translation turn the positive quadrant into its exact time-simplex sections. -/
theorem positive_time_simplex (γ : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (γ - 1) * t ^ (γ - 1)) * F (s + t)) =
      ∫⁻ r, (∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1))) * F r := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 < p.2 then ENNReal.ofReal (p.1 ^ (γ - 1) *
      (p.2 - p.1) ^ (γ - 1)) * F p.2 else 0
  have hH : Measurable H :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_fst.pow_const _).mul
        ((measurable_snd.sub measurable_fst).pow_const _)).ennreal_ofReal.mul
          (hF.comp measurable_snd)) measurable_const
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi s,
        ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1)) * F r := by
      apply lintegral_congr
      intro s
      have he := lintegral_Ioi_add
        (fun r ↦ ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1)) * F r) s
      simpa only [add_sub_cancel_left] using he
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r, H (s, r) := by
      apply lintegral_congr
      intro s
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro r
      by_cases hsr : s < r <;> simp [H, hsr]
    _ = ∫⁻ r, ∫⁻ s in Ioi (0 : ℝ), H (s, r) :=
      lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro r
      have he : (fun s ↦ H (s, r)) = (Iio r).indicator
          (fun s ↦ ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1)) * F r) := by
        funext s
        by_cases hsr : s < r <;> simp [H, hsr]
      rw [he, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio]
      have hs : Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r := by
        ext s
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
      rw [hs]
      exact lintegral_mul_const _ (((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).ennreal_ofReal)

/-- Exact beta/Gamma collapse of the positive-time convolution, allowing infinite heat integrals. -/
theorem positive_time_beta (γ : ℝ) (hγ : 0 < γ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (γ - 1) * t ^ (γ - 1)) * F (s + t)) =
      ENNReal.ofReal (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * γ - 1)) * F r := by
  rw [positive_time_simplex γ F hF]
  have he : (∫⁻ r, (∫⁻ s in Ioo (0 : ℝ) r,
      ENNReal.ofReal (s ^ (γ - 1) * (r - s) ^ (γ - 1))) * F r) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * γ - 1) *
        (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ))) * F r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr, lintegral_beta_section γ r hγ hr]
    · simp [hr]
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

section HeatConvolution

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

/-- Tonelli exchanges actual spatial/time integrals and uses the literal heat semigroup identity. -/
theorem heat_time_convolution (γ : ℝ) (Q : ℝ → X → X → ℝ≥0∞)
    (hQ : Measurable (fun p : ℝ × (X × X) ↦ Q p.1 p.2.1 p.2.2))
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      (∫⁻ z, Q s x z * Q t z y ∂μ) = Q (s + t) x y) (x y : X) :
    (∫⁻ z, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (γ - 1)) * Q s x z) *
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1)) * Q t z y) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (γ - 1) * t ^ (γ - 1)) * Q (s + t) x y := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hw : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (γ - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hM : Measurable (fun p : (X × ℝ) × ℝ ↦
      (ENNReal.ofReal (p.1.2 ^ (γ - 1)) * Q p.1.2 x p.1.1) *
        (ENNReal.ofReal (p.2 ^ (γ - 1)) * Q p.2 p.1.1 y)) :=
    ((hw.comp measurable_fst.snd).mul
      (hQ.comp (measurable_fst.snd.prodMk
        (measurable_const.prodMk measurable_fst.fst)))).mul
      ((hw.comp measurable_snd).mul
        (hQ.comp (measurable_snd.prodMk
          (measurable_fst.fst.prodMk measurable_const))))
  have hMs : Measurable (fun p : X × ℝ ↦ ∫⁻ t,
      (ENNReal.ofReal (p.2 ^ (γ - 1)) * Q p.2 x p.1) *
        (ENNReal.ofReal (t ^ (γ - 1)) * Q t p.1 y) ∂ν) :=
    hM.lintegral_prod_right' (ν := ν)
  change (∫⁻ z, (∫⁻ s, _ ∂ν) * (∫⁻ t, _ ∂ν) ∂μ) = ∫⁻ s, ∫⁻ t, _ ∂ν ∂ν
  calc
    _ = ∫⁻ z, ∫⁻ s, ∫⁻ t,
        (ENNReal.ofReal (s ^ (γ - 1)) * Q s x z) *
          (ENNReal.ofReal (t ^ (γ - 1)) * Q t z y) ∂ν ∂ν ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_lintegral_mul
        (hw.mul (hQ.comp (measurable_id.prodMk
          (measurable_const.prodMk measurable_const)))).aemeasurable
        (hw.mul (hQ.comp (measurable_id.prodMk
          (measurable_const.prodMk measurable_const)))).aemeasurable).symm
    _ = ∫⁻ s, ∫⁻ z, ∫⁻ t,
        (ENNReal.ofReal (s ^ (γ - 1)) * Q s x z) *
          (ENNReal.ofReal (t ^ (γ - 1)) * Q t z y) ∂ν ∂μ ∂ν :=
      lintegral_lintegral_swap hMs.aemeasurable
    _ = ∫⁻ s, ∫⁻ t, ∫⁻ z,
        (ENNReal.ofReal (s ^ (γ - 1)) * Q s x z) *
          (ENNReal.ofReal (t ^ (γ - 1)) * Q t z y) ∂μ ∂ν ∂ν := by
      apply lintegral_congr
      intro s
      apply lintegral_lintegral_swap
      exact (((measurable_const.mul
        (hQ.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_fst))))).mul
        ((hw.comp measurable_snd).mul
          (hQ.comp (measurable_snd.prodMk
            (measurable_fst.prodMk measurable_const))))).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp_rw [show ∀ z, (ENNReal.ofReal (s ^ (γ - 1)) * Q s x z) *
          (ENNReal.ofReal (t ^ (γ - 1)) * Q t z y) =
          (ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (t ^ (γ - 1))) *
            (Q s x z * Q t z y) by intro z; ring]
      rw [lintegral_const_mul' _ _ (by finiteness), hCK s hs t ht,
        ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]

omit [MeasurableSpace X] in
/-- The source kernel is exactly the Gamma factor times its positive weighted heat integral. -/
theorem kernel_as_weight (γ : ℝ) (p : ℝ → X → X → ℝ) (x y : X) :
    RieszKernel.kernel γ p x y = ENNReal.ofReal ((Real.Gamma γ)⁻¹) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1)) * ENNReal.ofReal (p t x y) := by
  unfold RieszKernel.kernel
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)

/-- The exact Gamma factors collapse before multiplication by a possibly infinite integral. -/
private theorem gamma_factor (γ : ℝ) (hγ : 0 < γ) :
    ENNReal.ofReal ((Real.Gamma γ)⁻¹) * ENNReal.ofReal ((Real.Gamma γ)⁻¹) *
      ENNReal.ofReal (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ)) =
        ENNReal.ofReal ((Real.Gamma (2 * γ))⁻¹) := by
  have hA : 0 ≤ (Real.Gamma γ)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hA)]
  congr 1
  field_simp

/-- Actual Riesz convolution from an extended-real literal heat semigroup identity. -/
theorem convolution_of_lintegral (γ : ℝ) (hγ : 0 < γ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      (∫⁻ z, ENNReal.ofReal (p s x z) * ENNReal.ofReal (p t z y) ∂μ) =
        ENNReal.ofReal (p (s + t) x y)) (x y : X) :
    (∫⁻ z, RieszKernel.kernel γ p x z * RieszKernel.kernel γ p z y ∂μ) =
      RieszKernel.kernel (2 * γ) p x y := by
  let A := ENNReal.ofReal ((Real.Gamma γ)⁻¹)
  let B := ENNReal.ofReal (Real.Gamma γ * Real.Gamma γ / Real.Gamma (2 * γ))
  have hQ : Measurable (fun z : ℝ × (X × X) ↦ ENNReal.ofReal (p z.1 z.2.1 z.2.2)) :=
    hp.ennreal_ofReal
  have hrow : Measurable (fun t ↦ ENNReal.ofReal (p t x y)) :=
    hQ.comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : ℝ ↦ (x, y))))
  simp_rw [kernel_as_weight]
  calc
    _ = (A * A) * ∫⁻ z,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (p s x z)) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1)) * ENNReal.ofReal (p t z y)) ∂μ := by
      rw [← lintegral_const_mul' (A * A) _ (by dsimp [A]; finiteness)]
      apply lintegral_congr
      intro z
      dsimp only [A]
      ring
    _ = (A * A) * (B * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * γ - 1)) * ENNReal.ofReal (p r x y)) := by
      rw [heat_time_convolution μ γ (fun t x y ↦ ENNReal.ofReal (p t x y)) hQ hCK,
        positive_time_beta γ hγ (fun t ↦ ENNReal.ofReal (p t x y)) hrow]
    _ = _ := by
      rw [← mul_assoc, gamma_factor γ hγ]

/-- The source's exact Riesz convolution from genuine nonnegative real heat rows and CK. -/
theorem convolution (γ : ℝ) (hγ : 0 < γ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y) (x y : X) :
    RieszKernel.kernel (2 * γ) p x y =
      ∫⁻ z, RieszKernel.kernel γ p x z * RieszKernel.kernel γ p z y ∂μ := by
  symm
  apply convolution_of_lintegral μ γ hγ p hp
  intro s hs t ht x y
  have hi := (hCK s hs t ht x y).1
  rw [← (hCK s hs t ht x y).2,
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun z ↦ mul_nonneg (hn s hs x z) (hn t ht z y)))]
  apply lintegral_congr
  intro z
  exact (ENNReal.ofReal_mul (hn s hs x z)).symm

/-- Symmetric heat kernels supply exactly the factor covariance used by admissible tests. -/
theorem factor_covariance (γ : ℝ) (hγ : 0 < γ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hsym : ∀ t x y, p t x y = p t y x)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y) (x y : X) :
    AdmissibleTests.covariance μ (RieszKernel.kernel γ p) x y =
      RieszKernel.kernel (2 * γ) p x y := by
  rw [convolution μ γ hγ p hp hn hCK]
  apply lintegral_congr
  intro z
  rw [RieszKernel.symmetric γ p hsym z x]

end HeatConvolution

end BCCK.RieszConvolution
