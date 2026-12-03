module
public import BCCK.RieszConvolution
public import BCCK.RieszTestIntegral

/-! # Actual heat convolution with the extended Riesz kernel

Tonelli and the literal heat CK identity give the Gamma-normalized shifted
positive-time integral, retaining infinite endpoint values. Heat and Riesz
symmetry then give the reversed convolution. No covariance diagonal bound,
point vectors, spectral identity or supplied potential commutation is used.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszHeatConvolution

variable {X : Type*} [MeasurableSpace X]

/-- The actual Gamma-normalized time-shifted Riesz integral. -/
def shifted (γ : ℝ) (p : ℝ → X → X → ℝ) (t : ℝ) (x y : X) : ℝ≥0∞ :=
  RieszKernel.kernel γ (fun s x y => p (t + s) x y) x y

/-- Joint heat measurability gives joint endpoint measurability of the actual shifted integral. -/
theorem measurable (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2)) (t : ℝ) :
    Measurable (Function.uncurry (shifted γ p t)) := by
  apply RieszKernel.measurable
  exact hp.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace X] in
/-- Original heat symmetry gives genuine shifted-kernel symmetry, including infinite values. -/
theorem symmetric (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hsym : ∀ t x y, p t x y = p t y x) (t : ℝ) (x y : X) :
    shifted γ p t x y = shifted γ p t y x :=
  RieszKernel.symmetric γ _ (fun s x y => hsym (t + s) x y) x y

variable (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hp hn hCK

/-- Literal positive heat times the actual extended Riesz kernel equals its shifted time integral. -/
theorem left_convolution (γ t : ℝ) (ht : 0 < t) (x y : X) :
    (∫⁻ z, ENNReal.ofReal (p t x z) * RieszKernel.kernel γ p z y ∂μ) = shifted γ p t x y := by
  let A := ENNReal.ofReal ((Real.Gamma γ)⁻¹)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hw : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (γ - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hM : Measurable (fun q : X × ℝ => ENNReal.ofReal (p t x q.1) *
      (ENNReal.ofReal (q.2 ^ (γ - 1)) * ENNReal.ofReal (p q.2 q.1 y))) :=
    ((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).ennreal_ofReal).mul
      ((hw.comp measurable_snd).mul
        ((hp.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).ennreal_ofReal))
  rw [shifted, RieszConvolution.kernel_as_weight]
  simp_rw [RieszConvolution.kernel_as_weight γ p]
  change (∫⁻ z, ENNReal.ofReal (p t x z) * (A * ∫⁻ s, _ ∂ν) ∂μ) = A * ∫⁻ s, _ ∂ν
  calc
    _ = A * ∫⁻ z, ∫⁻ s, ENNReal.ofReal (p t x z) *
        (ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (p s z y)) ∂ν ∂μ := by
      rw [← lintegral_const_mul' A _ (by dsimp [A]; finiteness)]
      apply lintegral_congr
      intro z
      rw [lintegral_const_mul' _ _ (by finiteness)]
      ring
    _ = A * ∫⁻ s, ∫⁻ z, ENNReal.ofReal (p t x z) *
        (ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (p s z y)) ∂μ ∂ν := by
      rw [lintegral_lintegral_swap hM.aemeasurable]
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have he : (∫⁻ z, ENNReal.ofReal (p t x z) * ENNReal.ofReal (p s z y) ∂μ) =
          ENNReal.ofReal (p (t + s) x y) := by
        rw [← (hCK t ht s hs x y).2, ofReal_integral_eq_lintegral_ofReal (hCK t ht s hs x y).1
          (ae_of_all μ fun z => mul_nonneg (hn t ht x z) (hn s hs z y))]
        apply lintegral_congr
        intro z
        exact (ENNReal.ofReal_mul (hn t ht x z)).symm
      simp_rw [show ∀ z, ENNReal.ofReal (p t x z) *
          (ENNReal.ofReal (s ^ (γ - 1)) * ENNReal.ofReal (p s z y)) =
          ENNReal.ofReal (s ^ (γ - 1)) *
            (ENNReal.ofReal (p t x z) * ENNReal.ofReal (p s z y)) by intro z; ring]
      rw [lintegral_const_mul' _ _ (by finiteness), he]

/-- Heat/Riesz symmetry gives the genuine reversed convolution, not a supplied commutation premise. -/
theorem right_convolution (hsym : ∀ t x y, p t x y = p t y x)
    (γ t : ℝ) (ht : 0 < t) (x y : X) :
    (∫⁻ z, RieszKernel.kernel γ p x z * ENNReal.ofReal (p t z y) ∂μ) = shifted γ p t x y := by
  rw [symmetric γ p hsym t x y, ← left_convolution μ p hp hn hCK γ t ht y x]
  apply lintegral_congr
  intro z
  rw [RieszKernel.symmetric γ p hsym x z, hsym t z y, mul_comm]

/-- Actual spatial heat and Riesz convolution commute at all endpoints, even at infinite values. -/
theorem commute (hsym : ∀ t x y, p t x y = p t y x)
    (γ t : ℝ) (ht : 0 < t) (x y : X) :
    (∫⁻ z, ENNReal.ofReal (p t x z) * RieszKernel.kernel γ p z y ∂μ) =
      ∫⁻ z, RieszKernel.kernel γ p x z * ENNReal.ofReal (p t z y) ∂μ := by
  rw [left_convolution μ p hp hn hCK γ t ht x y, right_convolution μ p hp hn hCK hsym γ t ht x y]

omit hCK [SFinite μ] in
/-- The actual fixed-positive-time smoothing integral is integrable and has an explicit Gamma bound.
This is a bound on the smoothed kernel, not on the singular time-zero Riesz covariance. -/
theorem shifted_bound (γ r C : ℝ) (hγ : 0 < γ) (hγr : γ < r) (hC : 0 ≤ C)
    (hu : ∀ s > 0, ∀ x y, p s x y ≤ C * s ^ (-r))
    (t : ℝ) (ht : 0 < t) (x y : X) :
    IntegrableOn (fun s : ℝ => s ^ (γ - 1) * p (t + s) x y) (Ioi 0) ∧
      shifted γ p t x y ≤ ENNReal.ofReal ((Real.Gamma γ)⁻¹ *
        ((C * t ^ (-r)) / γ + C / (r - γ))) := by
  have hr : 0 < r := hγ.trans hγr
  have hm : Measurable (fun s : ℝ => p (t + s) x y) :=
    hp.comp ((measurable_const.add measurable_id).prodMk (measurable_const.prodMk measurable_const))
  have hs : ∀ s ∈ Ioc (0 : ℝ) 1, p (t + s) x y ≤ C * t ^ (-r) := by
    intro s hs
    exact (hu (t + s) (add_pos ht hs.1) x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_right hs.1.le) (neg_nonpos.mpr hr.le)) hC)
  have hl : ∀ s > 1, p (t + s) x y ≤ C * s ^ (-r) := by
    intro s hs
    have hs₀ : 0 < s := zero_lt_one.trans hs
    exact (hu (t + s) (add_pos ht hs₀) x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs₀ (le_add_of_nonneg_left ht.le) (neg_nonpos.mpr hr.le)) hC)
  have hb := RieszTestIntegral.bound γ r (C * t ^ (-r)) C hγ hγr
    (fun s => p (t + s) x y) hm (fun s hs => hn (t + s) (add_pos ht hs) x y) hs hl
  refine ⟨hb.1, ?_⟩
  rw [shifted, RieszKernel.eq_of_integrable γ hγ _ x y hb.1
    (fun s hs => hn (t + s) (add_pos ht hs) x y)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb.2
    (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le)

omit hCK [SFinite μ] in
/-- For 0<γ<r the genuine positive-time smoothing is finite at every endpoint, including x=y. -/
theorem shifted_lt_top (γ r C : ℝ) (hγ : 0 < γ) (hγr : γ < r) (hC : 0 ≤ C)
    (hu : ∀ s > 0, ∀ x y, p s x y ≤ C * s ^ (-r))
    (t : ℝ) (ht : 0 < t) (x y : X) : shifted γ p t x y < ∞ :=
  (shifted_bound p hp hn γ r C hγ hγr hC hu t ht x y).2.trans_lt ENNReal.ofReal_lt_top

/-- The literal spatial heat/Riesz convolution is genuinely finite after positive-time smoothing. -/
theorem left_convolution_lt_top (γ r C : ℝ) (hγ : 0 < γ) (hγr : γ < r) (hC : 0 ≤ C)
    (hu : ∀ s > 0, ∀ x y, p s x y ≤ C * s ^ (-r))
    (t : ℝ) (ht : 0 < t) (x y : X) :
    (∫⁻ z, ENNReal.ofReal (p t x z) * RieszKernel.kernel γ p z y ∂μ) < ∞ := by
  rw [left_convolution μ p hp hn hCK γ t ht x y]
  exact shifted_lt_top p hp hn γ r C hγ hγr hC hu t ht x y

end BCCK.RieszHeatConvolution
