module

public import BCCK.RieszSobolev
public import BCCK.RieszTestIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Actual bounded integrable tests in the positive-order Riesz covariance space

The heat action is a literal spatial integral. Its original L∞ and L¹ bounds
feed the exact Gamma-normalized time estimate, and Tonelli identifies the
actual Riesz potential. Essential boundedness is used a.e.; no finite total
measure or bounded pointwise Riesz covariance is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.RieszBoundedTests

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))

/-- Actual heat action on the absolute value of a test. -/
def heatAction (f : X → ℝ) (t : ℝ) (x : X) : ℝ := ∫ y, p t x y * |f y| ∂μ

include hp

/-- The actual time-dependent heat action is measurable. -/
theorem measurable_heatAction {f : X → ℝ} (hf : Measurable f) (x : X) :
    Measurable (fun t ↦ heatAction μ p f t x) := by
  have hm : Measurable (fun q : ℝ × X ↦ p q.1 x q.2 * |f q.2|) :=
    (hp.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (measurable_norm.comp hf |>.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hp hn hu
omit [SFinite μ] in
/-- The real weighted row is genuinely integrable, using the original L¹ norm and heat bound. -/
theorem integrable_heat_row {f : X → ℝ} (hf : Integrable f μ)
    (t : ℝ) (ht : 0 < t) (x : X) : Integrable (fun y ↦ p t x y * |f y|) μ := by
  have hm : AEStronglyMeasurable (p t x) μ :=
    (hp.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  apply hf.abs.bdd_mul (c := C * t ^ (-r)) hm
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
  exact hu t ht x y

include hn
omit [SFinite μ] hp hu in
/-- Actual heat actions of absolute tests are nonnegative at every positive time. -/
theorem heatAction_nonneg (f : X → ℝ) (t : ℝ) (ht : 0 < t) (x : X) :
    0 ≤ heatAction μ p f t x :=
  integral_nonneg (fun y ↦ mul_nonneg (hn t ht x y) (abs_nonneg _))

include hmass
omit [SFinite μ] in
/-- Stochastic completeness gives exact original essential-L∞ contraction. -/
theorem heatAction_le_topNorm {f : X → ℝ} (hf : Integrable f μ) (hb : MemLp f ∞ μ)
    (t : ℝ) (ht : 0 < t) (x : X) : heatAction μ p f t x ≤ lpNorm f ∞ μ := by
  have hirow : Integrable (p t x) μ := by
    by_contra hnot
    have he := hmass t ht x
    rw [integral_undef hnot] at he
    norm_num at he
  have he := integral_mono_ae (integrable_heat_row μ p hp hn r C hu hf t ht x)
    (hirow.mul_const (lpNorm f ∞ μ)) (show ∀ᵐ y ∂μ,
      p t x y * |f y| ≤ p t x y * lpNorm f ∞ μ from by
    filter_upwards [ae_le_lpNorm_exponent_top hb] with y hy
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hy) (hn t ht x y))
  simpa only [heatAction, integral_mul_const, hmass t ht x, one_mul] using he

omit [SFinite μ] hmass in
/-- The literal all-time heat bound gives the original L¹ smoothing estimate. -/
theorem heatAction_le_oneNorm {f : X → ℝ} (hf : Integrable f μ)
    (t : ℝ) (ht : 0 < t) (x : X) :
    heatAction μ p f t x ≤ C * lpNorm f 1 μ * t ^ (-r) := by
  have he := integral_mono_ae (integrable_heat_row μ p hp hn r C hu hf t ht x)
    (hf.abs.const_mul (C * t ^ (-r))) (show ∀ᵐ y ∂μ,
      p t x y * |f y| ≤ (C * t ^ (-r)) * |f y| from
      Filter.Eventually.of_forall (fun y ↦
        mul_le_mul_of_nonneg_right (hu t ht x y) (abs_nonneg _)))
  have hnorm : (∫ a, |f a| ∂μ) = lpNorm f 1 μ := by
    simpa only [Real.norm_eq_abs] using
      (lpNorm_one_eq_integral_norm hf.aestronglyMeasurable).symm
  rw [integral_const_mul, hnorm] at he
  simpa only [heatAction, mul_assoc, mul_comm, mul_left_comm] using he

/-- The exact scalar time integral is genuinely integrable with both original test norms. -/
theorem weighted_heat_bound (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * heatAction μ p f t x) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * heatAction μ p f t x) ≤
        lpNorm f ∞ μ / γ + C * lpNorm f 1 μ / (r - γ) :=
  RieszTestIntegral.bound γ r (lpNorm f ∞ μ) (C * lpNorm f 1 μ) hγ hγr
    (fun t ↦ heatAction μ p f t x) (measurable_heatAction μ p hp hfm x)
    (fun t ht ↦ heatAction_nonneg μ p hn f t ht x)
    (fun t ht ↦ heatAction_le_topNorm μ p hp hn hmass r C hu hf hb t ht.1 x)
    (fun t ht ↦ heatAction_le_oneNorm μ p hp hn r C hu hf t (zero_lt_one.trans ht) x)

omit hmass in
/-- Genuine time/spatial Tonelli identifies the actual absolute Riesz potential with heat action. -/
theorem potential_eq_time (γ : ℝ) {f : X → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) (x : X) :
    AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) f x =
      ENNReal.ofReal ((Real.Gamma γ)⁻¹) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1)) *
          ENNReal.ofReal (heatAction μ p f t x) := by
  let A := ENNReal.ofReal ((Real.Gamma γ)⁻¹)
  have hw : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (γ - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hM : Measurable (fun q : X × ℝ ↦
      (ENNReal.ofReal (q.2 ^ (γ - 1)) * ENNReal.ofReal (p q.2 x q.1)) *
        ENNReal.ofReal |f q.1|) :=
    ((hw.comp measurable_snd).mul
      (hp.comp (measurable_snd.prodMk
        (measurable_const.prodMk measurable_fst))).ennreal_ofReal).mul
      ((measurable_norm.comp hfm).ennreal_ofReal.comp measurable_fst)
  unfold AdmissibleTests.absolutePotential
  simp_rw [RieszConvolution.kernel_as_weight]
  calc
    _ = A * ∫⁻ y, ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (t ^ (γ - 1)) * ENNReal.ofReal (p t x y)) *
          ENNReal.ofReal |f y| ∂volume ∂μ := by
      rw [← lintegral_const_mul' A _ (by dsimp [A]; finiteness)]
      apply lintegral_congr
      intro y
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      dsimp only [A]
      ring
    _ = A * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y,
        (ENNReal.ofReal (t ^ (γ - 1)) * ENNReal.ofReal (p t x y)) *
          ENNReal.ofReal |f y| ∂μ := by
      congr 1
      exact lintegral_lintegral_swap hM.aemeasurable
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      simp_rw [← ENNReal.ofReal_mul (hn t ht x _)]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
        (integrable_heat_row μ p hp hn r C hu hf t ht x)
      exact Filter.Eventually.of_forall (fun y ↦ mul_nonneg (hn t ht x y) (abs_nonneg _))

/-- Exact normalized real time representation of the actual bounded-test Riesz potential. -/
theorem potential_eq_real (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) f x =
      ENNReal.ofReal ((Real.Gamma γ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * heatAction μ p f t x) := by
  rw [potential_eq_time μ p hp hn r C hu γ hfm hf x,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)]
  congr 1
  have he := ofReal_integral_eq_lintegral_ofReal
    (weighted_heat_bound μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x).1
    (show ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ t ^ (γ - 1) * heatAction μ p f t x from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (heatAction_nonneg μ p hn f t ht x))
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)).symm

/-- The source's exact uniform G-integrable bound, with its original two test norms. -/
theorem potential_le (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) f x ≤
      ENNReal.ofReal ((Real.Gamma γ)⁻¹ *
        (lpNorm f ∞ μ / γ + C * lpNorm f 1 μ / (r - γ))) := by
  rw [potential_eq_real μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (weighted_heat_bound μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x).2
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)

/-- Every bounded integrable test has an absolutely convergent Riesz integral at every x. -/
theorem integrable_riesz_row (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) (x : X) :
    Integrable (fun y ↦ (RieszKernel.kernel γ p x y).toReal * f y) μ := by
  apply AdmissiblePotential.integrable_row μ (RieszKernel.measurable γ p hp) hfm
  exact (potential_le μ p hp hn hmass r C hu γ hγ hγr hfm hf hb x).trans_lt
    ENNReal.ofReal_lt_top

/-- The actual absolute Riesz covariance energy of a bounded integrable test is finite. -/
theorem kernel_energy_lt_top (δ : ℝ) (hδ : 0 < δ) (hδr : δ < r)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    (∫⁻ y, ∫⁻ z, ENNReal.ofReal |f y| * ENNReal.ofReal |f z| *
      RieszKernel.kernel δ p y z ∂μ ∂μ) < ⊤ := by
  let B := ENNReal.ofReal ((Real.Gamma δ)⁻¹ *
    (lpNorm f ∞ μ / δ + C * lpNorm f 1 μ / (r - δ)))
  have hB : B < ⊤ := ENNReal.ofReal_lt_top
  have hi : (∫⁻ y, ENNReal.ofReal |f y| ∂μ) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf.abs
      (Filter.Eventually.of_forall (fun y ↦ abs_nonneg (f y)))]
    exact ENNReal.ofReal_lt_top
  have he : (∫⁻ y, ∫⁻ z, ENNReal.ofReal |f y| * ENNReal.ofReal |f z| *
      RieszKernel.kernel δ p y z ∂μ ∂μ) =
      ∫⁻ y, ENNReal.ofReal |f y| *
        AdmissibleTests.absolutePotential μ (RieszKernel.kernel δ p) f y ∂μ := by
    apply lintegral_congr
    intro y
    unfold AdmissibleTests.absolutePotential
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    ring
  rw [he]
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top hB hi)
  rw [← lintegral_const_mul' B _ hB.ne]
  apply lintegral_mono
  intro y
  have hpot := potential_le μ p hp hn hmass r C hu δ hδ hδr hfm hf hb y
  exact (mul_le_mul_right hpot (ENNReal.ofReal |f y|)).trans_eq (mul_comm _ _)

/-- The entire original L¹∩L∞ class belongs to the full positive-order Sobolev test space. -/
theorem mem_testSpace (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r)
    (hsym : ∀ t x y, p t x y = p t y x)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    f ∈ RieszSobolev.TestSpace μ γ p hp := by
  rw [RieszSobolev.mem_testSpace_iff μ γ p hp hγ hn hsym hCK]
  exact ⟨hfm, kernel_energy_lt_top μ p hp hn hmass r C hu (2 * γ)
    (mul_pos two_pos hγ) h2γr hfm hf hb⟩

end BCCK.RieszBoundedTests
