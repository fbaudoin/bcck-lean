module
public import BCCK.RieszTimeCutoff
public import BCCK.RieszProductCutoffs
public import BCCK.AhlforsMeasure
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Actual Riesz indicator potentials and covariance norm bounds

The singular lower bound uses singleton-nullness derived from original Ahlfors
geometry. The upper bound uses literal heat mass and smoothing, preserving Gamma.
Signed potential convergence and the genuine covariance completion norm are retained.
-/

@[expose] public section
open MeasureTheory Set Metric Filter
open scoped ENNReal
noncomputable section
namespace BCCK.RieszBallPotential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (dh C : ℝ) (hdh : 0 < dh)
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))

include hdh hu in
/-- A negative-power off-diagonal lower bound yields the literal lower ball potential. -/
theorem lower (K : X → X → ℝ≥0∞) (a e : ℝ) (ha : 0 < a) (he : e < 0)
    (hK : ∀ z y, z ≠ y → ENNReal.ofReal (a*dist z y^e) ≤ K z y)
    (cv : ℝ)
    (hl : ∀ x : X, ∀ r > 0, ENNReal.ofReal (cv*r^dh) ≤ μ (ball x r))
    (x : X) (r : ℝ) (hr : 0 < r) (z : X) (hz : z ∈ ball x r) :
    ENNReal.ofReal (a*2^e*cv*r^(e+dh)) ≤ ∫⁻ y in ball x r, K z y ∂μ := by
  let : NullSingletonClass μ := AhlforsMeasure.nullSingletonClass dh C hdh hu
  have hpow (y : X) (hy : y ∈ ball x r) (hne : y ≠ z) :
      ENNReal.ofReal (a*(2*r)^e) ≤ K z y := by
    have hdist : dist z y ≤ 2*r := by
      have := dist_triangle z x y
      have hy' : dist x y < r := by simpa only [mem_ball,dist_comm] using hy
      have hz' : dist z x < r := hz
      linarith
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (dist_pos.mpr hne.symm) hdist he.le) ha.le)).trans
        (hK z y hne.symm)
  have hI : ENNReal.ofReal (a*(2*r)^e)*μ (ball x r) ≤ ∫⁻ y in ball x r, K z y ∂μ := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (μ.ae_ne z)] with y hy hne
    exact hpow y hy hne
  have hc : 0 ≤ a*(2*r)^e := mul_nonneg ha.le (Real.rpow_nonneg (by positivity) _)
  have hV := mul_le_mul' (le_refl (ENNReal.ofReal (a*(2*r)^e))) (hl x r hr)
  have hEq : ENNReal.ofReal (a*2^e*cv*r^(e+dh)) =
      ENNReal.ofReal (a*(2*r)^e)*ENNReal.ofReal (cv*r^dh) := by
    rw [← ENNReal.ofReal_mul hc,Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hr.le,
      Real.rpow_add hr]
    congr 1
    ring
  exact hEq.trans_le (hV.trans hI)

variable [SFinite μ]

omit [MetricSpace X] [BorelSpace X] [SFinite μ] in
theorem indicator_topNorm (S : Set X) (hS : MeasurableSet S) :
    lpNorm (S.indicator (fun _ ↦ (1:ℝ))) ∞ μ ≤ 1 := by
  let f := S.indicator (fun _ ↦ (1:ℝ))
  have hm : AEStronglyMeasurable f μ := (measurable_const.indicator hS).aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ (1:ℝ) := ae_of_all μ (fun y ↦ by
    by_cases hy : y ∈ S <;> simp [f,hy])
  have he := eLpNormEssSup_le_of_ae_bound hb
  have hh := ENNReal.toReal_mono (by norm_num : ENNReal.ofReal (1:ℝ) ≠ ⊤) he
  change (eLpNorm f ∞ μ).toReal ≤ 1
  rw [eLpNorm_exponent_top hm]
  simpa only [ENNReal.toReal_ofReal zero_le_one] using hh

omit [MetricSpace X] [BorelSpace X] [SFinite μ] in
theorem indicator_oneNorm (S : Set X) (hS : MeasurableSet S) :
    lpNorm (S.indicator (fun _ ↦ (1:ℝ))) 1 μ = (μ S).toReal := by
  rw [lpNorm_one_eq_integral_norm (measurable_const.indicator hS).aestronglyMeasurable]
  simp only [norm_indicator_eq_indicator_norm,norm_one,integral_indicator hS,
    setIntegral_const,smul_eq_mul,mul_one,Measure.real]

include hu in
/-- The original Riesz ball potential has its exact radius scaling by a real heat-time split. -/
theorem upper (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (ρ H dw γ : ℝ) (hH : 0 < H)
    (huH : ∀ t > 0, ∀ x y, p t x y ≤ H*t^(-ρ))
    (hγ : 0 < γ) (hγρ : γ < ρ) (hρ : ρ*dw=dh)
    (hC : 0 < C) (x : X) (r : ℝ) (hr : 0 < r) (z : X) :
    AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p)
      ((ball x r).indicator (fun _ ↦ (1:ℝ))) z ≤
        ENNReal.ofReal ((Real.Gamma γ)⁻¹*(1/γ+H*C/(ρ-γ))*r^(γ*dw)) := by
  let S := ball x r
  let f : X → ℝ := S.indicator (fun _ ↦ 1)
  have hS : MeasurableSet S := measurableSet_ball
  have hfin : μ S ≠ ⊤ := (hu x r hr).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hf : Integrable f μ := (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have hfm : Measurable f := measurable_const.indicator hS
  have hfb : MemLp f ∞ μ := memLp_indicator_const ∞ hS.nullMeasurableSet 1 (Or.inr hfin)
  let F := fun t ↦ RieszBoundedTests.heatAction μ p f t z
  have hF : Measurable F := RieszBoundedTests.measurable_heatAction μ p hp hfm z
  have hnF (t : ℝ) (ht : 0 < t) : 0 ≤ F t :=
    RieszBoundedTests.heatAction_nonneg μ p hn f t ht z
  have hs (t : ℝ) (ht : t ∈ Ioc 0 (r^dw)) : F t ≤ 1 :=
    (RieszBoundedTests.heatAction_le_topNorm μ p hp hn hm ρ H huH hf hfb t ht.1 z).trans
      (indicator_topNorm μ S hS)
  have hvol : lpNorm f 1 μ ≤ C*r^dh := by
    rw [indicator_oneNorm μ S hS]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu x r hr)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)))
  have hlF (t : ℝ) (ht : r^dw < t) : F t ≤ (H*C*r^dh)*t^(-ρ) := by
    have ht0 := (Real.rpow_pos_of_pos hr dw).trans ht
    have hh := RieszBoundedTests.heatAction_le_oneNorm μ p hp hn ρ H huH hf t ht0 z
    have hh' := mul_le_mul_of_nonneg_left hvol hH.le
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg ht0.le (-ρ))])
  have hB := (RieszTimeCutoff.bound γ ρ 1 (H*C*r^dh) (r^dw)
    (Real.rpow_pos_of_pos hr dw) hγ hγρ F hF hnF hs hlF).2
  rw [RieszBoundedTests.potential_eq_real μ p hp hn hm ρ H huH γ hγ hγρ hfm hf hfb z]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left hB (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le
  have he : (r^dw)^γ = r^(γ*dw) := by rw [← Real.rpow_mul hr.le]; congr 1; ring
  have he' : r^dh*(r^dw)^(γ-ρ) = r^(γ*dw) := by
    rw [← Real.rpow_mul hr.le,← Real.rpow_add hr]
    congr 1
    nlinarith [hρ]
  have he2 : H*C*r^dh*(r^dw)^(γ-ρ) = H*C*r^(γ*dw) := by
    rw [mul_assoc (H*C),he']
  dsimp only [F] at h
  convert h using 1
  rw [one_mul,he,he2]
  ring


omit [MetricSpace X] [BorelSpace X] [SFinite μ] in
theorem absolute_indicator_eq (K : X → X → ℝ≥0∞) (S : Set X)
    (hS : MeasurableSet S) (z : X) :
    AdmissibleTests.absolutePotential μ K (S.indicator (fun _ ↦ (1:ℝ))) z =
      ∫⁻ y in S, K z y ∂μ := by
  unfold AdmissibleTests.absolutePotential
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S <;> simp [hy]

omit [MetricSpace X] [BorelSpace X] [SFinite μ] in
theorem signed_indicator_eq (K : X → X → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (S : Set X) (hS : MeasurableSet S) (z : X)
    (hfin : (∫⁻ y in S, K z y ∂μ) < ⊤) :
    AdmissiblePotential.potential μ K (S.indicator (fun _ ↦ (1:ℝ))) z =
      (∫⁻ y in S, K z y ∂μ).toReal := by
  have hm : Measurable (K z) := hK.comp (measurable_const.prodMk measurable_id)
  have he : (fun y ↦ (K z y).toReal*S.indicator (fun _ ↦ (1:ℝ)) y) =
      S.indicator (fun y ↦ (K z y).toReal) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [AdmissiblePotential.potential,he,integral_indicator hS]
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)

omit [MetricSpace X] [BorelSpace X] in
theorem norm_indicator_bound (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
    (α : ℝ) (hα : 0 < α) (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hsym : ∀ t x y, p t x y=p t y x)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z*p t z y) μ ∧
      (∫ z, p s x z*p t z y ∂μ)=p (s+t) x y)
    (S : Set X) (hS : MeasurableSet S) (hfin : μ S ≠ ⊤)
    (hf : AdmissibleTests.Admissible μ (RieszKernel.kernel α p) (S.indicator (fun _ ↦ (1:ℝ))))
    (B : ℝ)
    (hV : ∀ z, AdmissiblePotential.potential μ (RieszKernel.kernel (2*α) p)
      (S.indicator (fun _ ↦ (1:ℝ))) z ≤ B) :
    ‖RieszSobolev.embed μ α p hp ⟨S.indicator (fun _ ↦ (1:ℝ)),hf⟩‖^2 ≤ B*(μ S).toReal := by
  let f : RieszSobolev.TestSpace μ α p hp := ⟨S.indicator (fun _ ↦ 1),hf⟩
  let V := AdmissiblePotential.potential μ (RieszKernel.kernel (2*α) p)
    (S.indicator (fun _ ↦ (1:ℝ)))
  have hVN (z : X) : 0 ≤ V z := by
    apply integral_nonneg
    intro y
    exact mul_nonneg ENNReal.toReal_nonneg (by by_cases hy : y ∈ S <;> simp [hy])
  have hVM : Measurable V := AdmissiblePotential.measurable_potential μ
    (RieszKernel.measurable (2*α) p hp) (measurable_const.indicator hS)
  have hVi : IntegrableOn V S μ := IntegrableOn.of_bound hfin.lt_top
    hVM.aestronglyMeasurable B (ae_of_all _ (fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hVN z)]
      exact hV z))
  have he : ‖RieszSobolev.embed μ α p hp f‖^2 = ∫ z in S, V z ∂μ := by
    rw [← real_inner_self_eq_norm_sq,RieszSobolev.inner_embed μ α p hp hα hn hsym hCK]
    have he' (y : X) : (∫ z, (f : X → ℝ) y*(f : X → ℝ) z*
        (RieszKernel.kernel (2*α) p y z).toReal ∂μ) =
        (S.indicator (fun _ ↦ (1:ℝ))) y*V y := by
      change (∫ z, (f : X → ℝ) y*(f : X → ℝ) z*
        (RieszKernel.kernel (2*α) p y z).toReal ∂μ) =
        (f : X → ℝ) y * ∫ z, (RieszKernel.kernel (2*α) p y z).toReal*(f : X → ℝ) z ∂μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    simp_rw [he']
    have hi : (fun y ↦ S.indicator (fun _ ↦ (1:ℝ)) y*V y) = S.indicator V := by
      funext y
      by_cases hy : y ∈ S <;> simp [hy]
    rw [hi,integral_indicator hS]
  change ‖RieszSobolev.embed μ α p hp f‖^2 ≤ _
  rw [he]
  have hle := integral_mono_ae hVi (integrableOn_const hfin)
    (ae_of_all _ (fun z ↦ hV z))
  simpa only [setIntegral_const,smul_eq_mul,mul_comm,Measure.real] using hle
end BCCK.RieszBallPotential
