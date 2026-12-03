module
public import BCCK.HeatProfileSupermean
public import BCCK.SourceBallHuntDensityMeasurable

/-! Genuine bounded-test action and heat-profile supermean for the literal source
killed density, with no global spatial L² test assumption. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceKilledProfile
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

variable (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp


local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- Every actual bounded Borel test has its genuine signed killed-density pairing. -/
theorem pairing (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X)
    (f : X → ℝ) (hf : Measurable f) (L : ℝ) (hb : ∀ y, ‖f y‖ ≤ L) :
    Integrable (fun y ↦ F z R t x y * f y) μ ∧
      (∫ y, f y ∂BallKilledLaw.law (P x) B z R t) = ∫ y, F z R t x y * f y ∂μ := by
  have hi := SourceBallHuntDensityMeasurable.integrable_row μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x
  refine ⟨hi.mul_bdd hf.aestronglyMeasurable (ae_of_all μ hb), ?_⟩
  have hd := HD hr z R t ht x
  change BallKilledLaw.law (P x) B z R t = _ at hd
  have hmrow : Measurable (fun y ↦ ENNReal.ofReal (F z R t x y)) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      (((HM hr z R t ht).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
  rw [hd, integral_withDensity_eq_integral_toReal_smul hmrow
    (ae_of_all μ (fun _ ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all μ (fun y ↦ by
    change (ENNReal.ofReal (F z R t x y)).toReal • f y = F z R t x y * f y
    rw [ENNReal.toReal_ofReal (HN hr z R t ht x y), smul_eq_mul])

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- Actual original heat profiles satisfy both signed comparisons with the literal
untruncated source killed density. Global L¹ or L² test integrability is not required. -/
theorem comparison (hr : 0 ≤ r) (heat : SourceHeatKernelProperties.Properties μ p)
    (z x : X) (R : ℝ) (hx : dist x z < R)
    (g : X → ℝ) (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y)
    (L : ℝ) (hL : 0 ≤ L) (hgb : ∀ y, ‖g y‖ ≤ L)
    (ξ : ℝ) (hξ : 0 < ξ) (h : ℝ≥0) (hh : 0 < h) (m M : ℝ)
    (hregion : ∀ s ∈ Icc ξ (ξ+h), ∀ y, dist y z = R →
      m ≤ HeatInitialProfile.value μ p g s y ∧ HeatInitialProfile.value μ p g s y ≤ M) :
    (∫ y, F z R h x y * (HeatInitialProfile.value μ p g ξ y - m) ∂μ) ≤
        HeatInitialProfile.value μ p g (ξ+h) x - m ∧
      (∫ y, F z R h x y * (M - HeatInitialProfile.value μ p g ξ y) ∂μ) ≤
        M - HeatInitialProfile.value μ p g (ξ+h) x := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite x dh CV hvolU
  have hstart := SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper x z R hx
  have hcmp := HeatProfileSupermean.comparison μ p heat hp P ℱ B hadapt hsmp hlaw
    x z R (hc x) hstart g hg hgn L hL hgb ξ hξ h hh m M hregion
  have hfm : Measurable (fun y ↦ HeatInitialProfile.value μ p g ξ y) :=
    (HeatInitialProfile.measurable_value μ p heat.measurable g hg).comp
      (measurable_const.prodMk measurable_id)
  have hfb (y : X) : ‖HeatInitialProfile.value μ p g ξ y‖ ≤ L :=
    HeatBoundedProfileSemigroup.norm_le μ p heat g L hgb ξ hξ y
  have hleft := (pairing μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw
    hlower hupper hp dh cV CV hcV hvolL hvolU hr z R h hh x
      (fun y ↦ HeatInitialProfile.value μ p g ξ y - m) (by fun_prop) (L + ‖m‖)
        (fun y ↦ (norm_sub_le _ _).trans (add_le_add (hfb y) le_rfl))).2
  have hright := (pairing μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw
    hlower hupper hp dh cV CV hcV hvolL hvolU hr z R h hh x
      (fun y ↦ M - HeatInitialProfile.value μ p g ξ y) (by fun_prop) (‖M‖ + L)
        (fun y ↦ (norm_sub_le _ _).trans (add_le_add le_rfl (hfb y)))).2
  rw [hleft, hright] at hcmp
  exact hcmp

end BCCK.SourceKilledProfile
