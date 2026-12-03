module
public import BCCK.ContinuousDensityComposition
public import BCCK.SourceBallHuntDensityMeasurable
/-!
# All-point composition of the actual original killed Hunt density

The literal continuous interior density, zero off the ball, satisfies the
spatial Chapman–Kolmogorov identity at every original starting and endpoint
point and every pair of positive times. Actual killed measure composition,
finite measure averaging, and original Ahlfors full support prove the identity.
The spatial product is genuinely integrable; time zero is not assigned a
Lebesgue density.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntChapman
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

local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HB" => SourceBallHuntDensityMeasurable.norm_le μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HC" => SourceBallHuntDensityMeasurable.continuousOn_row μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem chapman_interior (hr : 0 ≤ r) (z : X) (R : ℝ) (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (x y : X) (hy : y ∈ Metric.ball z R) :
    F z R (s+t) x y = ∫ v, F z R t v y ∂(κ z R s x) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  let : μ.IsOpenPosMeasure := by
    constructor
    intro U hU hUne
    obtain ⟨w,hw⟩ := hUne
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU w hw
    have hpos : 0 < μ (Metric.ball w ε) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hcV (Real.rpow_pos_of_pos hε _))).trans_le
        (hvolL w ε hε)
    exact (hpos.trans_le (measure_mono hball)).ne'
  let G : X → ℝ := fun y ↦ ∫ v, F z R t v y ∂(κ z R s x)
  have hGc : ContinuousOn G (Metric.ball z R) :=
    ContinuousDensityComposition.continuousOn_average (κ z R s x) (F z R t) (HM hr z R t ht)
      (C*(t : ℝ)^(-r)) (HB hr z R t ht) _ (HC hr z R t ht)
  have hGm : Measurable G :=
    ((HM hr z R t ht).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hGn (v : X) : 0 ≤ G v := integral_nonneg (fun w ↦ HN hr z R t ht w v)
  have he : κ z R (s+t) x = μ.withDensity (fun v ↦ ENNReal.ofReal (G v)) := by
    rw [SourceBallKilledSemigroup.chapman μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R s t,Kernel.comp_apply]
    exact ContinuousDensityComposition.bind_density μ (κ z R s x) (κ z R t) (F z R t)
      (HM hr z R t ht) (HN hr z R t ht) (C*(t : ℝ)^(-r)) (HB hr z R t ht)
      (HD hr z R t ht)
  have hst : 0 < s+t := add_pos hs ht
  have hFm : Measurable (F z R (s+t) x) :=
    (HM hr z R (s+t) hst).comp (measurable_const.prodMk measurable_id)
  exact ContinuousDensityComposition.eqOn_of_density_eq μ (F z R (s+t) x) G hFm hGm
    (HN hr z R (s+t) hst x) hGn ((HD hr z R (s+t) hst x).symm.trans he)
    _ Metric.isOpen_ball (HC hr z R (s+t) hst x) hGc hy
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem chapman (hr : 0 ≤ r) (z : X) (R : ℝ) (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (x y : X) :
    F z R (s+t) x y = ∫ v, F z R t v y ∂(κ z R s x) := by
  by_cases hy : y ∈ Metric.ball z R
  · exact chapman_interior μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R s t hs ht x y hy
  · have he (u : ℝ≥0) (v : X) : F z R u v y = 0 := by
      by_cases hv : v ∈ Metric.ball z R <;>
        simp [SourceBallHuntDensityMeasurable.kernel,hv,hy]
    simp only [he,integral_zero]

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem convolution (hr : 0 ≤ r) (z : X) (R : ℝ) (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (x y : X) :
    F z R (s+t) x y = ∫ v, F z R s x v * F z R t v y ∂μ := by
  rw [chapman μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
    dh cV CV hcV hvolL hvolU hr z R s t hs ht x y,HD hr z R s hs x]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact Eventually.of_forall (fun v ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (HN hr z R s hs x v),smul_eq_mul])
  · exact ((HM hr z R s hs).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  · exact Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem integrable_convolution (hr : 0 ≤ r) (z : X) (R : ℝ) (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (x y : X) :
    Integrable (fun v ↦ F z R s x v * F z R t v y) μ := by
  have hi := SourceBallHuntDensityMeasurable.integrable_row μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R s hs x
  apply (hi.norm.const_mul (C*(t : ℝ)^(-r))).mono'
  · exact (((HM hr z R s hs).comp (measurable_const.prodMk measurable_id)).mul
      ((HM hr z R t ht).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro v
    calc ‖F z R s x v * F z R t v y‖ = ‖F z R t v y‖ * ‖F z R s x v‖ := by
          rw [norm_mul,mul_comm]
         _ ≤ (C*(t : ℝ)^(-r))*‖F z R s x v‖ :=
          mul_le_mul_of_nonneg_right (HB hr z R t ht v y) (norm_nonneg _)
end BCCK.SourceBallHuntChapman
