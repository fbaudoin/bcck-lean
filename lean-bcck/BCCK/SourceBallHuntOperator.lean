module
public import BCCK.SourceBallHuntDensityMeasurable
public import BCCK.SourceBallKilledEvolution
/-!
# The actual original killed operator has the literal Hunt density

Every positive-time row times an original L2 class is genuinely integrable.
The same killed evolution has its actual density integral as its AE action.
No global finite volume or point-evaluation operator is assumed.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntOperator
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

variable [SecondCountableTopology X]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
variable [SFinite μ] (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
local notation "HM" => SourceBallHuntDensityMeasurable.measurable_full μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HD" => SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "HN" => SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SFinite μ] in
theorem integrable_action (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f : Lp ℝ 2 μ) (x : X) : Integrable (fun y ↦ F z R t x y*f y) μ := by
  have hi := SourceBallKilledL2.integrable_row μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp z R t ht f x
  rw [HD hr z R t ht x] at hi
  have hm : Measurable (fun y ↦ ENNReal.ofReal (F z R t x y)) := ((HM hr z R t ht).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hi' := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))).mp hi
  apply hi'.congr
  exact Eventually.of_forall (fun y ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (HN hr z R t ht x y),smul_eq_mul])
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem evolution_ae (hr : 0 ≤ r) (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t f : X → ℝ) =ᵐ[μ]
      fun x ↦ ∫ y, F z R t x y*f y ∂μ := by
  filter_upwards [SourceBallKilledEvolution.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R t f] with x hx
  rw [hx,HD hr z R t ht x,integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    exact Eventually.of_forall (fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (HN hr z R t ht x y),smul_eq_mul])
  · exact ((HM hr z R t ht).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  · exact Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
end BCCK.SourceBallHuntOperator
