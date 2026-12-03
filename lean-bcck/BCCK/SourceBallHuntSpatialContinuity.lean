module
public import BCCK.SourceBallHuntChapman
public import BCCK.SourceBallKilledStrongFeller
/-!
# Joint spatial continuity of the actual original killed density

At each fixed positive time, all-point composition and genuine killed strong
Feller give starting-point continuity. Splitting time again and using only
finite ball volume yields joint spatial continuity by dominated convergence.
No kernel symmetry, bounded point evaluation, or canonical part-form
association is assumed. Joint time continuity is a separate obligation.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntSpatialContinuity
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
theorem continuousOn_start (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (y : X) :
    ContinuousOn (fun x ↦ F z R t x y) (Metric.ball z R) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  let a : ℝ≥0 := t/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have haa : a+a=t := by dsimp only [a]; ring
  have hm : Measurable (fun v ↦ F z R a v y) :=
    (HM hr z R a ha).comp (measurable_id.prodMk measurable_const)
  have hbound : 0 ≤ C*(a : ℝ)^(-r) := mul_nonneg hCv.le (Real.rpow_nonneg (by positivity) _)
  have hcont := SourceBallKilledStrongFeller.ahlfors_continuousOn μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp dh CV hCV hratio hvolU z R a ha
    (fun v ↦ F z R a v y) hm (C*(a : ℝ)^(-r)) hbound (fun v ↦ HB hr z R a ha v y)
  apply hcont.congr
  intro x _
  change F z R t x y = (∫ v, F z R a v y ∂(κ z R a x))
  rw [← SourceBallHuntChapman.chapman μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
    dh cV CV hcV hvolL hvolU hr z R a a ha ha x y,haa]
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousOn_joint (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (Function.uncurry (F z R t))
      ((Metric.ball z R) ×ˢ (Metric.ball z R)) := by
  let U := Metric.ball z R
  have hfinite : μ U < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [U,Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  let : IsFiniteMeasure (μ.restrict U) := ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  let a : ℝ≥0 := t/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have haa : a+a=t := by dsimp only [a]; ring
  let M := C*(a : ℝ)^(-r)
  have hM : 0 ≤ M := mul_nonneg hCv.le (Real.rpow_nonneg (by positivity) _)
  let H : (X × X) → X → ℝ := fun q v ↦ F z R a q.1 v * F z R a v q.2
  have hcont : ContinuousOn (fun q ↦ ∫ v in U, H q v ∂μ) (U ×ˢ U) := by
    apply continuousOn_of_dominated (bound := fun _ ↦ M*M)
    · intro q _
      exact ((((HM hr z R a ha).comp (measurable_const.prodMk measurable_id)).mul
        ((HM hr z R a ha).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable).restrict
    · intro q _
      apply Eventually.of_forall
      intro v
      dsimp only [H]
      rw [norm_mul]
      exact mul_le_mul (HB hr z R a ha q.1 v) (HB hr z R a ha v q.2)
        (norm_nonneg _) hM
    · exact integrable_const (M*M)
    · apply Eventually.of_forall
      intro v
      exact ((continuousOn_start μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr hCV hratio z R a ha v).comp
        continuous_fst.continuousOn (fun (q : X × X) (hq : q ∈ U ×ˢ U) ↦ hq.1)).mul
        ((HC hr z R a ha v).comp continuous_snd.continuousOn (fun (q : X × X) (hq : q ∈ U ×ˢ U) ↦ hq.2))
  apply hcont.congr
  intro q _
  change F z R t q.1 q.2 = ∫ v in U, F z R a q.1 v * F z R a v q.2 ∂μ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← SourceBallHuntChapman.convolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R a a ha ha q.1 q.2,haa]
  · intro v hv
    have hz : F z R a q.1 v = 0 := by
      change v ∉ Metric.ball z R at hv
      by_cases hx : q.1 ∈ Metric.ball z R
      · simp only [SourceBallHuntDensityMeasurable.kernel,Set.indicator_of_mem hx,
          Set.indicator_of_notMem hv]
      · simp only [SourceBallHuntDensityMeasurable.kernel,Set.indicator_of_notMem hx]
    rw [hz,zero_mul]
end BCCK.SourceBallHuntSpatialContinuity
