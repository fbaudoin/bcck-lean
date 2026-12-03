module
public import BCCK.ContinuousKernelDensity
public import BCCK.BallContinuousHuntRepresentative
public import BCCK.SourceBallKilledSemigroup
public import BCCK.SubGaussianKernelBounds
/-!
# Joint measurability of the genuine original interior Hunt density

The actual heat minus integrable exit error is extended by zero outside the
open ball in both coordinates. It has bounded integrable rows and represents
the same original killed measures at every starting point. Shrinking-ball
averages recover each continuous interior density value from actual measurable
transition masses. Carathéodory gives joint starting/interior-endpoint
measurability, without a measurable family of original path laws as a premise.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology Classical
noncomputable section
namespace BCCK.SourceBallHuntDensityMeasurable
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

/-- The literal continuous interior Hunt representative, zero outside the ball. -/
def kernel (z : X) (R : ℝ) (t : ℝ≥0) (x y : X) : ℝ :=
  (Metric.ball z R).indicator (fun x ↦ (Metric.ball z R).indicator
    (BallContinuousHuntRepresentative.kernel (P x) p B x z R t) y) x
local notation "F" => kernel p P B

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
private theorem outside_zero (z : X) (R : ℝ) (t : ℝ≥0) (x : X)
    (hx : x ∉ Metric.ball z R) : κ z R t x = 0 := by
  have he := congrArg (fun q : Kernel X X ↦ q x)
    (SourceBallKilledSemigroup.chapman μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R 0 t)
  simp only [zero_add,Kernel.comp_apply] at he
  rw [SourceBallKilledSemigroup.zero μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R x,ite_eq_right hx,Measure.bind_zero_left] at he
  exact he

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SecondCountableTopology X] in
/-- Every original starting point has a continuous interior endpoint density. -/
theorem continuousOn_row (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    ContinuousOn (F z R t x) (Metric.ball z R) := by
  by_cases hx : x ∈ Metric.ball z R
  · have hp0 := BallContinuousHuntRepresentative.source_properties μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hn dh cV CV hcV hvolL hvolU hr x z R t ht hx
    apply hp0.1.congr
    intro y hy
    simp only [kernel,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
  · have he : F z R t x = 0 := by funext y; simp [kernel,hx]
    rw [he]
    exact continuousOn_const

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SecondCountableTopology X] in
/-- The actual zero-extended density is nonnegative at every point. -/
theorem nonneg (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x y : X) :
    0 ≤ F z R t x y := by
  by_cases hx : x ∈ Metric.ball z R
  · by_cases hy : y ∈ Metric.ball z R
    · simpa only [kernel,Set.indicator_of_mem hx,Set.indicator_of_mem hy] using
        (BallContinuousHuntRepresentative.source_properties μ p P ℱ B hadapt hsmp hc
          r dw c C hdw hcv hCv hlaw hlower hupper hp hn dh cV CV hcV hvolL hvolU
          hr x z R t ht hx).2.1 y hy
    · simp only [kernel,Set.indicator_of_mem hx,Set.indicator_of_notMem hy,le_refl]
  · simp only [kernel,Set.indicator_of_notMem hx,le_refl]

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SecondCountableTopology X] in
/-- The original uniform heat upper profile bounds the entire actual density. -/
theorem norm_le (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x y : X) :
    ‖F z R t x y‖ ≤ C*(t : ℝ)^(-r) := by
  have hM : 0 ≤ C*(t : ℝ)^(-r) := mul_nonneg hCv.le (Real.rpow_nonneg ht.le _)
  by_cases hx : x ∈ Metric.ball z R
  · by_cases hy : y ∈ Metric.ball z R
    · rw [Real.norm_eq_abs,abs_of_nonneg (nonneg μ p P ℱ B hadapt hsmp hc r dw c C hdw
        hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x y)]
      have hE := integral_nonneg_of_ae (BallExitRealError.value_nonneg (P x) ℱ B hadapt
        z R t (hc x) p hn y)
      have hu := SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper t ht x y
      simp only [kernel,Set.indicator_of_mem hx,Set.indicator_of_mem hy,
        BallContinuousHuntRepresentative.kernel]
      linarith
    · simpa only [kernel,Set.indicator_of_mem hx,Set.indicator_of_notMem hy,norm_zero] using hM
  · simpa only [kernel,Set.indicator_of_notMem hx,norm_zero] using hM

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SecondCountableTopology X] in
/-- Every genuine row is integrable before any density identity is used. -/
theorem integrable_row (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    Integrable (F z R t x) μ := by
  have hball : μ (Metric.ball z R) < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  let : IsFiniteMeasure (μ.restrict (Metric.ball z R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hball⟩
  have hcont := continuousOn_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x
  have hi : IntegrableOn (F z R t x) (Metric.ball z R) μ :=
    Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_ball) _
      (Eventually.of_forall (norm_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x))
  have he : (Metric.ball z R).indicator (F z R t x) = F z R t x := by
    funext y
    by_cases hy : y ∈ Metric.ball z R
    · simp only [Set.indicator_of_mem hy]
    · by_cases hx : x ∈ Metric.ball z R <;> simp [kernel,hx,hy]
  rw [← he]
  exact hi.integrable_indicator measurableSet_ball

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- The same original killed transition measure has this actual density at every start. -/
theorem density (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    κ z R t x = μ.withDensity (fun y ↦ ENNReal.ofReal (F z R t x y)) := by
  by_cases hx : x ∈ Metric.ball z R
  · have hid := (BallContinuousHuntRepresentative.source_properties μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hn dh cV CV hcV hvolL hvolU
      hr x z R t ht hx).2.2
    have he : (fun y ↦ ENNReal.ofReal (F z R t x y)) = (Metric.ball z R).indicator
        (fun y ↦ ENNReal.ofReal (BallContinuousHuntRepresentative.kernel (P x) p B x z R t y)) := by
      funext y
      by_cases hy : y ∈ Metric.ball z R <;> simp [kernel,hx,hy]
    rw [he,withDensity_indicator measurableSet_ball]
    exact hid.symm
  · rw [outside_zero μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R t x hx]
    simp only [kernel,Set.indicator_of_notMem hx,ENNReal.ofReal_zero]
    change (0 : Measure X) = μ.withDensity 0
    simp
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- Measurable original killed transition masses recover each interior density section. -/
theorem measurable_start (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (y : X) (hy : y ∈ Metric.ball z R) : Measurable (fun x ↦ F z R t x y) := by
  let ρ : ℕ → ℝ := fun n ↦ 1/(n+1)
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hρpos (n : ℕ) : 0 < ρ n := by dsimp only [ρ]; positivity
  have hpos (n : ℕ) : μ (Metric.ball y (ρ n)) ≠ 0 := by
    exact ((ENNReal.ofReal_pos.mpr (mul_pos hcV (Real.rpow_pos_of_pos (hρpos n) dh))).trans_le
      (hvolL y (ρ n) (hρpos n))).ne'
  have hfinite (n : ℕ) : μ (Metric.ball y (ρ n)) < ∞ :=
    (hvolU y (ρ n) (hρpos n)).trans_lt ENNReal.ofReal_lt_top
  exact ContinuousKernelDensity.measurable_evaluation μ (κ z R t) (F z R t)
    (integrable_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
      dh cV CV hcV hvolL hvolU hr z R t ht)
    (nonneg μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
      dh cV CV hcV hvolL hvolU hr z R t ht)
    (density μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
      dh cV CV hcV hvolL hvolU hr z R t ht) y
    (fun x ↦ (continuousOn_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x).continuousAt
        (Metric.isOpen_ball.mem_nhds hy)) ρ hρ hpos hfinite

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- The actual density is jointly measurable in original start and interior endpoint. -/
theorem measurable_joint (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (fun q : X × Metric.ball z R ↦ F z R t q.1 q.2) := by
  have hcont (x : X) : Continuous (fun y : Metric.ball z R ↦ F z R t x y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((continuousOn_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
      hupper hp dh cV CV hcV hvolL hvolU hr z R t ht x).continuousAt
        (Metric.isOpen_ball.mem_nhds y.property)).comp continuous_subtype_val.continuousAt
  have hm (y : Metric.ball z R) : Measurable (fun x ↦ F z R t x y) :=
    measurable_start μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
      dh cV CV hcV hvolL hvolU hr z R t ht y y.property
  have h := measurable_uncurry_of_continuous_of_measurable hcont hm
  exact h.comp measurable_swap
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
/-- The genuine zero extension is jointly measurable on the entire original product. -/
theorem measurable_full (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (Function.uncurry (F z R t)) := by
  let S : Set (X × X) := {q | q.2 ∈ Metric.ball z R}
  have hS : MeasurableSet S := measurable_snd measurableSet_ball
  apply measurable_of_restrict_of_restrict_compl hS
  · have hj := measurable_joint μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R t ht
    have hmap : Measurable (fun q : S ↦
        (q.val.1,(⟨q.val.2,q.property⟩ : Metric.ball z R))) := by fun_prop
    exact hj.comp hmap
  · have he : (Sᶜ.domRestrict (Function.uncurry (F z R t))) = (fun _ ↦ (0 : ℝ)) := by
      funext q
      change F z R t q.val.1 q.val.2 = 0
      have hy : q.val.2 ∉ Metric.ball z R := q.property
      by_cases hx : q.val.1 ∈ Metric.ball z R <;> simp [kernel,hx,hy]
    rw [he]
    exact measurable_const
end BCCK.SourceBallHuntDensityMeasurable
