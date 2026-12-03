module
public import BCCK.BoundedL2Sections
public import BCCK.SourceBallHuntSpatialContinuity
public import BCCK.SourceBallKilledC0
/-!
# Actual original L² rows and columns of the killed Hunt density

Finite-ball bounded sections and isometric zero extension give original-measure
L² classes with the literal density as their AE representative. Both parameter
maps are interior-continuous. Triple actual CK identifies their true pairing
through the same original killed evolution; no bounded point evaluation or
literal killed symmetry is assumed.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntL2Rows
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

def row (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) : Lp ℝ 2 μ := by
  have hfinite : μ (Metric.ball z R) < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  exact BoundedL2SectionsExtension.value μ (Metric.ball z R) measurableSet_ball hfinite
    (F z R t) (fun w ↦ ((HM hr z R t ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (C*(t : ℝ)^(-r)) (HB hr z R t ht) x

def column (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (y : X) : Lp ℝ 2 μ := by
  have hfinite : μ (Metric.ball z R) < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  exact BoundedL2SectionsExtension.value μ (Metric.ball z R) measurableSet_ball hfinite
    (fun w v ↦ F z R t v w)
    (fun w ↦ ((HM hr z R t ht).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (C*(t : ℝ)^(-r)) (fun w v ↦ HB hr z R t ht v w) y

local notation "ROW" => row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
  dh cV CV hcV hvolL hvolU
local notation "COL" => column μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
  dh cV CV hcV hvolL hvolU
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem row_ae (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    (ROW hr z R t ht x : X → ℝ) =ᵐ[μ] F z R t x := by
  unfold row
  have hfinite : μ (Metric.ball z R) < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  have he := BoundedL2SectionsExtension.value_ae μ (Metric.ball z R) measurableSet_ball hfinite
    (F z R t) (fun w ↦ ((HM hr z R t ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (C*(t : ℝ)^(-r)) (HB hr z R t ht) x
  filter_upwards [he] with v hv
  rw [hv]
  by_cases hy : v ∈ Metric.ball z R
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy]
    by_cases hx : x ∈ Metric.ball z R <;> simp [SourceBallHuntDensityMeasurable.kernel,hx,hy]
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem column_ae (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (y : X) :
    (COL hr z R t ht y : X → ℝ) =ᵐ[μ] fun v ↦ F z R t v y := by
  unfold column
  have hfinite : μ (Metric.ball z R) < ∞ := by
    by_cases hR : 0 < R
    · exact (hvolU z R hR).trans_lt ENNReal.ofReal_lt_top
    · simp [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
  have he := BoundedL2SectionsExtension.value_ae μ (Metric.ball z R) measurableSet_ball hfinite
    (fun w v ↦ F z R t v w)
    (fun w ↦ ((HM hr z R t ht).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (C*(t : ℝ)^(-r)) (fun w v ↦ HB hr z R t ht v w) y
  filter_upwards [he] with v hv
  rw [hv]
  by_cases hx : v ∈ Metric.ball z R
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    simp only [SourceBallHuntDensityMeasurable.kernel,Set.indicator_of_notMem hx]
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousOn_row (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (ROW hr z R t ht) (Metric.ball z R) := by
  unfold row
  apply BoundedL2SectionsExtension.continuousOn_value
  · exact mul_nonneg hCv.le (Real.rpow_nonneg (by positivity) _)
  · intro v
    exact SourceBallHuntSpatialContinuity.continuousOn_start μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
      hr hCV hratio z R t ht v
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousOn_column (hr : 0 ≤ r) (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (COL hr z R t ht) (Metric.ball z R) := by
  unfold column
  apply BoundedL2SectionsExtension.continuousOn_value
  · exact mul_nonneg hCv.le (Real.rpow_nonneg (by positivity) _)
  · intro v
    exact HC hr z R t ht v

variable [SFinite μ]
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem inner_evolution (hr : 0 ≤ r) (hsym : ∀ u > 0, ∀ x y, p u x y = p u y x)
    (z : X) (R : ℝ) (a h : ℝ≥0) (ha : 0 < a) (hh : 0 < h) (x y : X) :
    inner ℝ (ROW hr z R a ha x)
      (SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R h (COL hr z R a ha y)) =
      F z R (a+(h+a)) x y := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  have he : (SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R h (COL hr z R a ha y) : X → ℝ) =ᵐ[μ]
      fun v ↦ F z R (h+a) v y := by
    filter_upwards [SourceBallKilledEvolution.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R h (COL hr z R a ha y)] with v hv
    rw [hv]
    calc (∫ w, (COL hr z R a ha y : X → ℝ) w ∂(κ z R h v)) =
          ∫ w, F z R a w y ∂(κ z R h v) := by
            apply integral_congr_ae
            exact (SourceBallKilledL2.row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc
              r dw c C hdw hcv hCv hlaw hlower hupper hp z R h hh v).ae_eq
                (column_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
                  hupper hp dh cV CV hcV hvolL hvolU hr z R a ha y)
         _ = F z R (h+a) v y := (SourceBallHuntChapman.chapman μ p P ℱ B hadapt hsmp hc
            r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
            hr z R h a hh ha v y).symm
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc _ = ∫ v, F z R a x v * F z R (h+a) v y ∂μ := by
         apply integral_congr_ae
         filter_upwards [row_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
           hupper hp dh cV CV hcV hvolL hvolU hr z R a ha x,he] with v hv hv'
         rw [hv,hv']
       _ = _ := (SourceBallHuntChapman.convolution μ p P ℱ B hadapt hsmp hc r dw c C
         hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z R a (h+a)
         ha (add_pos hh ha) x y).symm
end BCCK.SourceBallHuntL2Rows
