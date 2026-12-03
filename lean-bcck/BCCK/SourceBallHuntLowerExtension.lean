module
public import BCCK.SourceBallHuntSpatialContinuity
public import Mathlib.Topology.Order.Lattice

/-! # All-point lower bounds from almost-everywhere bounds for the original killed heat density -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntLowerExtension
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
local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
variable [SFinite μ] (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
omit [SFinite μ] [BorelSpace X] [SecondCountableTopology X] in
/-- Ahlfors lower volume gives full support on the original space. -/
private theorem openPos {dh cv : ℝ} (hcv : 0 < cv)
    (hlvol : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cv*a^dh) ≤ μ (Metric.ball x a)) :
    μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha,haU⟩ := Metric.isOpen_iff.mp hU x hx
  exact ((ENNReal.ofReal_pos.mpr (mul_pos hcv (Real.rpow_pos_of_pos ha _))).trans_le
    ((hlvol x a ha).trans (measure_mono haU))).ne'

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
omit [SFinite μ] in
/-- Continuity extends any a.e. lower bound to every pair in the source squared inner ball. -/
theorem squared_core (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (z : X) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε < 1)
    (t : ℝ≥0) (ht : 0 < t) (L : ℝ)
    (hbound : ∀ᵐ q ∂(μ.prod μ).restrict
      ((Metric.ball z (ε^2*R)) ×ˢ (Metric.ball z (ε^2*R))), L ≤ F z R t q.1 q.2) :
    ∀ x y, dist x z < ε^2*R → dist y z < ε^2*R → L ≤ F z R t x y := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite z dh CV hvolU
  let : μ.IsOpenPosMeasure := openPos μ hcV hvolL
  let U := (Metric.ball z (ε^2*R)) ×ˢ (Metric.ball z (ε^2*R))
  have hU : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hsmall : ε^2*R ≤ R := by
    have hsq : ε^2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1.le)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hR.le
  have hsub : U ⊆ (Metric.ball z R) ×ˢ (Metric.ball z R) := by
    exact Set.prod_mono (Metric.ball_subset_ball hsmall) (Metric.ball_subset_ball hsmall)
  have hcU : ContinuousOn (Function.uncurry (F z R t)) U :=
    (SourceBallHuntSpatialContinuity.continuousOn_joint μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
      hr hCV hratio z R t ht).mono hsub
  have he : (fun q ↦ max L (F z R t q.1 q.2)) =ᵐ[(μ.prod μ).restrict U]
      Function.uncurry (F z R t) :=
    hbound.mono fun q hq ↦ max_eq_right hq
  have hm : ContinuousOn (fun q ↦ max L (F z R t q.1 q.2)) U :=
    (continuousOn_const : ContinuousOn (fun _ : X × X ↦ L) U).sup hcU
  have hh := Measure.eqOn_open_of_ae_eq he hU hm hcU
  intro x y hx hy
  have hxy : (x,y) ∈ U := ⟨hx,hy⟩
  exact (le_max_left L (F z R t x y)).trans_eq (hh hxy)
end BCCK.SourceBallHuntLowerExtension
