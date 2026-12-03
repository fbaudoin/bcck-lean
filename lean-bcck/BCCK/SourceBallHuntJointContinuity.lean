module
public import BCCK.SourceBallHuntL2Rows
public import BCCK.ContractiveJointAction
/-!
# Genuine joint positive-time and spatial killed-density continuity

At each positive time t0 fix a=t0/4. In a time neighborhood the literal actual
density equals the inner product of its fixed-a L² row and column through the
actual remaining-time killed evolution. Genuine joint strong-C0 action and L²
section continuity prove the claim, including the positive real-time version.
No stopping-time boundary nullness or point-evaluation premise is used.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallHuntJointContinuity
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

local notation "ROW" => SourceBallHuntL2Rows.row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
  dh cV CV hcV hvolL hvolU
local notation "COL" => SourceBallHuntL2Rows.column μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp
  dh cV CV hcV hvolL hvolU
variable [SFinite μ]
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousAt_density (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (hsym : ∀ u > 0, ∀ x y, p u x y = p u y x)
    (z : X) (R : ℝ) (q₀ : ℝ≥0 × (X × X)) (ht : 0 < q₀.1)
    (hx : q₀.2.1 ∈ Metric.ball z R) (hy : q₀.2.2 ∈ Metric.ball z R) :
    ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ F z R q.1 q.2.1 q.2.2) q₀ := by
  let a : ℝ≥0 := q₀.1/4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hgap : a+a < q₀.1 := by dsimp only [a]; linarith
  let E := SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R
  have hEc : Continuous (fun w : ℝ≥0 × Lp ℝ 2 μ ↦ E w.1 w.2) :=
    ContractiveJointAction.continuous E
      (SourceBallKilledEvolution.norm_evolution_le μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R)
      (SourceBallKilledC0.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R)
  have hxproj : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ q.2.1) q₀ := by fun_prop
  have hyproj : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ q.2.2) q₀ := by fun_prop
  have hrow : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ ROW hr z R a ha q.2.1) q₀ :=
    ((SourceBallHuntL2Rows.continuousOn_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
      hupper hp dh cV CV hcV hvolL hvolU hr hCV hratio z R a ha).continuousAt
      (Metric.isOpen_ball.mem_nhds hx)).comp (f := fun q : ℝ≥0 × (X × X) ↦ q.2.1) (x := q₀) hxproj
  have hcol : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ COL hr z R a ha q.2.2) q₀ :=
    ((SourceBallHuntL2Rows.continuousOn_column μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
      hupper hp dh cV CV hcV hvolL hvolU hr z R a ha).continuousAt
      (Metric.isOpen_ball.mem_nhds hy)).comp (f := fun q : ℝ≥0 × (X × X) ↦ q.2.2) (x := q₀) hyproj
  have htime : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦ q.1-(a+a)) q₀ :=
    (continuous_fst.sub continuous_const).continuousAt
  have hH : ContinuousAt (fun q : ℝ≥0 × (X × X) ↦
      inner ℝ (ROW hr z R a ha q.2.1) (E (q.1-(a+a)) (COL hr z R a ha q.2.2))) q₀ :=
    continuous_inner.continuousAt.comp (hrow.prodMk (hEc.continuousAt.comp (htime.prodMk hcol)))
  apply hH.congr_of_eventuallyEq
  have hevent : ∀ᶠ q : ℝ≥0 × (X × X) in 𝓝 q₀, a+a < q.1 :=
    continuous_fst.continuousAt.eventually (eventually_gt_nhds hgap)
  filter_upwards [hevent] with q hq
  have hh : 0 < q.1-(a+a) := tsub_pos_iff_lt.mpr hq
  have heq : a+((q.1-(a+a))+a) = q.1 := by
    calc _ = (q.1-(a+a))+(a+a) := by ring
         _ = q.1 := tsub_add_cancel_of_le hq.le
  have he := SourceBallHuntL2Rows.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
    hupper hp dh cV CV hcV hvolL hvolU hr hsym z R a (q.1-(a+a)) ha hh q.2.1 q.2.2
  simpa only [E,heq] using he.symm
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousOn_density (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (hsym : ∀ u > 0, ∀ x y, p u x y = p u y x) (z : X) (R : ℝ) :
    ContinuousOn (fun q : ℝ≥0 × (X × X) ↦ F z R q.1 q.2.1 q.2.2)
      {q | 0 < q.1 ∧ q.2.1 ∈ Metric.ball z R ∧ q.2.2 ∈ Metric.ball z R} := by
  intro q hq
  exact (continuousAt_density μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
    hupper hp dh cV CV hcV hvolL hvolU hr hCV hratio hsym z R q hq.1 hq.2.1 hq.2.2).continuousWithinAt
include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hcV hvolL hvolU in
theorem continuousOn_real_density (hr : 0 ≤ r) (hCV : 0 < CV) (hratio : r = dh/dw)
    (hsym : ∀ u > 0, ∀ x y, p u x y = p u y x) (z : X) (R : ℝ) :
    ContinuousOn (fun q : ℝ × (X × X) ↦ F z R q.1.toNNReal q.2.1 q.2.2)
      {q | 0 < q.1 ∧ q.2.1 ∈ Metric.ball z R ∧ q.2.2 ∈ Metric.ball z R} := by
  intro q hq
  have hm : Continuous (fun w : ℝ × (X × X) ↦ (w.1.toNNReal,w.2)) :=
    (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
  exact ((continuousAt_density μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower
    hupper hp dh cV CV hcV hvolL hvolU hr hCV hratio hsym z R (q.1.toNNReal,q.2)
    (Real.toNNReal_pos.mpr hq.1) hq.2.1 hq.2.2).comp
      (f := fun w : ℝ × (X × X) ↦ (w.1.toNNReal,w.2)) (x := q) hm.continuousAt).continuousWithinAt
end BCCK.SourceBallHuntJointContinuity
