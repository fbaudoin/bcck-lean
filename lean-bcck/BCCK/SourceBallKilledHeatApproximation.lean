module
public import BCCK.SourceBallKilledAverage
public import BCCK.MeasureDefectIntegral
public import BCCK.HeatStrongFeller
/-!
# Continuous original heat averages approximate actual killed averages

The original heat is strong Feller on bounded Borel observables. Genuine killed
CK and original row domination show that applying a short original heat step
to the remaining killed average differs from the actual killed average by at
most the observable bound times the literal lost killed mass. No killed strong
Feller assertion or target approximation estimate is an input.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallKilledHeatApproximation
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

local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
local notation "V" => SourceBallKilledAverage.value μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp
local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower

include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem row_mass : ∀ s > 0, ∀ x, ∫ y, p s x y ∂μ = 1 := by
  intro s hs x
  have h := HeatTransitionExpectation.row_mass μ (P x) (B s.toNNReal)
    (p (s.toNNReal : ℝ)) x (hlaw s.toNNReal (Real.toNNReal_pos.mpr hs) x)
  simpa only [Real.coe_toNNReal s hs.le] using h

/-- A short original heat step applied to the actual remaining killed average. -/
def approximation (z : X) (R : ℝ) (t δ : ℝ≥0) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, p δ x y * V z R (t-δ) f y ∂μ
local notation "A" => approximation μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp

/-- Each positive original heat step gives an actual continuous approximant. -/
theorem continuous_approximation (z : X) (R : ℝ) (t δ : ℝ≥0) (hδ : 0 < δ)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) :
    Continuous (A z R t δ f) :=
  (HeatStrongFeller.positive_time μ p hp hn (row_mass μ p P B hlaw) δ hδ
    (V z R (t-δ) f)
    (SourceBallKilledAverage.measurable_value μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R (t-δ) f hf) M
    (SourceBallKilledAverage.norm_value_le μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R (t-δ) f M hM hb)).1

/-- Genuine CK and row domination bound the error by actual killed mass loss. -/
theorem norm_error_le (z : X) (R : ℝ) (t δ : ℝ≥0) (hδ : 0 < δ) (hδt : δ < t)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    (x : X) : ‖A z R t δ f x - V z R t f x‖ ≤
      M * (1 - κ z R δ x univ).toReal := by
  let H := HeatL2Operator.rowMeasure μ (p δ) x
  let K := κ z R δ x
  let g := V z R (t-δ) f
  have hgm : Measurable g := SourceBallKilledAverage.measurable_value μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R (t-δ) f hf
  have hgb : ∀ y, ‖g y‖ ≤ M := SourceBallKilledAverage.norm_value_le μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R (t-δ) f M hM hb
  let : IsProbabilityMeasure H := HeatL2Operator.row_probability μ (p δ) (hn δ hδ)
    (row_mass μ p P B hlaw δ hδ) x
  have hKH : K ≤ H := SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R δ hδ x
  have hslice : Measurable (Function.uncurry (p δ)) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < (δ : ℝ) from hδ),
      Function.uncurry_def] using
      (PositiveTimeHeat.continuous_slice p hp δ hδ).measurable
  have hrow : (∫ y, g y ∂H) = A z R t δ f x :=
    HeatL2Operator.integral_rowMeasure μ (p δ) hslice (hn δ hδ) g x
  have hcomp := SourceBallKilledAverage.compose μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp z R δ (t-δ) (tsub_pos_iff_lt.mpr hδt)
    f hf M hM hb x
  rw [add_tsub_cancel_of_le hδt.le] at hcomp
  have h := MeasureDefectIntegral.norm_sub_integral_le H K hKH g hgm.stronglyMeasurable M hgb
  rw [hrow] at h
  change ‖A z R t δ f x - V z R δ (V z R (t-δ) f) x‖ ≤
    M * (1 - κ z R δ x univ).toReal at h
  rwa [← hcomp] at h
end BCCK.SourceBallKilledHeatApproximation
