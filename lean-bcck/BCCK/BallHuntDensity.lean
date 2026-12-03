module

public import BCCK.SourceBallHunt
public import Mathlib.MeasureTheory.Measure.SubFinite

/-! # An actual extended density of the original killed law

Nonnegative measure subtraction is applied to the PROVED original Hunt measure
identity. The exit density stays extended and may be infinite at exceptional
points. The resulting killed-law representative is not asserted to be the
canonical continuous killed heat kernel; all-point interior identification and
bounds are separate obligations.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallHuntDensity
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- A nonnegative extended law-density representative, with the ACTUAL extended exit density. -/
def lawDensity (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (x z : X) (R : ℝ) (t : ℝ≥0) (v : X) : ℝ≥0∞ :=
  ENNReal.ofReal (p t x v) - BallExitKernel.density Q p B z R t v

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- The representative lies below the original finite heat value, even at exceptional points. -/
theorem lawDensity_le (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (x z : X) (R : ℝ) (t : ℝ≥0) (v : X) :
    lawDensity Q p B x z R t v ≤ ENNReal.ofReal (p t x v) := tsub_le_self

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- Killed-law density finiteness does not assert that the exit density is finite. -/
theorem lawDensity_lt_top (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (x z : X) (R : ℝ) (t : ℝ≥0) (v : X) : lawDensity Q p B x z R t v < ∞ :=
  (lawDensity_le Q p B x z R t v).trans_lt ENNReal.ofReal_lt_top

/-- The original source data DERIVE an actual density of the ACTUAL killed path law.
No Hunt identity, killed density, finite exit density or initial-state conclusion is supplied. -/
theorem source_law_identity (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x z : X) (R : ℝ)
    (t : ℝ≥0) (ht : 0 < t)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
    (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ)
    (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
    (hlower : ∀ s > 0, ∀ y v,
      c * s ^ (-r) * Real.exp (-(C * (dist y v ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s y v)
    (hupper : ∀ s > 0, ∀ y v,
      p s y v ≤ C * s ^ (-r) * Real.exp (-(c * (dist y v ^ dw / s) ^ (1 / (dw - 1)))))
    (hxin : dist x z < R) :
    (μ.restrict (Metric.ball z R)).withDensity (lawDensity (P x) p B x z R t) =
      BallKilledLaw.law (P x) B z R t := by
  let H : X → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (p t x v)
  let D : X → ℝ≥0∞ := BallExitKernel.density (P x) p B z R t
  have hball : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have hD : Measurable D := BallExitKernel.measurable_density (P x) ℱ B hadapt z R t hc p hp
  have hslice : Continuous (fun a : X × X ↦ p t a.1 a.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < (t : ℝ) from ht)] using
      PositiveTimeHeat.continuous_slice p hp t ht
  have hH : Measurable H :=
    (hslice.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hm := BallExitKernel.source_mass_finite P ℱ B hadapt x z R t hc μ p hp hn hlaw
  let : IsFiniteMeasure (BallExitKernel.measure μ (P x) p B z R t) :=
    ⟨by rw [BallExitKernel.measure_univ]; exact hm.2.1.trans_lt (by norm_num)⟩
  have hfin : IsFiniteMeasure ((μ.restrict (Metric.ball z R)).withDensity D) := by
    rw [← restrict_withDensity hball]
    exact inferInstanceAs (IsFiniteMeasure
      ((BallExitKernel.measure μ (P x) p B z R t).restrict (Metric.ball z R)))
  let : IsFiniteMeasure ((μ.restrict (Metric.ball z R)).withDensity D) := hfin
  have hh := SourceBallHunt.source_measure_identity P ℱ B hadapt hsmp x z R t ht hc μ p hp hn
    hlaw r dw c C hdw hcv hCv hlower hupper hxin
  have hbase : (μ.restrict (Metric.ball z R)).withDensity H = BallKilledLaw.law (P x) B z R t +
      (μ.restrict (Metric.ball z R)).withDensity D := by
    simpa only [H, D, HeatL2Operator.rowMeasure, BallExitKernel.measure,
      restrict_withDensity hball] using hh
  change (μ.restrict (Metric.ball z R)).withDensity (H - D) = _
  rw [Measure.withDensity_sub hH hD, hbase, Measure.add_sub_cancel]

end BCCK.BallHuntDensity
