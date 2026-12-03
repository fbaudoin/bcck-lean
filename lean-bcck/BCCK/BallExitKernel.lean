module

public import BCCK.BallExitContribution
public import BCCK.CompletedStoppedState
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Genuine extended nonnegative original exit kernel

The actual original bounded exit and pre-horizon event define the contribution.
All integrals defining its density are NONNEGATIVE EXTENDED integrals. Original
transition row mass and Tonelli give finite total mass and only a.e. spatial
finiteness; no default real integral is substituted at exceptional infinite points.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitKernel
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The actual original strict pre-horizon exit event on its genuine completed law. -/
def before (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) :
    Set (NullMeasurableSpace Ω Q) :=
  {ω | ContinuousBallExitTime.firstHit B z R (PAM.ProbabilityCompletion.forget Q ω) <
    (t : WithTop ℝ≥0)}

/-- Actual nonnegative remaining time, used only on the strict exit event. -/
def residual (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0)
    (ω : NullMeasurableSpace Ω Q) : ℝ≥0 :=
  t - ContinuousBallExitTime.bounded B z R t (PAM.ProbabilityCompletion.forget Q ω)

/-- Actual original state at the constructed bounded exit, without replacement of its law. -/
def state (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0)
    (ω : NullMeasurableSpace Ω Q) : X :=
  B (ContinuousBallExitTime.bounded B z R t (PAM.ProbabilityCompletion.forget Q ω))
    (PAM.ProbabilityCompletion.forget Q ω)

/-- The prescribed positive-time zero extension is used only for measurability outside the event. -/
def weight (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (z : X) (R : ℝ) (t : ℝ≥0) (q : NullMeasurableSpace Ω Q × X) : ℝ≥0∞ :=
  ENNReal.ofReal (PositiveTimeHeat.zeroExtend p (residual Q B z R t q.1)
    (state Q B z R t q.1) q.2)

/-- The genuine exit contribution, retaining every potentially infinite spatial value. -/
def density (Q : Measure Ω) (p : ℝ → X → X → ℝ) (B : ℝ≥0 → Ω → X)
    (z : X) (R : ℝ) (t : ℝ≥0) (v : X) : ℝ≥0∞ :=
  ∫⁻ ω in before Q B z R t, weight Q p B z R t (ω, v) ∂Q.completion

/-- The actual positive exit-contribution measure, defined from its extended density. -/
def measure (μ : Measure X) (Q : Measure Ω) (p : ℝ → X → X → ℝ)
    (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) : Measure X :=
  μ.withDensity (density Q p B z R t)

omit [SecondCountableTopology X] [BorelSpace X] in
/-- Its total mass is literally the nonnegative spatial integral, without real conversion. -/
theorem measure_univ (μ : Measure X) (Q : Measure Ω) (p : ℝ → X → X → ℝ)
    (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) :
    measure μ Q p B z R t univ = ∫⁻ v, density Q p B z R t v ∂μ := by
  rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

variable (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))

include hadapt hc in
omit [SecondCountableTopology X] in
/-- The actual pre-exit event is measurable under the true original-law completion. -/
theorem measurable_before : MeasurableSet (before Q B z R t) :=
  (CompletedBallExitTime.filtration Q ℱ).le t _
    ((CompletedBallExitTime.isStoppingTime Q B ℱ hadapt z z R hc).measurableSet_lt t)

include hadapt hc in
omit [SecondCountableTopology X] in
/-- Actual bounded stopping gives actual measurable remaining time. -/
theorem measurable_residual : Measurable (residual Q B z R t) := by
  have hs := CompletedBallExitTime.isStoppingTime_bounded Q B ℱ hadapt z z R t hc
  have hm := StrongMarkovStateProperty.measurable_finite_stopping
    (CompletedBallExitTime.filtration Q ℱ)
    (fun ω ↦ ContinuousBallExitTime.bounded B z R t (PAM.ProbabilityCompletion.forget Q ω)) hs
  exact measurable_const.sub (hm.mono hs.measurableSpace_le le_rfl)

include hadapt hc in
/-- Actual original stopped-state measurability applies to the constructed bounded exit. -/
theorem measurable_state : Measurable (state Q B z R t) := by
  have hs := CompletedBallExitTime.isStoppingTime_bounded Q B ℱ hadapt z z R t hc
  exact (CompletedStoppedState.measurable_state Q ℱ B hadapt z hc
    (ContinuousBallExitTime.bounded B z R t) hs).mono hs.measurableSpace_le le_rfl

include hadapt hc in
/-- Source positive-time continuity gives genuine joint sample/spatial weight measurability. -/
theorem measurable_weight (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1}) :
    Measurable (weight Q p B z R t) := by
  have hr := measurable_residual Q ℱ B hadapt z R t hc
  have hY := measurable_state Q ℱ B hadapt z R t hc
  have htime : Measurable (fun q : NullMeasurableSpace Ω Q × X ↦
      ((residual Q B z R t q.1 : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp (hr.comp measurable_fst)
  exact ((PositiveTimeHeat.measurable p hp).comp
    (htime.prodMk ((hY.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal

include hadapt hc in
/-- The extended exit density is a genuine measurable spatial function. -/
theorem measurable_density [IsProbabilityMeasure Q] (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1}) :
    Measurable (density Q p B z R t) :=
  Measurable.lintegral_prod_left' (μ := Q.completion.restrict (before Q B z R t))
    (measurable_weight Q ℱ B hadapt z R t hc p hp)

/-- The actual original exit density has EXACT probability mass, hence is finite only spatially a.e.
This is derived by nonnegative Tonelli and original transition row mass, not a Hunt premise. -/
theorem source_mass_finite (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (x z : X) (R : ℝ) (t : ℝ≥0)
    (hpaths : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
    (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ) :
    (∫⁻ v, density (P x) p B z R t v ∂μ) = (P x).completion (before (P x) B z R t) ∧
    (∫⁻ v, density (P x) p B z R t v ∂μ) ≤ 1 ∧
      ∀ᵐ v ∂μ, density (P x) p B z R t v < ∞ := by
  let Q := P x
  let E := before Q B z R t
  have hw := measurable_weight Q ℱ B hadapt z R t hpaths p hp
  have hE := measurable_before Q ℱ B hadapt z R t hpaths
  have hrow : ∀ᵐ ω ∂Q.completion.restrict E,
      (∫⁻ v, weight Q p B z R t (ω, v) ∂μ) = 1 := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have ht : ContinuousBallExitTime.bounded B z R t
        (PAM.ProbabilityCompletion.forget Q ω) < t :=
      (BallExitHorizon.bounded_lt_iff B z R t _).mpr hω
    have hu : 0 < residual Q B z R t ω := tsub_pos_iff_lt.mpr ht
    have hm : (∫ v, p (residual Q B z R t ω) (state Q B z R t ω) v ∂μ) = 1 :=
      HeatTransitionExpectation.row_mass μ (P (state Q B z R t ω))
        (B (residual Q B z R t ω)) (p (residual Q B z R t ω)) (state Q B z R t ω)
        (hlaw _ hu _)
    have hi : Integrable (p (residual Q B z R t ω) (state Q B z R t ω)) μ := by
      apply Integrable.of_integral_ne_zero
      rw [hm]
      norm_num
    have hlin : (∫⁻ v, ENNReal.ofReal
        (p (residual Q B z R t ω) (state Q B z R t ω) v) ∂μ) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn _ hu _)), hm]
      norm_num
    simpa only [weight, PositiveTimeHeat.zeroExtend_of_pos p
      (show 0 < (residual Q B z R t ω : ℝ) from hu)] using hlin
  have hmass : (∫⁻ v, density Q p B z R t v ∂μ) = Q.completion E := by
    change (∫⁻ v, ∫⁻ ω in E, weight Q p B z R t (ω, v) ∂Q.completion ∂μ) = _
    rw [lintegral_lintegral_swap (μ := μ) (ν := Q.completion.restrict E)
      (f := fun v ω ↦ weight Q p B z R t (ω, v))
      (hw.comp measurable_swap).aemeasurable, lintegral_congr_ae hrow]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hle : (∫⁻ v, density Q p B z R t v ∂μ) ≤ 1 := by
    rw [hmass]
    exact prob_le_one
  refine ⟨hmass, hle, ?_⟩
  exact ae_lt_top (measurable_density Q ℱ B hadapt z R t hpaths p hp)
    (ne_of_lt (hle.trans_lt (by norm_num)))

end BCCK.BallExitKernel
