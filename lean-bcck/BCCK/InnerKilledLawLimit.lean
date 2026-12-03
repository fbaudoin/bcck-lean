module
public import BCCK.InnerBallExhaustion
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Literal original killed laws under strict inner-radius exhaustion

The unchanged original completed path law yields monotone killed measures and
exact increasing endpoint-event masses. No measurable starting-law kernel,
canonical part form, zero-time density or pointwise killed kernel is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.InnerKilledLawLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)

include ℱ hadapt in
/-- Every original killed-law evaluation is its exact original surviving horizon event. -/
theorem eval (z : X) (R : ℝ) (T : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    BallKilledLaw.law Q B z R T A = Q.completion
      ((fun ω ↦ B T (PAM.ProbabilityCompletion.forget Q ω)) ⁻¹' A ∩
        BallKilledLaw.survives Q B z R T) := by
  rw [BallKilledLaw.law,Measure.map_apply (BallKilledLaw.measurable_horizon Q ℱ B hadapt T) hA,
    Measure.restrict_apply ((BallKilledLaw.measurable_horizon Q ℱ B hadapt T) hA)]

include ℱ hadapt in
/-- True original killed laws are radius-monotone, with no continuity replacement on bad paths. -/
theorem law_mono_radius (z : X) (R S : ℝ) (hRS : R ≤ S) (T : ℝ≥0) :
    BallKilledLaw.law Q B z R T ≤ BallKilledLaw.law Q B z S T := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [eval Q ℱ B hadapt z R T A hA,eval Q ℱ B hadapt z S T A hA]
  apply measure_mono
  intro ω hω
  exact ⟨hω.1,hω.2.trans_le (InnerBallExhaustion.firstHit_mono B z R S hRS
    (PAM.ProbabilityCompletion.forget Q ω))⟩

include ℱ hadapt in
/-- Concrete inner-ball killed laws increase as actual measures. -/
theorem monotone_law (z : X) (R : ℝ) (T : ℝ≥0) :
    Monotone (fun n ↦ BallKilledLaw.law Q B z (InnerBallExhaustion.radius R n) T) := by
  intro i j hij
  exact law_mono_radius Q ℱ B hadapt z _ _ (InnerBallExhaustion.radius_mono R hij) T

include ℱ hadapt in
/-- Every measurable endpoint event has exact increasing inner-ball original killed mass. -/
theorem eval_iSup (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
    (z : X) (R : ℝ) (T : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    BallKilledLaw.law Q B z R T A =
      ⨆ n : ℕ, BallKilledLaw.law Q B z (InnerBallExhaustion.radius R n) T A := by
  let E := (fun ω ↦ B T (PAM.ProbabilityCompletion.forget Q ω)) ⁻¹' A
  let S := fun n ↦ BallKilledLaw.survives Q B z (InnerBallExhaustion.radius R n) T
  have he : E ∩ BallKilledLaw.survives Q B z R T =ᵐ[Q.completion] ⋃ n : ℕ, E ∩ S n := by
    rw [← inter_iUnion]
    filter_upwards [InnerBallExhaustion.survives_iUnion_ae B Q hc z R T] with ω hω
    exact congrArg (fun b : Prop ↦ ω ∈ E ∧ b) hω
  have hm : Monotone (fun n ↦ E ∩ S n) := by
    intro i j hij
    exact inter_subset_inter le_rfl (InnerBallExhaustion.monotone_survives B Q z R T hij)
  calc
    _ = Q.completion (E ∩ BallKilledLaw.survives Q B z R T) := eval Q ℱ B hadapt z R T A hA
    _ = Q.completion (⋃ n : ℕ, E ∩ S n) := measure_congr he
    _ = ⨆ n : ℕ, Q.completion (E ∩ S n) := hm.measure_iUnion
    _ = _ := congrArg iSup (funext (fun n ↦ (eval Q ℱ B hadapt z _ T A hA).symm))

end BCCK.InnerKilledLawLimit
