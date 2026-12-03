module
public import BCCK.InnerKilledLawLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Actual signed integrals under inner-ball killed-law exhaustion

Dominated convergence is under the unchanged original completed law, with an
integrable OUTER survival indicator. No finite spatial volume, global L¹,
bounded test function or already-proved operator limit is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.InnerKilledIntegralLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω] (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)) (z : X) (R : ℝ) (T : ℝ≥0)
local notation "S" => BallKilledLaw.survives Q B z R T
local notation "Sn" => fun n ↦ BallKilledLaw.survives Q B z (InnerBallExhaustion.radius R n) T
local notation "Y" => fun ω ↦ B T (PAM.ProbabilityCompletion.forget Q ω)

include hc in
omit [MeasurableSpace X] [BorelSpace X] in
/-- Actual survival indicators converge almost surely on the SAME completed starting law. -/
theorem ae_tendsto_indicator (f : X → ℝ) :
    ∀ᵐ ω ∂Q.completion, Tendsto (fun n ↦ (Sn n).indicator (fun ω ↦ f (Y ω)) ω)
      atTop (𝓝 ((S).indicator (fun ω ↦ f (Y ω)) ω)) := by
  filter_upwards [InnerBallExhaustion.survives_iUnion_ae B Q hc z R T] with ω hω
  by_cases hs : ω ∈ S
  · have hh : ω ∈ ⋃ n : ℕ, Sn n := hω.mp hs
    obtain ⟨n,hn⟩ := mem_iUnion.mp hh
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [indicator_of_mem hs,indicator_of_mem
      (InnerBallExhaustion.monotone_survives B Q z R T hm hn)]
  · apply tendsto_const_nhds.congr'
    filter_upwards with n
    have hn : ω ∉ Sn n := by
      intro hn
      exact hs (hn.trans_le (InnerBallExhaustion.firstHit_mono B z _ _
        (InnerBallExhaustion.radius_lt R n).le (PAM.ProbabilityCompletion.forget Q ω)))
    rw [indicator_of_notMem hs,indicator_of_notMem hn]

include hadapt in
omit [BorelSpace X] in
/-- Genuine outer killed-law integrability transfers to every actual inner law. -/
theorem integrable_inner (f : X → ℝ)
    (hi : Integrable f (BallKilledLaw.law Q B z R T)) (n : ℕ) :
    Integrable f (BallKilledLaw.law Q B z (InnerBallExhaustion.radius R n) T) :=
  hi.mono_measure (InnerKilledLawLimit.law_mono_radius Q ℱ B hadapt z _ R
    (InnerBallExhaustion.radius_lt R n).le T)

include hadapt hc in
/-- Every original integrable signed endpoint test has the true inner-radius integral limit. -/
theorem tendsto_integral (f : X → ℝ) (hf : Measurable f)
    (hi : Integrable f (BallKilledLaw.law Q B z R T)) :
    Tendsto (fun n ↦ ∫ v, f v ∂BallKilledLaw.law Q B z (InnerBallExhaustion.radius R n) T)
      atTop (𝓝 (∫ v, f v ∂BallKilledLaw.law Q B z R T)) := by
  have hS := BallKilledLaw.measurable_survives Q ℱ B hadapt z R T hc
  have hSn (n : ℕ) := BallKilledLaw.measurable_survives Q ℱ B hadapt z
    (InnerBallExhaustion.radius R n) T hc
  have hY := BallKilledLaw.measurable_horizon Q ℱ B hadapt T
  have hcomp : Measurable (fun ω ↦ f (Y ω)) := hf.comp hY
  have hi' : Integrable (fun ω ↦ f (Y ω)) (Q.completion.restrict S) := by
    exact (integrable_map_measure hf.aestronglyMeasurable hY.aemeasurable).mp hi
  have hind : Integrable ((S).indicator (fun ω ↦ f (Y ω))) Q.completion :=
    (integrable_indicator_iff hS).mpr hi'
  have hl : Tendsto (fun n ↦ ∫ ω, (Sn n).indicator (fun ω ↦ f (Y ω)) ω ∂Q.completion)
      atTop (𝓝 (∫ ω, (S).indicator (fun ω ↦ f (Y ω)) ω ∂Q.completion)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖(S).indicator (fun ω ↦ f (Y ω)) ω‖)
    · intro n
      exact (hcomp.indicator (hSn n)).aestronglyMeasurable
    · exact hind.norm
    · intro n
      apply Eventually.of_forall
      intro ω
      apply norm_indicator_le_of_subset
      intro v hv
      exact hv.trans_le (InnerBallExhaustion.firstHit_mono B z _ _
        (InnerBallExhaustion.radius_lt R n).le (PAM.ProbabilityCompletion.forget Q v))
    · exact ae_tendsto_indicator Q B hc z R T f
  simpa only [integral_indicator hS,integral_indicator (hSn _),
    BallKilledLaw.integral_law Q ℱ B hadapt z _ T f hf] using hl
end BCCK.InnerKilledIntegralLimit
