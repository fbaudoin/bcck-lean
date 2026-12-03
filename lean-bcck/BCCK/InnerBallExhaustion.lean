module
public import BCCK.BallSurvivalPathLimit
public import BCCK.BallKilledLaw

/-! # Actual inner-ball exhaustion of original continuous-path survival

The concrete radii R-1/(n+1) increase strictly below R and tend to R. Original
first hits are radius-monotone for EVERY path. A continuous path surviving to a
fixed nonnegative horizon has a strict compact-time radial margin, so it survives
in every sufficiently late inner ball. This includes horizon zero.

The ORIGINAL completed survival event is consequently the increasing union of
those ORIGINAL inner events almost everywhere under the SAME original law.
Continuity is only assumed almost everywhere for this law statement; exceptional
paths are not replaced and original completeness is not assumed. Killed-law and
operator convergence are separate next steps, not premises of this theorem.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.InnerBallExhaustion

def radius (R : ℝ) (n : ℕ) : ℝ := R-1/((n : ℝ)+1)

theorem radius_lt (R : ℝ) (n : ℕ) : radius R n < R := by
  dsimp only [radius]
  have : 0 < 1/((n : ℝ)+1) := by positivity
  linarith

theorem radius_mono (R : ℝ) : Monotone (radius R) := by
  intro i j hij
  dsimp only [radius]
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

theorem eventually_lt_radius (R a : ℝ) (ha : a < R) :
    ∀ᶠ n : ℕ in atTop, a < radius R n := by
  have hg : 0 < R-a := sub_pos.mpr ha
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(R-a))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNm : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 1/((n : ℝ)+1) < R-a :=
    (one_div_lt (by positivity) hg).mpr (hN.trans_le (by linarith))
  dsimp only [radius]
  linarith

theorem radius_tendsto (R : ℝ) : Tendsto (radius R) atTop (𝓝 R) :=
  tendsto_order.mpr ⟨fun a ha ↦ eventually_lt_radius R a ha,
    fun _b hb ↦ Eventually.of_forall (fun n ↦ (radius_lt R n).trans hb)⟩

variable {X Ω : Type*} [MetricSpace X] (B : ℝ≥0 → Ω → X)

/-- Actual first exits are monotone for EVERY path, including discontinuous exceptional paths. -/
theorem firstHit_mono (z : X) (R S : ℝ) (hRS : R ≤ S) (ω : Ω) :
    ContinuousBallExitTime.firstHit B z R ω ≤ ContinuousBallExitTime.firstHit B z S ω := by
  have hs : ContinuousBallExitTime.hitSet B z S ω ⊆ ContinuousBallExitTime.hitSet B z R ω :=
    fun _ ht ↦ hRS.trans ht
  by_cases hS : (ContinuousBallExitTime.hitSet B z S ω).Nonempty
  · have hR := hS.mono hs
    rw [ContinuousBallExitTime.firstHit,ContinuousBallExitTime.firstHit,
      ite_eq_left hR,ite_eq_left hS,WithTop.coe_le_coe]
    apply le_csInf hS
    intro t ht
    exact csInf_le ⟨0,fun _ _ ↦ bot_le⟩ (hs ht)
  · simp only [ContinuousBallExitTime.firstHit,ite_eq_right hS,le_top]

/-- Compact-time continuity provides one strict inner radius for the WHOLE path segment. -/
theorem eventually_inner (ω : Ω) (hc : Continuous (fun u ↦ B u ω))
    (z : X) (R : ℝ) (T : ℝ≥0)
    (houter : (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω) :
    ∀ᶠ n : ℕ in atTop,
      (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z (radius R n) ω := by
  have hi := (BallSurvivalPathLimit.survives_iff B ω hc z R T).mp houter
  have : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0,bot_le,bot_le⟩⟩
  have : CompactSpace (Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun u : Icc (0 : ℝ≥0) T ↦ dist (B u ω) z) :=
    (hc.comp continuous_subtype_val).dist continuous_const
  obtain ⟨v,_hv,hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  filter_upwards [eventually_lt_radius R (dist (B v ω) z) (hi v v.property.2)] with n hn
  apply (BallSurvivalPathLimit.survives_iff B ω hc z (radius R n) T).mpr
  intro u hu
  exact (hmax (Set.mem_univ (⟨u,bot_le,hu⟩ : Icc (0 : ℝ≥0) T))).trans_lt hn

theorem survives_iff_exists (ω : Ω) (hc : Continuous (fun u ↦ B u ω))
    (z : X) (R : ℝ) (T : ℝ≥0) :
    (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ↔
      ∃ n : ℕ, (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z (radius R n) ω := by
  constructor
  · intro h
    exact (eventually_inner B ω hc z R T h).exists
  · rintro ⟨n,hn⟩
    exact hn.trans_le (firstHit_mono B z _ _ (radius_lt R n).le ω)

variable [MeasurableSpace Ω]

/-- The ORIGINAL completed survival events form an increasing sequence, with no bad-path change. -/
theorem monotone_survives (Q : Measure Ω) (z : X) (R : ℝ) (T : ℝ≥0) :
    Monotone (fun n ↦ BallKilledLaw.survives Q B z (radius R n) T) := by
  intro i j hij ω hω
  exact hω.trans_le (firstHit_mono B z _ _ (radius_mono R hij)
    (PAM.ProbabilityCompletion.forget Q ω))

/-- The true original survival event is the union of the true inner events modulo the SAME law. -/
theorem survives_iUnion_ae (Q : Measure Ω)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)) (z : X) (R : ℝ) (T : ℝ≥0) :
    BallKilledLaw.survives Q B z R T =ᵐ[Q.completion]
      ⋃ n : ℕ, BallKilledLaw.survives Q B z (radius R n) T := by
  have hcc : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun u : ℝ≥0 ↦ B u (PAM.ProbabilityCompletion.forget Q ω)) := by
    change ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)
    exact hc
  filter_upwards [hcc] with ω hω
  apply propext
  simpa only [BallKilledLaw.survives,mem_ofPred_eq,mem_iUnion] using
    survives_iff_exists B (PAM.ProbabilityCompletion.forget Q ω) hω z R T

end BCCK.InnerBallExhaustion
