module

public import BCCK.BallSurvivalGrid
public import BCCK.ContinuousBallExitTime

/-! # Genuine strict-survival limit of original continuous-path cutoffs

Compact-time continuity gives one UNIFORM positive margin on every surviving
path. Increasing collar slopes therefore eventually make every finite-grid
factor exactly one. Boundary-touching paths have zero inner limit. The two
actual pointwise limits recover strict survival AND return to the open core.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalPathLimit
variable {X : Type*} [MetricSpace X]

/-- A genuinely surviving compact-time path eventually has inner cutoff limit EXACTLY one. -/
theorem eventually_inner_one (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ)
    (h : ℝ≥0) (hh : 0 < h) (hinside : ∀ u ≤ h, dist (Y u) z < R) :
    ∀ᶠ m : ℕ in atTop, BallSurvivalGrid.inner Y z R h hh m = 1 := by
  have : Nonempty (Icc (0 : ℝ≥0) h) := ⟨⟨0, bot_le, bot_le⟩⟩
  have : CompactSpace (Icc (0 : ℝ≥0) h) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun u : Icc (0 : ℝ≥0) h ↦ dist (Y u) z) :=
    (hY.comp continuous_subtype_val).dist continuous_const
  obtain ⟨u, _hu, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hg : 0 < R - dist (Y u) z := sub_pos.mpr (hinside u u.property.2)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R - dist (Y u) z))
  filter_upwards [eventually_ge_atTop N] with m hm
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hlarge := (div_lt_iff₀ hg).mp hN
  have hone (n : ℕ) : BallSurvivalGrid.product Y z R h hh m n = 1 := by
    apply Finset.prod_eq_one
    intro s hs
    have hsT := DensePositiveTimeGrid.le_horizon h hh n s hs
    have hsu := hmax (Set.mem_univ (⟨s, bot_le, hsT⟩ : Icc (0 : ℝ≥0) h))
    have he := BallSurvivalCutoff.eq_one z R m (Y s) (by
      have hmpos : 0 ≤ (m : ℝ) + 1 := by positivity
      have hhgap : R - dist (Y u) z ≤ R - dist (Y s) z := by simpa using sub_le_sub_left hsu R
      nlinarith)
    rw [he]
    simp
  simp only [BallSurvivalGrid.inner, hone, iInf_const]

/-- The actual inner-grid limit, followed by the continuous open-core cutoff. -/
def value (Y : ℝ≥0 → X) (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h) (m : ℕ) : ℝ :=
  (BallSurvivalGrid.inner Y z R h hh m).toReal * BallSurvivalCutoff.value z ρ m (Y h)

/-- The outer cutoff eventually IS the exact survival/return bit of each continuous path. -/
theorem eventually_eq (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R ρ : ℝ)
    (h : ℝ≥0) (hh : 0 < h) :
    ∀ᶠ m : ℕ in atTop, value Y z R ρ h hh m =
      if (∀ u ≤ h, dist (Y u) z < R) ∧ dist (Y h) z < ρ then 1 else 0 := by
  by_cases hi : ∀ u ≤ h, dist (Y u) z < R
  · by_cases he : dist (Y h) z < ρ
    · filter_upwards [eventually_inner_one Y hY z R h hh hi,
        BallSurvivalCutoff.eventually_one z ρ (Y h) he] with m hm hmc
      rw [ite_eq_left (And.intro hi he)]
      simp only [value, hm, ENNReal.toReal_one, hmc, one_mul]
    · have hbad : ρ ≤ dist (Y h) z := le_of_not_gt he
      apply Eventually.of_forall
      intro m
      have hz := BallSurvivalCutoff.eq_zero z ρ m (Y h) (by
        have hs : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith)
      rw [ite_eq_right (not_and.mpr (fun _ ↦ he))]
      simp only [value, hz, mul_zero]
  · push Not at hi
    obtain ⟨u, hu, hbad⟩ := hi
    apply Eventually.of_forall
    intro m
    have hz := BallSurvivalGrid.inner_zero_of_hit Y hY z R h hh m u hu hbad
    have hnot : ¬∀ s ≤ h, dist (Y s) z < R := by intro hs; exact (hs u hu).not_ge hbad
    rw [ite_eq_right (not_and.mpr (fun hs ↦ False.elim (hnot hs)))]
    simp only [value, hz, ENNReal.toReal_zero, zero_mul]

/-- The actual outer limit is strict open-ball survival AND return, including boundary cases. -/
theorem tendsto_value (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R ρ : ℝ)
    (h : ℝ≥0) (hh : 0 < h) :
    Tendsto (value Y z R ρ h hh) atTop
      (𝓝 (if (∀ u ≤ h, dist (Y u) z < R) ∧ dist (Y h) z < ρ then 1 else 0)) :=
  tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (eventually_eq Y hY z R ρ h hh))

/-- Exit after the horizon is exactly strict occupancy on the WHOLE compact interval. -/
theorem survives_iff {Ω : Type*} (B : ℝ≥0 → Ω → X) (ω : Ω)
    (hc : Continuous (fun u ↦ B u ω)) (z : X) (R : ℝ) (h : ℝ≥0) :
    (h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ↔
      ∀ u ≤ h, dist (B u ω) z < R := by
  rw [← not_le, ContinuousBallExitTime.firstHit_le_iff B z R ω h hc]
  push Not
  rfl

/-- Literal original first-exit and original endpoint events are recovered path by path. -/
theorem tendsto_actual_path {Ω : Type*} (B : ℝ≥0 → Ω → X) (ω : Ω)
    (hc : Continuous (fun u ↦ B u ω)) (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    Tendsto (value (fun u ↦ B u ω) z R ρ h hh) atTop
      (𝓝 (if (h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
        dist (B h ω) z < ρ then 1 else 0)) := by
  simpa only [survives_iff B ω hc z R h] using tendsto_value (fun u ↦ B u ω) hc z R ρ h hh

end BCCK.BallSurvivalPathLimit
