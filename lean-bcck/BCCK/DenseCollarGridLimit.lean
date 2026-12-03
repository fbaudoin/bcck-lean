module

public import BCCK.DyadicCollarGrid
public import BCCK.BallSurvivalGrid
public import BCCK.BallSurvivalPathLimit

/-! # DenseCollarGridLimit

Actual nested finite collar products have genuine finite inner limits. Dense
observations detect every closed-boundary hit, including tangencies at a single
time. Compact-time continuity yields a uniform interior margin on a surviving
path. Collar exhaustion therefore recovers strict survival and the actual
first-exit event. These are pathwise facts, not assumptions on every raw path.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.DenseCollarGridLimit
variable {X : Type*} [MetricSpace X]

def product (G : ℕ → Finset ℝ≥0) (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m n : ℕ) : ℝ≥0∞ :=
  ∏ u ∈ G n, ENNReal.ofReal (BallSurvivalCutoff.value z R m (Y u))

def inner (G : ℕ → Finset ℝ≥0) (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ⨅ n, product G Y z R m n

theorem product_le_one (G : ℕ → Finset ℝ≥0) (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m n : ℕ) :
    product G Y z R m n ≤ 1 := by
  apply Finset.prod_le_one
  intro u _
  exact ENNReal.ofReal_le_one.mpr (BallSurvivalCutoff.le_one z R m _)

theorem inner_le_one (G : ℕ → Finset ℝ≥0) (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m : ℕ) :
    inner G Y z R m ≤ 1 :=
  (iInf_le (product G Y z R m) 0).trans (product_le_one G Y z R m 0)

theorem antitone_product (G : ℕ → Finset ℝ≥0) (hG : Monotone G)
    (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m : ℕ) : Antitone (product G Y z R m) := by
  intro n k hnk
  exact Finset.prod_le_prod_of_subset_of_le_one (hG hnk)
    (fun u _ _ ↦ ENNReal.ofReal_le_one.mpr (BallSurvivalCutoff.le_one z R m _))

theorem tendsto_real_product (G : ℕ → Finset ℝ≥0) (hG : Monotone G)
    (Y : ℝ≥0 → X) (z : X) (R : ℝ) (m : ℕ) :
    Tendsto (fun n ↦ (product G Y z R m n).toReal) atTop (𝓝 (inner G Y z R m).toReal) :=
  (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top (by simp) (inner_le_one G Y z R m))).tendsto
    |>.comp (tendsto_atTop_iInf (antitone_product G hG Y z R m))

/-- Dense actual observations detect every closed-boundary hit, even a tangency at one time. -/
theorem inner_zero_of_hit (G : ℕ → Finset ℝ≥0) (h : ℝ≥0)
    (hdense : ∀ u ≤ h, ∀ U : Set ℝ≥0, IsOpen U → u ∈ U → ∃ n, ∃ v ∈ G n, v ∈ U)
    (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ) (m : ℕ)
    (u : ℝ≥0) (hu : u ≤ h) (hbad : R ≤ dist (Y u) z) : inner G Y z R m = 0 := by
  let U : Set ℝ≥0 := {s | R - 1 / ((m : ℝ) + 1) < dist (Y s) z}
  have hU : IsOpen U := isOpen_lt continuous_const (hY.dist continuous_const)
  have huU : u ∈ U := by
    change R - 1 / ((m : ℝ) + 1) < dist (Y u) z
    exact (sub_lt_self R (by positivity : 0 < 1 / ((m : ℝ) + 1))).trans_le hbad
  obtain ⟨n, v, hv, hvU⟩ := hdense u hu U hU huU
  have hz : product G Y z R m n = 0 := by
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨v, hv, ?_⟩
    rw [BallSurvivalCutoff.eq_zero z R m (Y v) hvU.le]
    simp
  exact le_antisymm ((iInf_le (product G Y z R m) n).trans_eq hz) bot_le

/-- Compact-time continuity supplies ONE collar valid at EVERY time, before any grid is chosen. -/
theorem eventually_uniform_one (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ)
    (h : ℝ≥0) (hi : ∀ u ≤ h, dist (Y u) z < R) :
    ∀ᶠ m : ℕ in atTop, ∀ u ≤ h, BallSurvivalCutoff.value z R m (Y u) = 1 := by
  have : Nonempty (Icc (0 : ℝ≥0) h) := ⟨⟨0, bot_le, bot_le⟩⟩
  have : CompactSpace (Icc (0 : ℝ≥0) h) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun u : Icc (0 : ℝ≥0) h ↦ dist (Y u) z) :=
    (hY.comp continuous_subtype_val).dist continuous_const
  obtain ⟨u, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hg : 0 < R - dist (Y u) z := sub_pos.mpr (hi u u.property.2)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R - dist (Y u) z))
  filter_upwards [eventually_ge_atTop N] with m hm s hs
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hlarge := (div_lt_iff₀ hg).mp hN
  have hsu := hmax (Set.mem_univ (⟨s, bot_le, hs⟩ : Icc (0 : ℝ≥0) h))
  apply BallSurvivalCutoff.eq_one
  have hmpos : 0 ≤ (m : ℝ) + 1 := by positivity
  have hhgap : R - dist (Y u) z ≤ R - dist (Y s) z := sub_le_sub_left hsu R
  nlinarith

/-- Both endpoint and grid collars exhaust strict path survival, not closed-ball occupancy. -/
theorem eventually_survival (G : ℕ → Finset ℝ≥0) (h : ℝ≥0)
    (hupper : ∀ n, ∀ u ∈ G n, u ≤ h)
    (hdense : ∀ u ≤ h, ∀ U : Set ℝ≥0, IsOpen U → u ∈ U → ∃ n, ∃ v ∈ G n, v ∈ U)
    (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      BallSurvivalCutoff.value z R m (Y 0) * (inner G Y z R m).toReal =
        if ∀ u ≤ h, dist (Y u) z < R then 1 else 0 := by
  by_cases hi : ∀ u ≤ h, dist (Y u) z < R
  · filter_upwards [eventually_uniform_one Y hY z R h hi] with m hm
    have hh : inner G Y z R m = 1 := by
      have he : ∀ n, product G Y z R m n = 1 := by
        intro n
        apply Finset.prod_eq_one
        intro s hs
        rw [hm s (hupper n s hs)]
        simp
      simp only [inner, he, iInf_const]
    rw [ite_eq_left hi, hm 0 bot_le, hh, ENNReal.toReal_one, mul_one]
  · obtain ⟨u, hu, hbad⟩ : ∃ u ≤ h, R ≤ dist (Y u) z := by
      push Not at hi
      exact hi
    apply Eventually.of_forall
    intro m
    rw [ite_eq_right hi, inner_zero_of_hit G h hdense Y hY z R m u hu hbad,
      ENNReal.toReal_zero, mul_zero]

/-- The concrete dyadic grid and actual collars recover strict survival of every continuous path. -/
theorem tendsto_dyadic_survival (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ)
    (h : ℝ≥0) (hh : 0 < h) :
    Tendsto (fun m ↦ BallSurvivalCutoff.value z R m (Y 0) *
      (inner (DyadicCollarGrid.grid h) Y z R m).toReal) atTop
      (𝓝 (if ∀ u ≤ h, dist (Y u) z < R then 1 else 0)) :=
  tendsto_const_nhds.congr' (EventuallyEq.symm
    (eventually_survival (DyadicCollarGrid.grid h) h
      (DyadicCollarGrid.le_horizon h) (DyadicCollarGrid.hits_open h hh) Y hY z R))

/-- The recovered event is the genuine original first closed-boundary hitting time. -/
theorem tendsto_dyadic_exit {Ω : Type*} (B : ℝ≥0 → Ω → X) (ω : Ω)
    (hc : Continuous (fun u ↦ B u ω)) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    Tendsto (fun m ↦ BallSurvivalCutoff.value z R m (B 0 ω) *
      (inner (DyadicCollarGrid.grid h) (fun u ↦ B u ω) z R m).toReal) atTop
      (𝓝 (if (h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω then 1 else 0)) := by
  simpa only [BallSurvivalPathLimit.survives_iff B ω hc z R h] using
    tendsto_dyadic_survival (fun u ↦ B u ω) hc z R h hh

end BCCK.DenseCollarGridLimit
