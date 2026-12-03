module

public import BCCK.DensePositiveTimeGrid
public import BCCK.BallSurvivalCutoff
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Actual finite-grid products and their genuine inner survival limit

Products retain values in [0,1] and decrease on the constructed nested positive
time grids. Their actual infimum is the proved pointwise limit. Every continuous
path which reaches the closed boundary has zero inner limit, INCLUDING paths
which merely touch that boundary; no boundary-event nullity is assumed.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalGrid
variable {X : Type*} [MetricSpace X]

/-- The ACTUAL nonnegative finite product on the constructed dense positive-time grid. -/
def product (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m n : ℕ) : ℝ≥0∞ :=
  ∏ u ∈ DensePositiveTimeGrid.grid h hh n, ENNReal.ofReal (BallSurvivalCutoff.value z R m (Y u))

/-- Actual inner limit, retaining monotone convergence before any real conversion. -/
def inner (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m : ℕ) : ℝ≥0∞ :=
  ⨅ n, product Y z R h hh m n

/-- The finite extended product is exactly the literal finite real product after conversion. -/
theorem product_toReal (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m n : ℕ) :
    (product Y z R h hh m n).toReal =
      ∏ u ∈ DensePositiveTimeGrid.grid h hh n, BallSurvivalCutoff.value z R m (Y u) := by
  simp only [product, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (BallSurvivalCutoff.nonneg z R m _)]

/-- All actual finite products are bounded by one. -/
theorem product_le_one (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m n : ℕ) :
    product Y z R h hh m n ≤ 1 := by
  apply Finset.prod_le_one
  intro u _hu
  exact ENNReal.ofReal_le_one.mpr (BallSurvivalCutoff.le_one z R m _)

/-- Refining the ACTUAL grid decreases the finite product. -/
theorem antitone_product (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m : ℕ) :
    Antitone (product Y z R h hh m) := by
  intro n k hnk
  exact Finset.prod_le_prod_of_subset_of_le_one (DensePositiveTimeGrid.monotone h hh hnk)
    (fun u _hu _hne ↦ ENNReal.ofReal_le_one.mpr (BallSurvivalCutoff.le_one z R m _))

/-- The actual inner limit is finite, before any toReal use. -/
theorem inner_le_one (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m : ℕ) :
    inner Y z R h hh m ≤ 1 :=
  (iInf_le (product Y z R h hh m) 0).trans (product_le_one Y z R h hh m 0)

/-- Original finite products converge to their actual extended infimum. -/
theorem tendsto_product (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (m : ℕ) :
    Tendsto (product Y z R h hh m) atTop (𝓝 (inner Y z R h hh m)) :=
  tendsto_atTop_iInf (antitone_product Y z R h hh m)

/-- The literal REAL grid products converge to the finite actual inner error-free limit. -/
theorem tendsto_real_product (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0)
    (hh : 0 < h) (m : ℕ) :
    Tendsto (fun n ↦ (product Y z R h hh m n).toReal) atTop
      (𝓝 (inner Y z R h hh m).toReal) :=
  (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top (by simp) (inner_le_one Y z R h hh m))).tendsto
    |>.comp (tendsto_product Y z R h hh m)

/-- Every closed-boundary hit makes the actual inner product zero, without a null-event premise. -/
theorem inner_zero_of_hit (Y : ℝ≥0 → X) (hY : Continuous Y) (z : X) (R : ℝ)
    (h : ℝ≥0) (hh : 0 < h) (m : ℕ) (u : ℝ≥0) (hu : u ≤ h) (hbad : R ≤ dist (Y u) z) :
    inner Y z R h hh m = 0 := by
  have hcoef : 0 < (m : ℝ) + 1 := by positivity
  let U : Set ℝ≥0 := {s | R - 1 / ((m : ℝ) + 1) < dist (Y s) z}
  have hU : IsOpen U := isOpen_lt continuous_const (hY.dist continuous_const)
  have huU : u ∈ U := by dsimp [U]; have := one_div_pos.mpr hcoef; linarith
  obtain ⟨k, hk⟩ := DensePositiveTimeGrid.hits_open h hh u hu U hU huU
  have hz : BallSurvivalCutoff.value z R m (Y (DensePositiveTimeGrid.sequence h hh k)) = 0 :=
    BallSurvivalCutoff.eq_zero z R m _ hk.le
  have he : ∀ᶠ n : ℕ in atTop, product Y z R h hh m n = 0 := by
    filter_upwards [DensePositiveTimeGrid.eventually_mem h hh k] with n hn
    apply Finset.prod_eq_zero_iff.mpr
    exact ⟨_, hn, by rw [hz]; simp⟩
  obtain ⟨n, hn⟩ := he.exists
  exact le_antisymm ((iInf_le (product Y z R h hh m) n).trans_eq hn) bot_le

/-- Larger collar slopes increase the actual inner limit. -/
theorem monotone_inner (Y : ℝ≥0 → X) (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    Monotone (inner Y z R h hh) := by
  intro m k hmk
  apply iInf_mono
  intro n
  apply Finset.prod_le_prod
  intro u _hu
  exact ENNReal.ofReal_le_ofReal (BallSurvivalCutoff.monotone z R (Y u) hmk)

end BCCK.BallSurvivalGrid
