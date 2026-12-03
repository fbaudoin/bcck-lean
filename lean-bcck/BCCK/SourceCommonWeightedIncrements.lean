module
public import BCCK.HeatWeightedSpaceIncrement

/-! # A common coefficient and dilation for the original weighted heat increments -/

@[expose] public section
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000

namespace BCCK.SourceCommonWeightedIncrements

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

include hr hq hc hC hlower hupper in
/-- All preceding dilations in a bounded interval have a common later comparison. -/
private theorem redilate (D : ℝ) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ a,
      1 ≤ a → a ≤ D → ∀ t > 0, ∀ x z, p (a * t) x z ≤ K * p (d * t) x z := by
  let b := c / D ^ q
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hb : 0 < b := div_pos hc (Real.rpow_pos_of_pos hD0 _)
  obtain ⟨A, hA, d, hd, hh⟩ := HeatProfileDilation.exists_comparison
    p r dw q c C hq hc hC hlower b hb
  refine ⟨C * A, mul_pos hC hA, d, hd, ?_⟩
  intro a ha haD t ht x z
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hpower : a ^ (-r) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos one_pos ha (neg_nonpos.mpr hr)
  have hcoef : b ≤ c / a ^ q := by
    exact div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos ha0 q)
      (Real.rpow_le_rpow ha0.le haD hq.le)
  have haexp : (dist x z ^ dw / (a * t)) ^ q = (dist x z ^ dw / t) ^ q / a ^ q := by
    rw [show dist x z ^ dw / (a * t) = (dist x z ^ dw / t) / a by
      rw [mul_comm a t, div_div]]
    exact Real.div_rpow (div_nonneg (Real.rpow_nonneg (show 0 ≤ dist x z from dist_nonneg) dw) ht.le) ha0.le q
  have hexp : Real.exp (-(c * (dist x z ^ dw / (a * t)) ^ q)) ≤
      Real.exp (-(b * (dist x z ^ dw / t) ^ q)) := by
    rw [haexp]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      _ ≤ (c / a ^ q) * (dist x z ^ dw / t) ^ q :=
        mul_le_mul_of_nonneg_right hcoef
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (show 0 ≤ dist x z from dist_nonneg) dw) ht.le) q)
      _ = _ := by ring
  calc
    _ ≤ C * (a*t) ^ (-r) * Real.exp (-(c * (dist x z ^ dw / (a*t)) ^ q)) :=
      hupper (a*t) (mul_pos ha0 ht) x z
    _ ≤ C * t ^ (-r) * Real.exp (-(b * (dist x z ^ dw / t) ^ q)) := by
      rw [Real.mul_rpow ha0.le ht.le]
      apply mul_le_mul _ hexp (Real.exp_pos _).le
        (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
      calc
        _ ≤ C * (1 * t ^ (-r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpower (Real.rpow_nonneg ht.le _)) hC.le
        _ = _ := by rw [one_mul]
    _ ≤ (C*A) * p (d*t) x z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh t ht x z) hC.le

variable (hn : ∀ t > 0, ∀ x z, 0 ≤ p t x z)
include hr hq hc hC hlower hupper hn in
/-- One constant and one dilation satisfy the two clauses of the source weighted increment lemma. -/
private theorem common (κ θ A B : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) (hB : 0 < B)
    (hs : ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ A * dist x y ^ κ * t ^ (-r - κ / dw))
    (htime : ∀ s t, 0 < s → s ≤ t → ∀ x z,
      |p t x z - p s x z| ≤ B * ((t - s) / s) * s ^ (-r)) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧
      (∀ t > 0, ∀ x y z, |p t x z - p t y z| ≤ K *
        (dist x y / t ^ (1 / dw)) ^ (κ * θ) * (p (d * t) x z + p (d * t) y z)) ∧
      (∀ s t, 0 < s → s < t → t ≤ 2*s → ∀ x z, |p t x z - p s x z| ≤ K *
        ((t-s)/s)^θ * (p (d*t) x z + p (d*s) x z)) := by
  obtain ⟨A', hA', dS, hdS, hS⟩ := HeatWeightedSpaceIncrement.bound
    p r dw q c C hq hc hC hn hlower hupper κ A hA hs θ hθ hθ1
  obtain ⟨B', hB', dT, hdT, hT⟩ := HeatWeightedTimeIncrement.bound
    p r dw q c C hr hq hc hC hn hlower hupper B hB htime θ hθ hθ1
  obtain ⟨F, hF, d, hd, hred⟩ := redilate p r dw q c C hr hq hc hC hlower hupper
    (max dS dT) (hdS.trans (le_max_left _ _))
  let K := max A' B' * F
  have hmax : 0 < max A' B' := hA'.trans_le (le_max_left _ _)
  refine ⟨K, mul_pos hmax hF, d, hd, ?_, ?_⟩
  · intro t ht x y z
    have hpow : 0 ≤ (dist x y / t ^ (1 / dw)) ^ (κ * θ) := by positivity
    have hredS := add_le_add (hred dS hdS (le_max_left _ _) t ht x z)
      (hred dS hdS (le_max_left _ _) t ht y z)
    rw [← mul_add] at hredS
    have hp : 0 ≤ p (d*t) x z + p (d*t) y z :=
      add_nonneg (hn _ (mul_pos (zero_lt_one.trans_le hd) ht) _ _)
        (hn _ (mul_pos (zero_lt_one.trans_le hd) ht) _ _)
    refine (hS t ht x y z).trans <| (mul_le_mul_of_nonneg_left hredS
      (mul_nonneg hA'.le hpow)).trans ?_
    dsimp only [K]
    calc
      _ = A' * (F * (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
          (p (d*t) x z + p (d*t) y z)) := by ring
      _ ≤ max A' B' * (F * (dist x y / t ^ (1 / dw)) ^ (κ * θ) *
          (p (d*t) x z + p (d*t) y z)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (mul_nonneg hF.le hpow) hp)
      _ = _ := by ring
  · intro s t hs0 hst hts x z
    have ht : 0 < t := hs0.trans hst
    have hpow : 0 ≤ ((t-s)/s)^θ := Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hst.le) hs0.le) _
    have hredT := add_le_add (hred dT hdT (le_max_right _ _) t ht x z)
      (hred dT hdT (le_max_right _ _) s hs0 x z)
    rw [← mul_add] at hredT
    have hp : 0 ≤ p (d*t) x z + p (d*s) x z :=
      add_nonneg (hn _ (mul_pos (zero_lt_one.trans_le hd) ht) _ _)
        (hn _ (mul_pos (zero_lt_one.trans_le hd) hs0) _ _)
    refine (hT s t hs0 hst.le hts x z).trans <| (mul_le_mul_of_nonneg_left hredT
      (mul_nonneg hB'.le hpow)).trans ?_
    dsimp only [K]
    calc
      _ = B' * (F * ((t-s)/s)^θ * (p (d*t) x z + p (d*s) x z)) := by ring
      _ ≤ max A' B' * (F * ((t-s)/s)^θ * (p (d*t) x z + p (d*s) x z)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (mul_nonneg hF.le hpow) hp)
      _ = _ := by ring

include hr hq hc hC hlower hupper in
/-- The common weighted increments under the original kernel and specified wBE data. -/
theorem bound [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (k : SourceHeatKernelProperties.Properties μ p)
    (s : SourceHeatKernelProperties.SemigroupData μ p)
    (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℝ, 1 ≤ d ∧
      (∀ t > 0, ∀ x y z, |p t x z - p t y z| ≤ K *
        (dist x y / t ^ (1 / dw)) ^ (κ * θ) * (p (d * t) x z + p (d * t) y z)) ∧
      (∀ a b, 0 < a → a < b → b ≤ 2 * a → ∀ x z, |p b x z - p a x z| ≤ K *
        ((b - a) / a) ^ θ * (p (d * b) x z + p (d * a) x z)) := by
  have hu : ∀ t > 0, ∀ x z, p t x z ≤ C * t ^ (-r) := by
    intro t ht x z
    apply (hupper t ht x z).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le
        (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg
          (show 0 ≤ dist x z from dist_nonneg) dw) ht.le) q))))
      (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
  obtain ⟨B, hB, htime⟩ := SourceHeatKernelTimeIncrement.uniform_bound μ p k r C hu s hr
  exact common p r dw q c C hr hq hc hC hlower hupper k.nonneg κ θ
    (HeatSpatialSmoothing.coefficient κ dw r W C) B hθ hθ1
    (HeatSpatialSmoothing.coefficient_pos κ dw r W C hW hC) hB
    (HeatSpatialSmoothing.kernel_bound μ p k.nonneg k.measurable k.chapman r C hC.le hu
      κ dw W hW.le hw) htime

end BCCK.SourceCommonWeightedIncrements
