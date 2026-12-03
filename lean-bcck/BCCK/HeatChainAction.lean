module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The exact finite-chain action for sub-Gaussian heat kernels -/
@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace BCCK.HeatChainAction

/-- The literal stretched-exponential heat action separates at the conjugate order. -/
theorem action_eq (d r dw : ℝ) (hd : 0 ≤ d) (hr : 0 < r) (hw : 1 < dw) :
    (d^dw/r)^(1/(dw-1)) = (d/r^(1/dw))^(dw/(dw-1)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hd _) hr.le,
    Real.div_rpow hd (Real.rpow_nonneg hr.le _),← Real.rpow_mul hd,← Real.rpow_mul hr.le]
  have hdw : dw ≠ 0 := (zero_lt_one.trans hw).ne'
  have he₁ : dw*(1/(dw-1)) = dw/(dw-1) := by ring
  have he₂ : (1/dw)*(dw/(dw-1)) = 1/(dw-1) := by
    field_simp [hdw,sub_ne_zero.mpr hw.ne']
  rw [he₁,he₂]

/-- Finite Hölder bounds the original sum of segment distances by the action and total time. -/
theorem length_le {ι : Type*} (s : Finset ι) (d r : ι → ℝ) (dw : ℝ) (hw : 1 < dw)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hr : ∀ i ∈ s, 0 < r i) :
    ∑ i ∈ s, d i ≤
      (∑ i ∈ s, (d i^dw/r i)^(1/(dw-1)))^((dw-1)/dw) *
        (∑ i ∈ s, r i)^(1/dw) := by
  have hdw := zero_lt_one.trans hw
  have hc : (dw/(dw-1)).HolderConjugate dw :=
    ((Real.holderConjugate_iff_eq_conjExponent hw).mpr rfl).symm
  have h := Real.inner_le_Lp_mul_Lq s (fun i ↦ d i/r i^(1/dw))
    (fun i ↦ r i^(1/dw)) hc
  have hleft : (∑ i ∈ s, (d i/r i^(1/dw))*r i^(1/dw)) = ∑ i ∈ s, d i := by
    apply sum_congr rfl
    intro i hi
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hr i hi) _).ne'
  have hright : (∑ i ∈ s, |d i/r i^(1/dw)|^(dw/(dw-1))) =
      ∑ i ∈ s,(d i^dw/r i)^(1/(dw-1)) := by
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (div_nonneg (hd i hi) (Real.rpow_nonneg (hr i hi).le _)),
      action_eq _ _ dw (hd i hi) (hr i hi) hw]
  have htime : (∑ i ∈ s, |r i^(1/dw)|^dw) = ∑ i ∈ s, r i := by
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (Real.rpow_nonneg (hr i hi).le _),← Real.rpow_mul (hr i hi).le,
      one_div_mul_cancel hdw.ne',Real.rpow_one]
  have hex : 1/(dw/(dw-1)) = (dw-1)/dw := by field_simp [hdw.ne',sub_ne_zero.mpr hw.ne']
  rw [hleft,hright,htime,hex] at h
  exact h

/-- The action of an actual metric chain dominates the source endpoint action. -/
theorem endpoint_le {X : Type*} [MetricSpace X] (z : ℕ → X) (n : ℕ) (r : ℕ → ℝ)
    (dw : ℝ) (hw : 1 < dw) (hr : ∀ i < n, 0 < r i) (ht : 0 < ∑ i ∈ range n, r i) :
    (dist (z 0) (z n)^dw/(∑ i ∈ range n, r i))^(1/(dw-1)) ≤
      ∑ i ∈ range n, (dist (z i) (z (i+1))^dw/r i)^(1/(dw-1)) := by
  let A := ∑ i ∈ range n, (dist (z i) (z (i+1))^dw/r i)^(1/(dw-1))
  let t := ∑ i ∈ range n, r i
  let K := t^(1/dw)
  have hk : 0 < K := Real.rpow_pos_of_pos ht _
  have ha : 0 ≤ A := sum_nonneg (fun i hi ↦
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) (hr i (mem_range.mp hi)).le) _)
  have hlen : dist (z 0) (z n) ≤ A^((dw-1)/dw)*K := (dist_le_range_sum_dist z n).trans
    (length_le (range n) (fun i ↦ dist (z i) (z (i+1))) r dw hw (fun _ _ ↦ dist_nonneg)
      (fun i hi ↦ hr i (mem_range.mp hi)))
  rw [action_eq _ _ dw dist_nonneg ht hw]
  have hb : dist (z 0) (z n)/K ≤ A^((dw-1)/dw) := (div_le_iff₀ hk).mpr hlen
  refine (Real.rpow_le_rpow (div_nonneg dist_nonneg hk.le) hb
    (div_nonneg (zero_lt_one.trans hw).le (sub_nonneg.mpr hw.le))).trans_eq ?_
  rw [← Real.rpow_mul ha,show (dw-1)/dw*(dw/(dw-1)) = 1 by
    field_simp [(zero_lt_one.trans hw).ne',sub_ne_zero.mpr hw.ne'],Real.rpow_one]

end BCCK.HeatChainAction
