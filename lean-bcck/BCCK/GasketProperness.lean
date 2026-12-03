module
public import BCCK.GasketBarycentric
public import BCCK.GasketIntrinsicBorel
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Properness of the actual one-sided gasket in its two metrics -/

@[expose] public section
open Set
noncomputable section

namespace BCCK.GasketProperness
open GasketCompactSet GasketDilationSpace

/-- The genuine compact copy of the original gasket at level \(n\). -/
def copy (n : ℕ) : Set Plane :=
  (fun x : Plane ↦ ((2:ℝ)^n) • x) '' (compact : Set Plane)

theorem isCompact_copy (n : ℕ) : IsCompact (copy n) :=
  compact.isCompact.image (show Continuous (fun x : Plane ↦ ((2:ℝ)^n) • x) from
    (continuous_id : Continuous (fun x : Plane ↦ x)).const_smul ((2:ℝ)^n))

theorem copy_subset_carrier (n : ℕ) : copy n ⊆ carrier :=
  subset_iUnion (fun m ↦ copy m) n

theorem copy_monotone : Monotone copy := by
  apply monotone_nat_of_le_succ
  intro n
  rintro x ⟨y,hy,rfl⟩
  refine ⟨(1/2:ℝ) • y,half_mem_compact hy,?_⟩
  change ((2:ℝ)^(n+1)) • ((1/2:ℝ) • y) = ((2:ℝ)^n) • y
  rw [← mul_smul, pow_succ]
  congr 1
  ring

private theorem near_origin {y : Plane} (hy : y ∈ (compact : Set Plane)) (h : ‖y‖ < 1/4) :
    ∃ z ∈ (compact : Set Plane), (1/2:ℝ) • z = y := by
  have hd := GasketBarycentric.weight_diff 0 y (vertex 0)
  have hzero : vertex 0 = 0 := by simp [vertex]
  rw [GasketBarycentric.weight_vertex, ite_eq_left rfl, hzero, dist_zero_right, abs_sub_comm] at hd
  have hb := le_abs_self (1-GasketBarycentric.weight 0 y)
  have hw : 1-(1/2:ℝ)^1 < GasketBarycentric.weight 0 (⟨y,hy⟩ : GasketAddresses.Compact).val := by
    simp only [pow_one]
    linarith
  obtain ⟨z,hz⟩ := GasketBarycentric.near_vertex 0 1 ⟨y,hy⟩ hw
  rw [Function.iterate_one, map_zero] at hz
  exact ⟨z.val,z.property,hz⟩

/-- A point close enough to the origin in a successor copy already belongs
to its predecessor. The outer first-level cells are excluded by the
barycentric weight of the origin vertex. -/
theorem copy_succ_near {x : Plane} {n : ℕ} (hx : x ∈ copy (n+1))
    (h : ‖x‖ < (2:ℝ)^n/2) : x ∈ copy n := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hp : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  change ‖((2:ℝ)^(n+1)) • y‖ < (2:ℝ)^n/2 at h
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _),pow_succ] at h
  have hy' : ‖y‖ < 1/4 := by
    by_contra! h'
    have hm := mul_le_mul_of_nonneg_left h' (mul_nonneg hp.le (by norm_num : (0:ℝ) ≤ 2))
    linarith
  obtain ⟨z,hz,hzy⟩ := near_origin hy hy'
  refine ⟨z,hz,?_⟩
  change ((2:ℝ)^n) • z = ((2:ℝ)^(n+1)) • y
  rw [← hzy, ← mul_smul,pow_succ]
  congr 1
  ring

/-- The carrier stabilizes exactly on the displayed Euclidean ball. -/
theorem carrier_inter_ball (n : ℕ) :
    carrier ∩ Metric.ball (0:Plane) ((2:ℝ)^n/2) =
      copy n ∩ Metric.ball (0:Plane) ((2:ℝ)^n/2) := by
  apply Subset.antisymm
  · rintro x ⟨hx,hball⟩
    have hb : ‖x‖ < (2:ℝ)^n/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hball
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    change x ∈ copy m at hm
    refine ⟨?_,hball⟩
    induction m with
    | zero => exact copy_monotone (Nat.zero_le n) hm
    | succ m ih =>
        by_cases hmn : m+1 ≤ n
        · exact copy_monotone hmn hm
        · have hnm : n ≤ m := by omega
          have hs : (2:ℝ)^n ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hnm
          exact ih (copy_succ_near hm (hb.trans_le (div_le_div_of_nonneg_right hs (by norm_num))))
  · exact inter_subset_inter (copy_subset_carrier n) (Subset.refl _)

/-- The literal one-sided union is Euclidean closed because it stabilizes on
a neighborhood of every ambient point. -/
theorem carrier_closed : IsClosed carrier := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*‖x‖) (show (1:ℝ) < 2 by norm_num)
  have hb : x ∈ Metric.ball (0:Plane) ((2:ℝ)^n/2) := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have h := Metric.isOpen_ball.closure_inter ⟨hx,hb⟩
  rw [carrier_inter_ball] at h
  have hc := closure_minimal (inter_subset_left : copy n ∩ Metric.ball (0:Plane) ((2:ℝ)^n/2) ⊆ copy n)
    (isCompact_copy n).isClosed h
  exact copy_subset_carrier n hc

/-- The inherited Euclidean metric on the actual carrier is proper. -/
theorem euclidean_proper : ProperSpace Space := ProperSpace.of_isClosed carrier_closed

local notation "I" => GasketIntrinsicMetric.metric
local notation "E" => (inferInstance : MetricSpace Space)
local notation "IT" => (@UniformSpace.toTopologicalSpace Space (@PseudoMetricSpace.toUniformSpace Space (@MetricSpace.toPseudoMetricSpace Space I)))
local notation "ET" => (@UniformSpace.toTopologicalSpace Space (@PseudoMetricSpace.toUniformSpace Space (@MetricSpace.toPseudoMetricSpace Space E)))

/-- The explicitly named shortest-path metric is proper. Its closed balls
are Euclidean closed by the proved topology agreement and Euclidean bounded
by the exact distance lower comparison. -/
theorem intrinsic_proper : @ProperSpace Space (I).toPseudoMetricSpace := by
  refine @ProperSpace.mk Space (I).toPseudoMetricSpace ?_
  intro x r
  let s := @Metric.closedBall Space (I).toPseudoMetricSpace x r
  have hclosed : @IsClosed Space IT s :=
    @Metric.isClosed_closedBall Space (I).toPseudoMetricSpace x r
  rw [GasketIntrinsicBorel.topology_eq] at hclosed
  have hcompact : @IsCompact Space ET s :=
    (@isCompact_closedBall Space (E).toPseudoMetricSpace euclidean_proper x r).of_isClosed_subset
      hclosed (fun y hy ↦
      (GasketIntrinsicMetric.euclidean_le y x).trans hy)
  change @IsCompact Space IT s
  rwa [GasketIntrinsicBorel.topology_eq]

/-- The same genuine shortest-path metric is complete. -/
theorem intrinsic_complete :
    @CompleteSpace Space (I).toPseudoMetricSpace.toUniformSpace :=
  @complete_of_proper Space (I).toPseudoMetricSpace intrinsic_proper

end BCCK.GasketProperness
