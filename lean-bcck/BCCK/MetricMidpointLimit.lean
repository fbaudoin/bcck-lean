module
public import BCCK.MetricMidpointGrid
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Actual minimizing metric segments from completeness and midpoints -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section

namespace BCCK.MetricMidpointLimit
open MetricMidpointGrid

/-- Index of the last time-grid point weakly below the given time. -/
def index (n : ℕ) (u : unitInterval) : ℕ := ⌊(u:ℝ)*(2:ℝ)^n⌋₊

theorem index_le (n : ℕ) (u : unitInterval) : index n u ≤ 2^n := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_of_le_one_left (by positivity) u.property.2

theorem index_monotone (n : ℕ) : Monotone (index n) := by
  intro u v huv
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right huv (by positivity))

theorem index_refines (n : ℕ) (u : unitInterval) :
    index (n+1) u = 2*index n u ∨ index (n+1) u = 2*index n u+1 := by
  let z : ℝ := (u:ℝ)*(2:ℝ)^n
  have hz : 0 ≤ z := mul_nonneg u.property.1 (by positivity)
  have h0 : (index n u : ℝ) ≤ z := Nat.floor_le hz
  have h1 : z < (index n u : ℝ)+1 := Nat.lt_floor_add_one z
  have he : (u:ℝ)*(2:ℝ)^(n+1) = 2*z := by rw [pow_succ]; dsimp [z]; ring
  have h2 : 2*index n u ≤ index (n+1) u := by
    unfold index
    apply (Nat.le_floor_iff (mul_nonneg u.property.1 (by positivity))).mpr
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have h3 : index (n+1) u < 2*index n u+2 := by
    unfold index
    apply (Nat.floor_lt (mul_nonneg u.property.1 (by positivity))).mpr
    rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change 2*z < 2*(index n u : ℝ)+2
    linarith
  omega

/-- The actual lower dyadic time approximates every point of the unit interval. -/
def dyadic (n : ℕ) (u : unitInterval) : ℝ := (index n u : ℝ)/(2:ℝ)^n

theorem dyadic_tendsto (u : unitInterval) : Tendsto (fun n ↦ dyadic n u) atTop (𝓝 (u:ℝ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h n : dist (dyadic n u) (u:ℝ) ≤ (1/2:ℝ)^n := by
    have hp : 0 < (2:ℝ)^n := by positivity
    have h0 : (index n u : ℝ) ≤ (u:ℝ)*(2:ℝ)^n :=
      Nat.floor_le (mul_nonneg u.property.1 hp.le)
    have h1 : (u:ℝ)*(2:ℝ)^n < (index n u : ℝ)+1 := Nat.lt_floor_add_one _
    have hy : dyadic n u ≤ (u:ℝ) := (div_le_iff₀ hp).mpr h0
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy),neg_sub,dyadic,
      show (1/2:ℝ)^n = ((2:ℝ)^n)⁻¹ by rw [one_div,inv_pow]]
    rw [← one_div,sub_div' hp.ne',div_le_div_iff_of_pos_right hp]
    linarith
  exact squeeze_zero (fun _ ↦ dist_nonneg) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  (M : X → X → X) (hM : IsMidpoint M) (x y : X)

def point (u : unitInterval) (n : ℕ) : X := grid M x y n (index n u)

include hM in
omit [CompleteSpace X] in
theorem point_step (u : unitInterval) (n : ℕ) :
    dist (point M x y u (n+1)) (point M x y u n) ≤ dist x y*(1/2:ℝ)^n := by
  have hi := index_le n u
  rcases index_refines n u with h | h
  · simp only [point,h,grid_even,dist_self]
    positivity
  · have ht : index n u < 2^n := by
      have h' := index_le (n+1) u
      rw [h,pow_succ'] at h'
      omega
    rw [point,point,h,grid_odd,dist_comm,(hM _ _).1,adjacent M hM x y n _ ht,spacing]
    have hpos : 0 < (2:ℝ)^n := by positivity
    rw [one_div,inv_pow,← div_eq_mul_inv]
    linarith [(div_nonneg dist_nonneg hpos.le : 0 ≤ dist x y/(2:ℝ)^n)]

include hM in
omit [CompleteSpace X] in
theorem point_cauchy (u : unitInterval) : CauchySeq (point M x y u) :=
  cauchySeq_of_le_geometric (1/2:ℝ) (dist x y) (by norm_num)
    (fun n ↦ by rw [dist_comm]; exact point_step M hM x y u n)

/-- The metric segment is an actual limit in the complete target space. -/
def limit (u : unitInterval) : X := (cauchySeq_tendsto_of_complete (point_cauchy M hM x y u)).choose

theorem point_tendsto (u : unitInterval) :
    Tendsto (point M x y u) atTop (𝓝 (limit M hM x y u)) :=
  (cauchySeq_tendsto_of_complete (point_cauchy M hM x y u)).choose_spec

theorem limit_zero : limit M hM x y 0 = x := by
  have h := point_tendsto M hM x y 0
  have he (n : ℕ) : point M x y 0 n = x := by simp [point,index,grid_zero]
  rw [show point M x y _ = fun _ ↦ _ from funext he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limit_one : limit M hM x y 1 = y := by
  have h := point_tendsto M hM x y 1
  have he (n : ℕ) : point M x y 1 n = y := by
    change grid M x y n ⌊(1:ℝ)*(2:ℝ)^n⌋₊ = y
    rw [one_mul]
    have hc : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast; rfl
    rw [← hc,Nat.floor_natCast,grid_last]
  rw [show point M x y _ = fun _ ↦ _ from funext he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limit_dist_ordered (s t : unitInterval) (hst : s ≤ t) :
    dist (limit M hM x y s) (limit M hM x y t) = ((t:ℝ)-(s:ℝ))*dist x y := by
  have he (n : ℕ) : dist (point M x y s n) (point M x y t n) =
      (dyadic n t-dyadic n s)*dist x y := by
    rw [point,point,MetricMidpointGrid.dist_eq M hM x y n _ _ (index_monotone n hst) (index_le n t)]
    unfold dyadic spacing
    ring
  have h := (point_tendsto M hM x y s).dist (point_tendsto M hM x y t)
  simp_rw [he] at h
  exact tendsto_nhds_unique h (((dyadic_tendsto t).sub (dyadic_tendsto s)).mul_const _)

/-- The limiting curve realizes every distance along the actual metric segment. -/
theorem limit_dist (s t : unitInterval) :
    dist (limit M hM x y s) (limit M hM x y t) = dist x y*dist s t := by
  rcases le_total s t with h | h
  · rw [limit_dist_ordered M hM x y _ _ h,Subtype.dist_eq,Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ (t:ℝ) from h)),neg_sub,mul_comm]
  · rw [dist_comm,limit_dist_ordered M hM x y _ _ h,Subtype.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ (s:ℝ) from h)),mul_comm]

end BCCK.MetricMidpointLimit
