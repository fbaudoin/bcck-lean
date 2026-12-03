module
public import BCCK.HolderSourceExponents
public import BCCK.Parameters

/-! # Exact Euclidean specializations of the original noise and Hölder parameters -/

@[expose] public section
noncomputable section

namespace BCCK.EuclideanSourceExponents

/-- Among positive integer Euclidean dimensions, the source white endpoint is
admissible exactly in dimension one. -/
theorem white_iff (n : ℕ) (hn : 0 < n) : Parameters.Admissible n 2 0 ↔ n = 1 := by
  rw [Parameters.white_admissible_iff (by exact_mod_cast hn) (by norm_num : (0:ℝ) < 2)]
  constructor
  · intro h
    have hn₂ : n < 2 := by exact_mod_cast h
    omega
  · rintro rfl
    norm_num

/-- The original temporal threshold specializes to the exact Euclidean expression. -/
theorem colored_time (n : ℕ) (α : ℝ) :
    HolderSourceExponents.time α 2 n = (2+4*α-n)/4 := by
  unfold HolderSourceExponents.time
  ring

/-- At the Euclidean wBE exponent one the Dalang range makes the covariance
expression the spatial threshold in the paper. -/
theorem colored_space (n : ℕ) (α : ℝ) (ha : Parameters.Admissible n 2 α) :
    HolderSourceExponents.space α 2 n 1 = (2+4*α-n)/2 := by
  have h := (Parameters.admissible_iff (by norm_num : (0:ℝ) < 2)).mp ha
  unfold HolderSourceExponents.space
  rw [min_eq_right (by linarith [h.2.1])]
  ring

/-- The admissible Euclidean white endpoint has the exact thresholds one quarter
in time and one half in space. -/
theorem white_exponents :
    HolderSourceExponents.time 0 2 1 = 1/4 ∧ HolderSourceExponents.space 0 2 1 1 = 1/2 := by
  constructor <;> norm_num [HolderSourceExponents.time,HolderSourceExponents.space,min_def]

end BCCK.EuclideanSourceExponents
