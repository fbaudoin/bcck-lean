module

public import BCCK.GasketDimensions

@[expose] public section

namespace BCCK.GasketDimensions

/-- The canonical infinite gasket witnesses a walk dimension strictly above two. -/
theorem two_lt_walk : 2 < walk := by
  have h : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  unfold walk
  exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (by simpa using h)

end BCCK.GasketDimensions
