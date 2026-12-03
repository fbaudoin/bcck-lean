module
public import BCCK.GasketGeodesic

/-! # Equal partitions of the original intrinsic gasket geodesics -/

@[expose] public section
open Set
open scoped unitInterval BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketGeodesicPartition
open GasketDilationSpace GasketIntrinsicMetric GasketGeodesic

/-- The equal-time partition parameter, kept at one after the final index. -/
def parameter (n i : ℕ) (hn : 0 < n) : unitInterval :=
  ⟨(min i n : ℕ) / (n:ℝ), div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast min_le_right i n)⟩

/-- The partition follows the actual isometric geodesic in the intrinsic metric. -/
def chain (x y : Space) (n : ℕ) (hn : 0 < n) (i : ℕ) : Space :=
  curve x y (parameter n i hn)

theorem chain_zero (x y : Space) (n : ℕ) (hn : 0 < n) :
    chain x y n hn 0 = x := by
  have he : parameter n 0 hn = 0 := by
    apply Subtype.ext
    simp [parameter]
  rw [chain,he,curve_source]

theorem chain_last (x y : Space) (n : ℕ) (hn : 0 < n) :
    chain x y n hn n = y := by
  have he : parameter n n hn = 1 := by
    apply Subtype.ext
    change (min n n:ℕ) / (n:ℝ) = 1
    rw [min_self,div_self (by positivity : (n:ℝ) ≠ 0)]
  rw [chain,he,curve_target]

/-- Each adjacent pair has exactly the same intrinsic separation. -/
theorem chain_step (x y : Space) (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i < n) :
    distance (chain x y n hn i) (chain x y n hn (i+1)) = distance x y / (n:ℝ) := by
  rw [chain,chain,curve_dist]
  change distance x y * dist ((parameter n i hn):ℝ) ((parameter n (i+1) hn):ℝ) = _
  have h1 : ((parameter n i hn):ℝ) = (i:ℝ)/(n:ℝ) := by
    change (min i n:ℕ) / (n:ℝ) = _
    rw [min_eq_left hi.le]
  have h2 : ((parameter n (i+1) hn):ℝ) = ((i+1:ℕ):ℝ)/(n:ℝ) := by
    change (min (i+1) n:ℕ) / (n:ℝ) = _
    rw [min_eq_left (Nat.succ_le_of_lt hi)]
  rw [h1,h2,Real.dist_eq, ← sub_div, Nat.cast_add,Nat.cast_one,
    show (i:ℝ)-((i:ℝ)+1) = -1 by ring, neg_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/n),mul_one_div]

end BCCK.GasketGeodesicPartition
