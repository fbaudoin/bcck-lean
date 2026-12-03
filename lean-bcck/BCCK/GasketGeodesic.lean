module
public import BCCK.GasketMidpoint
public import BCCK.MetricMidpointLimit
public import BCCK.GasketDimensions

/-! # Actual minimizing geodesics and unbounded spatial geometry -/

@[expose] public section
open Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option quotPrecheck false

namespace BCCK.GasketGeodesic
open GasketDilationSpace GasketIntrinsicMetric GasketPathDilation

local notation "I" => GasketIntrinsicMetric.metric
local notation "HC" => GasketProperness.intrinsic_complete

/-- Fix one midpoint for every actual pair in the intrinsic metric. -/
def midpoint (x y : Space) : Space := (GasketMidpoint.exists_midpoint x y).choose

theorem midpoint_property : @MetricMidpointGrid.IsMidpoint Space I midpoint :=
  fun x y ↦ (GasketMidpoint.exists_midpoint x y).choose_spec

/-- Actual parameterized geodesic on the original carrier. -/
def curve (x y : Space) : unitInterval → Space :=
  @MetricMidpointLimit.limit Space I HC midpoint midpoint_property x y

theorem curve_source (x y : Space) : curve x y 0 = x :=
  @MetricMidpointLimit.limit_zero Space I HC midpoint midpoint_property x y

theorem curve_target (x y : Space) : curve x y 1 = y :=
  @MetricMidpointLimit.limit_one Space I HC midpoint midpoint_property x y

theorem curve_dist (x y : Space) (s t : unitInterval) :
    distance (curve x y s) (curve x y t) = distance x y*dist s t :=
  @MetricMidpointLimit.limit_dist Space I HC midpoint midpoint_property x y s t

theorem path_lipschitz (x y : Space) : LipschitzWith (distance x y).toNNReal (curve x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.coe_toNNReal _ (show 0 ≤ distance x y from ENNReal.toReal_nonneg),← curve_dist]
  exact euclidean_le _ _

/-- It is continuous also in the original Euclidean realization of the carrier. -/
def geodesic (x y : Space) : Path x y :=
  ⟨⟨curve x y,(path_lipschitz x y).continuous⟩,curve_source x y,curve_target x y⟩

/-- The genuine Euclidean variation of the geodesic attains the shortest-path infimum. -/
theorem length_eq (x y : Space) : length (geodesic x y) = intrinsicEDist x y := by
  apply le_antisymm _ (iInf_le _ (geodesic x y))
  have h := (path_lipschitz x y).lipschitzOnWith.comp_eVariationOn_le
    (g := (id : unitInterval → unitInterval)) (s := univ) (mapsTo_univ _ _)
  rw [GasketPathLength.variation_identity,mul_one] at h
  change length (geodesic x y) ≤ (↑((distance x y).toNNReal) : ℝ≥0∞) at h
  change length (geodesic x y) ≤ intrinsicEDist x y
  change length (geodesic x y) ≤ ENNReal.ofReal (distance x y) at h
  rwa [distance, ENNReal.ofReal_toReal (GasketInfinitePaths.intrinsic_lt_top x y).ne] at h

/-- The actual gasket has points at arbitrarily large intrinsic distance from its origin. -/
theorem unbounded (R : ℝ) : ∃ x : Space, R < distance GasketInfinitePaths.zero x := by
  let o := GasketInfinitePaths.zero
  let u := GasketInfinitePaths.inclusion (GasketCornerPaths.corner 1)
  have hn : o ≠ u := by
    intro he
    have h := congrArg (fun z : Space ↦ z.val 0) he
    norm_num [o,u,GasketInfinitePaths.zero,GasketInfinitePaths.inclusion,
      GasketApproximatePaths.root,GasketCornerPaths.corner,GasketCompactSet.vertex] at h
  have hp : 0 < distance o u := (dist_pos.mpr hn).trans_le (euclidean_le o u)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R/distance o u) (by norm_num : (1:ℝ) < 2)
  refine ⟨dilation (m:ℤ) u,?_⟩
  have he : dilation (m:ℤ) o = o := GasketInfinitePaths.dilation_zero (m:ℤ)
  change R < distance o (dilation (m:ℤ) u)
  rw [← he,distance_dilation,zpow_natCast]
  exact (div_lt_iff₀ hp).mp hm

end BCCK.GasketGeodesic
