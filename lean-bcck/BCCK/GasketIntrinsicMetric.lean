module
public import BCCK.GasketInfinitePaths
public import BCCK.PathVariationConcat
public import Mathlib.Topology.MetricSpace.Basic

/-! # The genuine finite shortest-path metric on the actual infinite gasket

The named metric retains the original Euclidean path-length infimum. No
Euclidean upper comparability or equality of the two topologies is assumed. -/

@[expose] public section
open Set Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketIntrinsicMetric
open GasketDilationSpace GasketPathDilation
local notation "I" => unitInterval
local notation "E" => intrinsicEDist

private theorem reverse_le {x y : Space} (g : Path x y) : length g.symm ≤ length g := by
  have hm : AntitoneOn unitInterval.symm univ := by
    intro u _ v _ huv
    change 1-(v:ℝ) ≤ 1-(u:ℝ)
    linarith [show (u:ℝ) ≤ (v:ℝ) from huv]
  exact eVariationOn.comp_le_of_antitoneOn (g : I → Space) unitInterval.symm hm
    (mapsTo_univ _ _)

theorem self (x : Space) : E x x = 0 := by
  apply le_antisymm _ bot_le
  apply (iInf_le (fun g : Path x x ↦ length g) (Path.refl x)).trans_eq
  change eVariationOn (fun _ : I ↦ x) univ = 0
  apply eVariationOn.constant_on
  rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩
  rfl

theorem symmetric (x y : Space) : E x y = E y x := by
  have hle (u v : Space) : E v u ≤ E u v := by
    apply le_iInf
    intro g
    exact (iInf_le (fun p : Path v u ↦ length p) g.symm).trans (reverse_le g)
  exact (hle y x).antisymm (hle x y)

theorem triangle (x y z : Space) : E x z ≤ E x y + E y z := by
  apply ENNReal.le_iInf_add_iInf
  intro f g
  exact (iInf_le (fun p : Path x z ↦ length p) (f.trans g)).trans
    (PathVariationConcat.trans_le f g)

/-- The actual intrinsic distance is finite by genuine compact paths and integer dilation. -/
def distance (x y : Space) : ℝ := (E x y).toReal

theorem distance_self (x : Space) : distance x x = 0 := by simp [distance,self]

theorem distance_comm (x y : Space) : distance x y = distance y x :=
  congrArg ENNReal.toReal (symmetric x y)

theorem distance_triangle (x y z : Space) : distance x z ≤ distance x y + distance y z := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(GasketInfinitePaths.intrinsic_lt_top x y).ne,(GasketInfinitePaths.intrinsic_lt_top y z).ne⟩)
    (triangle x y z)
  rw [ENNReal.toReal_add (GasketInfinitePaths.intrinsic_lt_top x y).ne
    (GasketInfinitePaths.intrinsic_lt_top y z).ne] at h
  exact h

/-- The original Euclidean distance is bounded by the genuine finite intrinsic distance. -/
theorem euclidean_le (x y : Space) : dist x y ≤ distance x y := by
  have h := ENNReal.toReal_mono (GasketInfinitePaths.intrinsic_lt_top x y).ne
    (edist_le_intrinsic x y)
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
  exact h

/-- A separate genuine intrinsic metric, without identifying its topology
with the Euclidean topology. -/
@[instance_reducible] def metric : MetricSpace Space where
  dist := distance
  dist_self := distance_self
  dist_comm := distance_comm
  dist_triangle := distance_triangle
  eq_of_dist_eq_zero := by
    intro x y he
    exact dist_eq_zero.mp ((euclidean_le x y).trans_eq he |>.antisymm dist_nonneg)

/-- This metric uses exactly the real value of the original infimum of continuous path lengths. -/
theorem metric_dist (x y : Space) : @dist Space metric.toPseudoMetricSpace.toDist x y =
    (intrinsicEDist x y).toReal := rfl
/-- The real intrinsic metric retains every genuine integer dilation factor. -/
theorem distance_dilation (n : ℤ) (x y : Space) :
    distance (dilation n x) (dilation n y) = (2:ℝ)^n * distance x y := by
  unfold distance
  rw [intrinsic_dilated,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _)]

/-- The intrinsic metric's extended distance is the original infimum of actual path lengths. -/
theorem metric_edist (x y : Space) :
    @edist Space metric.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist x y = intrinsicEDist x y := by
  have h := @edist_dist Space metric.toPseudoMetricSpace x y
  exact h.trans (ENNReal.ofReal_toReal (GasketInfinitePaths.intrinsic_lt_top x y).ne)
end BCCK.GasketIntrinsicMetric
