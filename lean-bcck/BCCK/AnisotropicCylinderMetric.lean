module
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The exact sum metric on the source's anisotropic time-space cylinders -/
@[expose] public section
open Metric Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.AnisotropicCylinderMetric

variable (X : Type*) (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)

/-- The exact original time and space coordinates equipped with the sum of the powered metrics. -/
abbrev Space := WithLp 1 (Snowflaking ℝ θt ht ht1 × Snowflaking X θx hx hx1)

variable [MetricSpace X]

/-- The original product topology is unchanged by the exact source metric. -/
def original : Space X θt θx ht ht1 hx hx1 ≃ₜ (ℝ × X) :=
  (WithLp.homeomorphProd 1 _ _).trans (Snowflaking.homeomorph.prodCongr Snowflaking.homeomorph)

/-- The inherited distance is exactly the literal source sum, without an extra constant. -/
theorem dist_eq (a b : ℝ × X) :
    dist ((original X θt θx ht ht1 hx hx1).symm a)
      ((original X θt θx ht ht1 hx hx1).symm b) =
        |a.1-b.1|^θt + dist a.2 b.2^θx := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  norm_num only [ENNReal.toReal_one, one_div_one, Real.rpow_one]
  rfl

/-- The compact cylinder is the exact inverse image of the original product cylinder. -/
def cylinder (a b : ℝ) (o : X) (R : ℝ) : Set (Space X θt θx ht ht1 hx hx1) :=
  (original X θt θx ht ht1 hx hx1) ⁻¹' (Icc a b ×ˢ closedBall o R)

/-- Compactness in the original space gives compactness for the exact source metric. -/
theorem isCompact_cylinder (a b : ℝ) (o : X) (R : ℝ)
    (hB : IsCompact (closedBall o R)) : IsCompact (cylinder X θt θx ht ht1 hx hx1 a b o R) := by
  rw [cylinder, ← Homeomorph.image_symm]
  exact (isCompact_Icc.prod hB).image (original X θt θx ht ht1 hx hx1).symm.continuous

end BCCK.AnisotropicCylinderMetric
