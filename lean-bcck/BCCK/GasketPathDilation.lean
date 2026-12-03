module
public import BCCK.GasketDilationSpace
public import Mathlib.Topology.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Euclidean path lengths and their intrinsic distance on the source gasket -/

@[expose] public section
open Set Function
open scoped ENNReal
noncomputable section

namespace BCCK.GasketPathDilation
open GasketDilationSpace
open scoped GasketDilationSpace

/-- The actual dilation acts continuously on the source Euclidean subspace. -/
theorem continuous_dilation (n : ℤ) : Continuous (dilation n : Space → Space) :=
  ((continuous_subtype_val : Continuous (fun x : Space ↦ x.val)).const_smul
    ((2:ℝ)^n)).subtype_mk _

/-- The inverse source integer power is the actual inverse map on the same carrier. -/
theorem dilation_neg (n : ℤ) (x : Space) : dilation (-n) (dilation n x) = x :=
  (dilation n).symm_apply_apply x

/-- The Euclidean extended distance scales exactly. -/
theorem edist_dilation (n : ℤ) (x y : Space) :
    edist (dilation n x) (dilation n y) = ENNReal.ofReal ((2:ℝ)^n) * edist x y := by
  rw [edist_dist, edist_dist, dist_dilation, ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]

/-- Length uses all increasing subdivisions of the actual continuous path's interval. -/
def length {x y : Space} (γ : Path x y) : ℝ≥0∞ := eVariationOn (γ : unitInterval → Space) univ

/-- The literal intrinsic extended distance is the infimum over original paths. -/
def intrinsicEDist (x y : Space) : ℝ≥0∞ := ⨅ γ : Path x y, length γ

/-- Euclidean displacement is bounded by every path length and hence by the infimum. -/
theorem edist_le_intrinsic (x y : Space) : edist x y ≤ intrinsicEDist x y := by
  apply le_iInf
  intro γ
  simpa only [length, Path.source, Path.target] using
    (eVariationOn.edist_le (γ : unitInterval → Space) (s := univ)
      (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)))

/-- Scaling the entire actual path scales every subdivision and the extended length. -/
theorem length_map (n : ℤ) {x y : Space} (γ : Path x y) :
    length (γ.map (continuous_dilation n)) =
      ENNReal.ofReal ((2:ℝ)^n) * length γ := by
  unfold length eVariationOn
  rw [ENNReal.mul_iSup]
  simp only [Path.map_coe, Function.comp_apply, edist_dilation, Finset.mul_sum]

private theorem intrinsic_le (n : ℤ) (x y : Space) :
    intrinsicEDist (dilation n x) (dilation n y) ≤
      ENNReal.ofReal ((2:ℝ)^n) * intrinsicEDist x y := by
  have hn : ENNReal.ofReal ((2:ℝ)^n) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) _))
  unfold intrinsicEDist
  rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  exact le_iInf (fun γ ↦ (iInf_le _ (γ.map (continuous_dilation n))).trans_eq (length_map n γ))

/-- The intrinsic extended distance scales exactly, with every integer exponent. -/
theorem intrinsic_dilated (n : ℤ) (x y : Space) :
    intrinsicEDist (dilation n x) (dilation n y) =
      ENNReal.ofReal ((2:ℝ)^n) * intrinsicEDist x y := by
  apply (intrinsic_le n x y).antisymm
  have h := intrinsic_le (-n) (dilation n x) (dilation n y)
  rw [dilation_neg, dilation_neg] at h
  have he : ENNReal.ofReal ((2:ℝ)^n) * ENNReal.ofReal ((2:ℝ)^(-n)) = 1 := by
    rw [← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _),
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), add_neg_cancel, zpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, he, one_mul] using (mul_le_mul' (le_refl (ENNReal.ofReal ((2:ℝ)^n))) h)

end BCCK.GasketPathDilation
