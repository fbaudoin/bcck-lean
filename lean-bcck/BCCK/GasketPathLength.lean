module
public import BCCK.GasketApproximatePaths
public import BCCK.LipschitzPathConcat
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Actual finite-length compact-gasket paths from uniform polygonal limits

The bound uses the actual compact Euclidean diameter. It asserts neither
shortest-path/Euclidean comparability nor a metric instance for intrinsic distance. -/

@[expose] public section
open Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace BCCK.GasketPathLength
open GasketCompactSet GasketAddresses GasketApproximatePaths

local notation "D" => Real.toNNReal (Metric.diam (compact : Set Plane))

theorem firstEdge_lipschitz (i : Fin 3) : LipschitzWith ((1/2:ℝ≥0)*D) (firstEdge i) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (GasketEdges.point 0 i ((u:ℝ)/2))
    (GasketEdges.point 0 i ((v:ℝ)/2)) ≤ _
  rw [dist_eq_norm]
  have he : GasketEdges.point 0 i ((u:ℝ)/2)-GasketEdges.point 0 i ((v:ℝ)/2) =
      (((u:ℝ)-(v:ℝ))/2) • (vertex i-vertex 0) := by
    unfold GasketEdges.point
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hd : ‖vertex i-vertex 0‖ ≤ Metric.diam (compact : Set Plane) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem compact.isCompact.isBounded
      (GasketEdges.vertex_mem i) (GasketEdges.vertex_mem 0)
  calc
    _ ≤ (|(u:ℝ)-(v:ℝ)|/2)*Metric.diam (compact : Set Plane) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
        Real.coe_toNNReal _ Metric.diam_nonneg,Subtype.dist_eq,Real.dist_eq]
      ring

theorem path_lipschitz (n : ℕ) (x : Compact) : LipschitzWith D (path n x) := by
  induction n generalizing x with
  | zero =>
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist root root ≤ _
    simp only [dist_self]
    positivity
  | succ n ih =>
    have h₂ : LipschitzWith ((1/2:ℝ≥0)*D)
        ((path n (tail x)).map (lipschitz_cell (label x)).continuous) :=
      (lipschitz_cell (label x)).comp (ih (tail x))
    have h := LipschitzPathConcat.trans ((1/2:ℝ≥0)*D) (firstEdge (label x))
      ((path n (tail x)).map (lipschitz_cell (label x)).continuous)
      (firstEdge_lipschitz (label x)) h₂
    have he : (2:ℝ≥0)*((1/2:ℝ≥0)*D) = D := by ring
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hh := h.dist_le_mul u v
    rw [he] at hh
    exact hh

theorem limit_lipschitz (x : Compact) : LipschitzWith D (limit x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hu := (continuous_eval_const u).tendsto (limit x) |>.comp (curve_tendsto x)
  have hv := (continuous_eval_const v).tendsto (limit x) |>.comp (curve_tendsto x)
  apply le_of_tendsto (hu.dist hv)
  exact Filter.Eventually.of_forall (fun n ↦ (path_lipschitz n x).dist_le_mul u v)

/-- The actual unit interval has variation exactly one in its inherited metric. -/
theorem variation_identity : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
  have hm : MonotoneOn (fun t : unitInterval ↦ (t:ℝ)) univ :=
    fun _ _ _ _ h ↦ h
  have he := hm.eVariationOn_eq (a := (0:unitInterval)) (b := 1) (mem_univ _) (mem_univ _)
  have hi : Icc (0:unitInterval) 1 = univ := by
    ext t
    simp only [mem_Icc,mem_univ,iff_true]
    exact t.property
  have hc : eVariationOn (id : unitInterval → unitInterval) univ =
      eVariationOn (fun t : unitInterval ↦ (t:ℝ)) univ := rfl
  rw [hc]
  rw [hi,inter_univ] at he
  change eVariationOn (fun t : unitInterval ↦ (t:ℝ)) univ = ENNReal.ofReal ((1:ℝ)-0) at he
  simpa only [sub_zero,ENNReal.ofReal_one] using he

/-- The constructed original path has finite Euclidean length bounded by
the actual compact diameter. -/
theorem variation_limit (x : Compact) :
    eVariationOn (limit x : unitInterval → Compact) univ ≤
      ENNReal.ofReal (Metric.diam (compact : Set Plane)) := by
  have h := (limit_lipschitz x).lipschitzOnWith.comp_eVariationOn_le
    (g := (id : unitInterval → unitInterval)) (s := univ) (mapsTo_univ _ _)
  rw [variation_identity,mul_one] at h
  exact h

/-- Every compact point is connected to the original zero vertex by an actual finite-length path. -/
theorem exists_finite_path (x : Compact) :
    ∃ g : Path root x, eVariationOn (g : unitInterval → Compact) univ < ∞ := by
  exact ⟨toPoint x,(variation_limit x).trans_lt ENNReal.ofReal_lt_top⟩

theorem reverse_lipschitz (x : Compact) : LipschitzWith D (toPoint x).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (limit x (unitInterval.symm u)) (limit x (unitInterval.symm v)) ≤ _
  have he : dist (unitInterval.symm u) (unitInterval.symm v) = dist u v := by
    change |(1-(u:ℝ))-(1-(v:ℝ))| = |(u:ℝ)-(v:ℝ)|
    rw [show (1-(u:ℝ))-(1-(v:ℝ)) = -((u:ℝ)-(v:ℝ)) by ring,abs_neg]
  exact ((limit_lipschitz x).dist_le_mul _ _).trans_eq (by rw [he])

/-- The literal reversal and concatenation give a compact-valued path between any two points. -/
def between (x y : Compact) : Path x y := (toPoint x).symm.trans (toPoint y)

theorem between_lipschitz (x y : Compact) : LipschitzWith (2*D) (between x y) := by
  have h := LipschitzPathConcat.trans D (toPoint x).symm (toPoint y)
    (reverse_lipschitz x) (limit_lipschitz y)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact h.dist_le_mul u v

theorem variation_between (x y : Compact) :
    eVariationOn (between x y : unitInterval → Compact) univ ≤ (2*D:ℝ≥0) := by
  have h := (between_lipschitz x y).lipschitzOnWith.comp_eVariationOn_le
    (g := (id : unitInterval → unitInterval)) (s := univ) (mapsTo_univ _ _)
  rw [variation_identity,mul_one] at h
  exact h

/-- Every two points of the actual compact gasket admit a genuine finite-length path. -/
theorem exists_finite_between (x y : Compact) :
    ∃ g : Path x y, eVariationOn (g : unitInterval → Compact) univ < ∞ := by
  exact ⟨between x y,(variation_between x y).trans_lt ENNReal.coe_lt_top⟩

end BCCK.GasketPathLength
