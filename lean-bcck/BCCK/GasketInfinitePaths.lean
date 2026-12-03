module
public import BCCK.GasketPathLength
public import BCCK.GasketPathDilation

/-! # Actual finite-length paths in the one-sided infinite gasket

Compact paths are transported by the genuine source integer dilations. The
original infimum of continuous Euclidean path lengths is therefore finite. -/

@[expose] public section
open Set Filter
open scoped Topology NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketInfinitePaths
open GasketCompactSet GasketAddresses GasketDilationSpace GasketApproximatePaths

def inclusion (x : Compact) : Space :=
  ⟨x.val,mem_iUnion.mpr ⟨0,x.val,x.property,by simp⟩⟩

theorem lipschitz_inclusion : LipschitzWith 1 inclusion := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist x.val y.val ≤ (1:ℝ)*dist x.val y.val
  rw [one_mul]

def zero : Space := inclusion root

theorem exists_cell (x : Space) :
    ∃ (m : ℕ) (y : Compact), dilation (m:ℤ) (inclusion y) = x := by
  obtain ⟨m,y,hy,he⟩ := mem_iUnion.mp x.property
  refine ⟨m,⟨y,hy⟩,Subtype.ext ?_⟩
  change ((2:ℝ)^(m:ℤ)) • y = x.val
  simpa only [zpow_natCast] using he

theorem dilation_zero (m : ℤ) : dilation m zero = zero := by
  apply Subtype.ext
  simp [dilation,zero,inclusion,root,vertex]

theorem lipschitz_dilation (m : ℤ) :
    LipschitzWith (Real.toNNReal ((2:ℝ)^m)) (dilation m) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_dilation,Real.coe_toNNReal _ (zpow_nonneg (by norm_num) _)]

theorem exists_lipschitz_to (x : Space) :
    ∃ (C : ℝ≥0) (g : Path zero x), LipschitzWith C g := by
  obtain ⟨m,y,he⟩ := exists_cell x
  let F := fun z : Compact ↦ dilation (m:ℤ) (inclusion z)
  have hF := (lipschitz_dilation (m:ℤ)).comp lipschitz_inclusion
  have h0 : F root = zero := dilation_zero (m:ℤ)
  let g := ((toPoint y).map hF.continuous).cast h0.symm he.symm
  refine ⟨(Real.toNNReal ((2:ℝ)^(m:ℤ))*1) *
    Real.toNNReal (Metric.diam (compact : Set Plane)),g,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact (hF.comp (GasketPathLength.limit_lipschitz y)).dist_le_mul u v

private theorem reverse {x y : Space} {C : ℝ≥0} (g : Path x y)
    (hg : LipschitzWith C g) : LipschitzWith C g.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (g (unitInterval.symm u)) (g (unitInterval.symm v)) ≤ _
  have he : dist (unitInterval.symm u) (unitInterval.symm v) = dist u v := by
    change |(1-(u:ℝ))-(1-(v:ℝ))| = |(u:ℝ)-(v:ℝ)|
    rw [show (1-(u:ℝ))-(1-(v:ℝ)) = -((u:ℝ)-(v:ℝ)) by ring,abs_neg]
  exact (hg.dist_le_mul _ _).trans_eq (by rw [he])

theorem exists_lipschitz_between (x y : Space) :
    ∃ (C : ℝ≥0) (g : Path x y), LipschitzWith C g := by
  obtain ⟨A,f,hf⟩ := exists_lipschitz_to x
  obtain ⟨B,g,hg⟩ := exists_lipschitz_to y
  refine ⟨2*max A B,f.symm.trans g,?_⟩
  have h := LipschitzPathConcat.trans (max A B) f.symm g
    ((reverse f hf).weaken (le_max_left _ _)) (hg.weaken (le_max_right _ _))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact h.dist_le_mul u v

theorem intrinsic_lt_top (x y : Space) : GasketPathDilation.intrinsicEDist x y < ∞ := by
  obtain ⟨C,g,hg⟩ := exists_lipschitz_between x y
  have h := hg.lipschitzOnWith.comp_eVariationOn_le
    (g := (id : unitInterval → unitInterval)) (s := univ) (mapsTo_univ _ _)
  rw [GasketPathLength.variation_identity,mul_one] at h
  exact (iInf_le (fun p : Path x y ↦ GasketPathDilation.length p) g).trans_lt
    (h.trans_lt ENNReal.coe_lt_top)
end BCCK.GasketInfinitePaths
