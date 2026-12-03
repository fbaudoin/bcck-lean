module
public import BCCK.GasketBarycentric
public import BCCK.GasketCellEnergy
public import Mathlib.Topology.ContinuousMap.Basic

/-! Actual compact first-cell intersection and continuous gluing. No continuity of a
selected cell label or of the chosen inverse address is assumed. -/
@[expose] public section
open Set Function Topology
noncomputable section
namespace BCCK.GasketCellGluing
open GasketCompactSet GasketAddresses GasketBarycentric

instance : CompactSpace Compact := isCompact_iff_compactSpace.mp compact.isCompact

def corner (i : Fin 3) : Compact := ⟨vertex i,GasketEdges.vertex_mem i⟩

def cell (i : Fin 3) (x : Compact) : Compact := ⟨map i x.val,GasketEdges.map_mem i x.property⟩

theorem continuous_cell (i : Fin 3) : Continuous (cell i) :=
  ((lipschitz_map i).continuous.comp continuous_subtype_val).subtype_mk _

theorem cell_injective (i : Fin 3) : Injective (cell i) := by
  intro x y he
  apply Subtype.ext
  have h := congrArg Subtype.val he
  change (1/2:ℝ) • (x.val+vertex i) = (1/2:ℝ) • (y.val+vertex i) at h
  exact add_right_cancel ((smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)) h)

theorem weight_one (j : Fin 3) (x : Compact) (hj : weight j x.val = 1) : x = corner j := by
  have h₀ := nonneg x 0
  have h₁ := nonneg x 1
  have h₂ := nonneg x 2
  have hs := sum_weight x.val
  rw [Fin.sum_univ_three] at hs
  apply Subtype.ext
  rw [← weighted_sum x.val, Fin.sum_univ_three]
  fin_cases j
  · change weight 0 x.val = 1 at hj
    have hw₁ : weight 1 x.val = 0 := by linarith
    have hw₂ : weight 2 x.val = 0 := by linarith
    simp [hj,hw₁,hw₂,corner]
  · change weight 1 x.val = 1 at hj
    have hw₀ : weight 0 x.val = 0 := by linarith
    have hw₂ : weight 2 x.val = 0 := by linarith
    simp [hj,hw₀,hw₂,corner]
  · change weight 2 x.val = 1 at hj
    have hw₀ : weight 0 x.val = 0 := by linarith
    have hw₁ : weight 1 x.val = 0 := by linarith
    simp [hj,hw₀,hw₁,corner]

/-- Distinct original compact first cells meet only at their true shared midpoint. -/
theorem cell_intersection {i j : Fin 3} (hij : i ≠ j) {x y : Compact}
    (he : cell i x = cell j y) : x = corner j ∧ y = corner i := by
  have hx : 1/2 ≤ weight j (map i x.val) := by
    change 1/2 ≤ weight j (cell i x).val
    rw [he]
    exact child_own j y
  rw [weight_map,ite_eq_right (Ne.symm hij),add_zero] at hx
  have hy : 1/2 ≤ weight i (map j y.val) := by
    change 1/2 ≤ weight i (cell j y).val
    rw [← he]
    exact child_own i x
  rw [weight_map,ite_eq_right hij,add_zero] at hy
  exact ⟨weight_one j x (by linarith [le_one x j]),
    weight_one i y (by linarith [le_one y i])⟩

/-- The genuine three-cell cover of K as a continuous map from the compact disjoint union. -/
def cover : C((Fin 3) × Compact, Compact) where
  toFun q := cell q.1 q.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr continuous_cell

theorem cover_surjective : Surjective cover := by
  intro x
  obtain ⟨i,y,he⟩ := decompose x
  exact ⟨(i,y),Subtype.ext he⟩

theorem cover_quotient : IsQuotientMap cover :=
  cover.continuous.isClosedMap.isQuotientMap cover.continuous cover_surjective

def family (v : Fin 3 → C(Compact,ℝ)) : C((Fin 3) × Compact, ℝ) where
  toFun q := v q.1 q.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr (fun i ↦ (v i).continuous)

/-- Compatibility is checked only at the literal shared midpoint values. -/
theorem family_factors (v : Fin 3 → C(Compact,ℝ))
    (hv : ∀ i j, v i (corner j) = v j (corner i)) : FactorsThrough (family v) cover := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change v i x = v j y
  change cell i x = cell j y at he
  by_cases hij : i = j
  · subst j
    rw [cell_injective i he]
  · obtain ⟨hx,hy⟩ := cell_intersection hij he
    rw [hx,hy]
    exact hv i j

/-- Actual continuous gluing along the source cell-cover quotient. -/
def glue (v : Fin 3 → C(Compact,ℝ))
    (hv : ∀ i j, v i (corner j) = v j (corner i)) : C(Compact,ℝ) :=
  cover_quotient.lift (family v) (family_factors v hv)

theorem glue_cell (v : Fin 3 → C(Compact,ℝ))
    (hv : ∀ i j, v i (corner j) = v j (corner i)) (i : Fin 3) (x : Compact) :
    glue v hv (cell i x) = v i x := by
  exact congrArg (fun h : C((Fin 3) × Compact,ℝ) ↦ h (i,x))
    (cover_quotient.lift_comp (family v) (family_factors v hv))

end BCCK.GasketCellGluing
