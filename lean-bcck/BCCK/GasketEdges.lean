module
public import BCCK.GasketCompactSet
public import Mathlib.Tactic.Module

/-! # Actual Euclidean edges in the compact source gasket -/

@[expose] public section
open Set
noncomputable section

namespace BCCK.GasketEdges
open GasketCompactSet

/-- The affine parameter of an edge between any two of the specified vertices. -/
def point (i j : Fin 3) (a : ℝ) : Plane := (1-a) • vertex i + a • vertex j

/-- Every source contraction really maps the compact gasket into itself. -/
theorem map_mem (i : Fin 3) {x : Plane} (hx : x ∈ (compact : Set Plane)) :
    map i x ∈ (compact : Set Plane) := by
  rw [(fixed compact).mpr contracting_unionMaps.fixedPoint_isFixedPt]
  exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩

/-- Distance to the genuine compact decreases under each source contraction. -/
theorem infDist_map_le (i : Fin 3) (x : Plane) :
    Metric.infDist (map i x) (compact : Set Plane) ≤ (1/2:ℝ) * Metric.infDist x (compact : Set Plane) := by
  obtain ⟨y,hy,he⟩ := compact.isCompact.exists_infDist_eq_dist compact.nonempty x
  apply (Metric.infDist_le_dist_of_mem (map_mem i hy)).trans
  rw [he]
  simpa using (lipschitz_map i).dist_le_mul x y

/-- The entire straight edge between any two specified vertices belongs to the actual compact. -/
theorem edge_mem (i j : Fin 3) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    point i j a ∈ (compact : Set Plane) := by
  let f : ℝ → ℝ := fun b ↦ Metric.infDist (point i j b) (compact : Set Plane)
  have hpoint : Continuous (point i j) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf : Continuous f := (Metric.continuous_infDist_pt (compact : Set Plane)).comp hpoint
  let E := f '' Icc (0:ℝ) 1
  have hE : IsCompact E := isCompact_Icc.image hf
  have hs : E.Nonempty := ⟨f a,mem_image_of_mem f ha⟩
  let A := sSup E
  have hA (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) : f b ≤ A :=
    le_csSup hE.bddAbove (mem_image_of_mem f hb)
  have hhalf : ∀ b ∈ Icc (0:ℝ) 1, f b ≤ (1/2:ℝ)*A := by
    intro b hb
    by_cases hb' : b ≤ 1/2
    · have he : map i (point i j (2*b)) = point i j b := by
        unfold map point
        module
      have h := infDist_map_le i (point i j (2*b))
      rw [he] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left (hA (2*b) _) (by norm_num)
      exact ⟨by linarith [hb.1],by linarith⟩
    · have he : map j (point i j (2*b-1)) = point i j b := by
        unfold map point
        module
      have h := infDist_map_le j (point i j (2*b-1))
      rw [he] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left (hA (2*b-1) _) (by norm_num)
      exact ⟨by linarith,by linarith [hb.2]⟩
  have hb : A ≤ (1/2:ℝ)*A := csSup_le hs (by
    rintro _ ⟨b,hb,rfl⟩
    exact hhalf b hb)
  have hnonneg : 0 ≤ f a := Metric.infDist_nonneg
  have hzero : f a = 0 := le_antisymm (by linarith [hA a ha]) hnonneg
  exact (compact.isCompact.isClosed.mem_iff_infDist_zero compact.nonempty).mpr hzero

/-- In particular all three original vertices are members of the compact gasket. -/
theorem vertex_mem (i : Fin 3) : vertex i ∈ (compact : Set Plane) := by
  simpa only [point,sub_zero,one_smul,zero_smul,add_zero] using
    (edge_mem i i (a := 0) ⟨le_rfl,zero_le_one⟩)

end BCCK.GasketEdges
