module
public import BCCK.GasketCellGluing
public import BCCK.GasketCellResistance
public import Mathlib.Data.List.OfFn

/-! Exact identification of all finite Euclidean meshes with genuine compact cell vertices,
including density from the certified original address approximation. -/
@[expose] public section
open Set Function
open Filter hiding map
open scoped Topology
noncomputable section
namespace BCCK.GasketMeshWords
open GasketCompactSet GasketAddresses GasketFiniteTrace
  GasketCellResistance GasketCellGluing

/-- An arbitrary finite source word really maps K into itself. -/
def cellWord : List (Fin 3) → Compact → Compact
  | [] => id
  | i :: w => cell i ∘ cellWord w

theorem cellWord_val (w : List (Fin 3)) (x : Compact) :
    (cellWord w x).val = cellMap w x.val := by
  induction w with
  | nil => rfl
  | cons i w ih => change map i (cellWord w x).val = map i (cellMap w x.val); rw [ih]

theorem map_mesh (i : Fin 3) (n : ℕ) (z : ℤ × ℤ)
    (hz : z ∈ PAM.GasketFiniteCells.vertices n) :
    ∃ v ∈ PAM.GasketFiniteCells.vertices (n+1), map i (embed n z) = embed (n+1) v := by
  fin_cases i
  · exact ⟨z,(PAM.GasketFiniteCells.mem_vertices_succ n z).mpr (Or.inl hz),
      (embed_succ_base n z).symm⟩
  · refine ⟨PAM.GasketStageGeometry.shift₁ n + z,?_,(embed_succ_first n z).symm⟩
    exact (PAM.GasketFiniteCells.mem_vertices_succ n _).mpr (Or.inr (Or.inl ⟨z,hz,rfl⟩))
  · refine ⟨PAM.GasketStageGeometry.shift₂ n + z,?_,(embed_succ_second n z).symm⟩
    exact (PAM.GasketFiniteCells.mem_vertices_succ n _).mpr (Or.inr (Or.inr ⟨z,hz,rfl⟩))

theorem corner_mesh (j : Fin 3) : ∃ z ∈ PAM.GasketFiniteCells.vertices 0,
    vertex j = embed 0 z := by
  fin_cases j
  · exact ⟨0,PAM.GasketFiniteCells.zero_mem_vertices 0,(embed_zero 0).symm⟩
  · refine ⟨PAM.GasketFiniteCells.e₁,?_,?_⟩
    · simpa using (PAM.GasketFiniteCells.extreme_vertices 0).1
    · simpa using (embed_extreme₁ 0).symm
  · refine ⟨PAM.GasketFiniteCells.e₂,?_,?_⟩
    · simpa using (PAM.GasketFiniteCells.extreme_vertices 0).2
    · simpa using (embed_extreme₂ 0).symm

/-- Every word vertex is a literal normalized finite-stage vertex. -/
theorem word_mesh (w : List (Fin 3)) (j : Fin 3) :
    ∃ z ∈ PAM.GasketFiniteCells.vertices w.length, cellMap w (vertex j) = embed w.length z := by
  induction w with
  | nil => exact corner_mesh j
  | cons i w ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨v,hv,hmap⟩ := map_mesh i w.length z hz
    exact ⟨v,hv,(congrArg (map i) he).trans hmap⟩

/-- Every literal finite-stage vertex is some actual compact word vertex. -/
theorem mesh_word (n : ℕ) (z : ℤ × ℤ) (hz : z ∈ PAM.GasketFiniteCells.vertices n) :
    ∃ w : List (Fin 3), w.length = n ∧ ∃ j : Fin 3, embed n z = cellMap w (vertex j) := by
  induction n generalizing z with
  | zero =>
    have h : z = 0 ∨ z = PAM.GasketFiniteCells.e₁ ∨ z = PAM.GasketFiniteCells.e₂ := by
      simpa [PAM.GasketFiniteCells.vertices,PAM.GasketFiniteCells.cells,
        PAM.GasketFiniteCells.corners] using hz
    rcases h with rfl | rfl | rfl
    · exact ⟨[],rfl,0,embed_zero 0⟩
    · exact ⟨[],rfl,1,by simpa [cellMap] using embed_extreme₁ 0⟩
    · exact ⟨[],rfl,2,by simpa [cellMap] using embed_extreme₂ 0⟩
  | succ n ih =>
    rcases (PAM.GasketFiniteCells.mem_vertices_succ n z).mp hz with hz | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · obtain ⟨w,hw,j,he⟩ := ih z hz
      exact ⟨0::w,by simp [hw],j,(embed_succ_base n z).trans (congrArg (map 0) he)⟩
    · obtain ⟨w,hw,j,he⟩ := ih v hv
      exact ⟨1::w,by simp [hw],j,(embed_succ_first n v).trans (congrArg (map 1) he)⟩
    · obtain ⟨w,hw,j,he⟩ := ih v hv
      exact ⟨2::w,by simp [hw],j,(embed_succ_second n v).trans (congrArg (map 2) he)⟩

theorem cellMap_append (u v : List (Fin 3)) : cellMap (u++v) = cellMap u ∘ cellMap v := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,cellMap,ih,Function.comp_assoc]

theorem ofFn_word (a : ℕ → Fin 3) (n : ℕ) :
    cellMap (List.ofFn (fun i : Fin n ↦ a i)) = word a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append,cellMap_append,Fin.val_castSucc,Fin.val_last,
      cellMap,Function.comp_id,word,ih]

/-- Literal finite word vertices in the actual compact topology. -/
def mesh : Set Compact := {x | ∃ w : List (Fin 3), ∃ j : Fin 3, cellWord w (corner j) = x}

/-- Density is obtained from actual original address approximations, not postulated. -/
theorem dense_mesh : Dense mesh := by
  intro x
  apply mem_closure_of_tendsto (vertex_tendsto x)
  apply Filter.Eventually.of_forall
  intro n
  refine ⟨List.ofFn (fun i : Fin n ↦ address x i),0,?_⟩
  apply Subtype.ext
  rw [cellWord_val,ofFn_word]
  rfl

end BCCK.GasketMeshWords
