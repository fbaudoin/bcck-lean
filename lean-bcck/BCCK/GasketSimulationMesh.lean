module
public import BCCK.GasketMeshWords
public import PAM.GasketStageGeometry
public import Mathlib.Data.Finset.Card

/-! # The finite mesh and boundary convention of the supplied gasket figure -/

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace BCCK.GasketSimulationMesh

open PAM.GasketFiniteCells
open PAM.GasketStageGeometry
open GasketCompactSet GasketFiniteTrace

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

/-- Positive physical dilation of the normalized compact mesh. -/
def physicalPoint (m n : ℕ) (z : Point) : Plane := (2:ℝ)^m • embed n z

theorem physicalPoint_injective (m n : ℕ) : Function.Injective (physicalPoint m n) :=
  (smul_right_injective Plane (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))).comp (embed_injective n)

/-- The two remote corners of a finite stage. -/
def boundaryAt (n : ℕ) : Finset Point := {shift₁ n, shift₂ n}

def activeAt (n : ℕ) : Finset Point := vertices n \ boundaryAt n

theorem boundaryAt_subset (n : ℕ) : boundaryAt n ⊆ vertices n := by
  intro z hz
  simp only [boundaryAt,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact (extreme_vertices n).1
  · exact (extreme_vertices n).2

theorem boundaryAt_card (n : ℕ) : (boundaryAt n).card = 2 := by
  have h : shift₁ n ≠ shift₂ n := by
    intro he
    have hz := congrArg Prod.fst he
    simp [shift₁,shift₂,e₁,e₂] at hz
  simp [boundaryAt,h]

theorem earlier_stage_active {m n : ℕ} (hmn : m < n) : vertices m ⊆ activeAt n := by
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨vertices_mono hmn.le hz,?_⟩
  intro he
  have hb := (vertex_bounds hz).2.2
  have hp : (2:ℤ)^m < 2^n := pow_lt_pow_right₀ (by norm_num) hmn
  simp only [boundaryAt,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · have hh : (2:ℤ)^n ≤ 2^m := by simpa [shift₁,e₁] using hb
    exact hp.not_ge hh
  · have hh : (2:ℤ)^n ≤ 2^m := by simpa [shift₂,e₂] using hb
    exact hp.not_ge hh

theorem origin_activeAt (n : ℕ) (hn : 0 < n) : (0:Point) ∈ activeAt n :=
  earlier_stage_active hn (zero_mem_vertices 0)

theorem activeAt_card (n : ℕ) : (activeAt n).card = (vertices n).card - 2 := by
  rw [activeAt,Finset.card_sdiff_of_subset (boundaryAt_subset n),boundaryAt_card]

/-- The truncation is the stage-nine mesh on the dilation of side 32. -/
@[irreducible] def truncationVertices : Finset Point := vertices 9

@[irreducible] def displayVertices : Finset Point := vertices 8

@[irreducible] def boundary : Finset Point := boundaryAt 9

@[irreducible] def active : Finset Point := activeAt 9

theorem boundary_subset : boundary ⊆ truncationVertices := by
  unfold boundary truncationVertices
  exact boundaryAt_subset 9

theorem display_subset_active : displayVertices ⊆ active := by
  unfold displayVertices active
  exact earlier_stage_active (by norm_num : 8 < 9)

theorem active_subset : active ⊆ truncationVertices := by
  unfold active activeAt truncationVertices
  exact Finset.sdiff_subset

theorem not_active_of_boundary {z : Point} (hz : z ∈ boundary) : z ∉ active := by
  unfold boundary at hz
  unfold active activeAt
  exact fun h ↦ (Finset.mem_sdiff.mp h).2 hz

theorem origin_active : (0:Point) ∈ active := by
  unfold active
  exact origin_activeAt 9 (Nat.zero_lt_succ 8)

private theorem read_card (m k : ℕ) (h : 2*m = 2*k) : m = k := by omega

theorem active_card : active.card = 29524 := by
  have h : 2 * (vertices 9).card = 2*29526 := (two_mul_card 9).trans (by norm_num)
  rw [active,activeAt_card,read_card _ _ h]

theorem display_card : displayVertices.card = 9843 := by
  have h : 2 * (vertices 8).card = 2*9843 := (two_mul_card 8).trans (by norm_num)
  rw [displayVertices]
  exact read_card (vertices 8).card 9843 h

theorem mesh_step (z : Point) :
    physicalPoint 5 9 z = (1/16:ℝ) • ((z.1:ℝ) • vertex 1+(z.2:ℝ) • vertex 2) ∧
      physicalPoint 4 8 z = physicalPoint 5 9 z := by
  constructor
  · unfold physicalPoint embed
    rw [smul_smul]
    norm_num
  · unfold physicalPoint embed
    rw [smul_smul,smul_smul]
    norm_num

/-- The finite active set mapped into the original physical plane. -/
def physicalActive : Finset Plane := active.image (physicalPoint 5 9)

/-- The literal display mesh in the finite truncation. -/
def physicalDisplay : Finset Plane := displayVertices.image (physicalPoint 4 8)

theorem physicalActive_card : physicalActive.card = 29524 := by
  rw [physicalActive,Finset.card_image_of_injective _ (physicalPoint_injective 5 9),active_card]

theorem physicalDisplay_card : physicalDisplay.card = 9843 := by
  rw [physicalDisplay,Finset.card_image_of_injective _ (physicalPoint_injective 4 8),display_card]

end BCCK.GasketSimulationMesh
