module
public import BCCK.GasketCellLattice

/-! # A uniform finite count of cells meeting a set at one cell scale -/

@[expose] public section
open Set
noncomputable section

namespace BCCK.GasketCellNeighborhood
open GasketAddresses GasketDilationSpace GasketSpatialCovers GasketCellLattice

def coordinate (n : ℕ) (v : Words n) (j : Fin 3) : ℤ := code (extension v) j n

def nearby (n : ℕ) (v : Words n) : Finset (Words n) :=
  Finset.univ.filter (fun w ↦ |coordinate n w 1 - coordinate n v 1| ≤ 3 ∧ |coordinate n w 2 - coordinate n v 2| ≤ 3)

theorem mem_nearby (n : ℕ) (v w : Words n) :
    w ∈ nearby n v ↔ |coordinate n w 1 - coordinate n v 1| ≤ 3 ∧ |coordinate n w 2 - coordinate n v 2| ≤ 3 := by
  simp [nearby]

private def index (p q : ℕ) (h : |(p:ℤ)-(q:ℤ)| ≤ 3) : Fin 7 :=
  ⟨((p:ℤ)-(q:ℤ)+3).toNat,by
    have hh := abs_le.mp h
    omega⟩

private theorem index_injective {p q r : ℕ}
    {h : |(p:ℤ)-(r:ℤ)| ≤ 3} {h' : |(q:ℤ)-(r:ℤ)| ≤ 3}
    (he : index p r h = index q r h') : p = q := by
  have hp := abs_le.mp h
  have hq := abs_le.mp h'
  have he' := congrArg Fin.val he
  change ((p:ℤ)-(r:ℤ)+3).toNat = ((q:ℤ)-(r:ℤ)+3).toNat at he'
  omega

/-- The genuine source words in one coordinate neighborhood number at most 49. -/
theorem card_nearby (n : ℕ) (v : Words n) : (nearby n v).card ≤ 49 := by
  classical
  let f : ↥(nearby n v) → Fin 7 × Fin 7 := fun w ↦
    ⟨index (code (extension w.val) 1 n) (code (extension v) 1 n) ((mem_nearby n v w.val).mp w.property).1,
     index (code (extension w.val) 2 n) (code (extension v) 2 n) ((mem_nearby n v w.val).mp w.property).2⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply finite_injective n
    have ha := (mem_nearby n v a.val).mp a.property
    have hb := (mem_nearby n v b.val).mp b.property
    exact Prod.ext (index_injective (h := ha.1) (h' := hb.1) (congrArg Prod.fst he))
      (index_injective (h := ha.2) (h' := hb.2) (congrArg Prod.snd he))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- One representative point from each of two cells suffices for the lattice bound. -/
theorem of_distance (n : ℕ) (v w : Words n) {x y : Space}
    (hx : x ∈ cell n v) (hy : y ∈ cell n w)
    (h : dist x y ≤ (1/2:ℝ)^n) : w ∈ nearby n v := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := hy
  apply (mem_nearby n v w).mpr
  have hi (j : Fin 3) := code_distance n v w u z h j
  unfold coordinate
  constructor
  · have he := hi 1
    rw [abs_sub_comm] at he
    exact_mod_cast he
  · have he := hi 2
    rw [abs_sub_comm] at he
    exact_mod_cast he

end BCCK.GasketCellNeighborhood
