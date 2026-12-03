module
public import BCCK.GasketEnergyZeroExtension
public import BCCK.GasketMeshWords

/-! # Exact compact zero extension of a test from an arbitrary physical subcell -/

@[expose] public section
open Function Set
open scoped ENNReal BigOperators
noncomputable section

namespace BCCK.GasketCellZeroTest
open GasketCompactSet GasketCellEnergy GasketAddresses GasketCellGluing GasketMeshWords
open GasketContinuousEnergy GasketHarmonicApproximation

/-- The test vanishes at each of the three corners through which a cell can attach. -/
def ZeroCorner := {v : C(Compact,ℝ) // ∀ i : Fin 3, v (corner i) = 0}

def family (i : Fin 3) (v : ZeroCorner) (j : Fin 3) : C(Compact,ℝ) :=
  if i = j then v.val else 0

theorem family_corner (i : Fin 3) (v : ZeroCorner) (j k : Fin 3) :
    family i v j (corner k) = 0 := by
  by_cases h : i = j
  · simpa only [family,ite_eq_left h] using v.property k
  · simp [family,h]

theorem family_gluable (i : Fin 3) (v : ZeroCorner) (j k : Fin 3) :
    family i v j (corner k) = family i v k (corner j) := by
  rw [family_corner,family_corner]

/-- A test on the specified child extends by zero to both other physical children. -/
def single (i : Fin 3) (v : ZeroCorner) : ZeroCorner :=
  ⟨glue (family i v) (family_gluable i v),fun j ↦ by
    have h : cell j (corner j) = corner j := Subtype.ext (map_vertex_self j)
    rw [← h,glue_cell,family_corner]⟩

theorem single_value (i : Fin 3) (v : ZeroCorner) (j : Fin 3) (x : Compact) :
    (single i v).val (cell j x) = if i = j then v.val x else 0 := by
  change glue (family i v) (family_gluable i v) (cell j x) = _
  rw [glue_cell]
  by_cases h : i = j <;> simp [family,h]

theorem single_energy (i : Fin 3) (v : ZeroCorner) :
    formEnergy (single i v).val = ENNReal.ofReal (5/3:ℝ)*formEnergy v.val := by
  change formEnergy (glue (family i v) (family_gluable i v)) = _
  rw [glue_energy]
  congr 1
  have h0 : formEnergy (0 : C(Compact,ℝ)) = 0 :=
    (zero_iff_constant _).2 ⟨0,fun _ ↦ rfl⟩
  simp [family,apply_ite formEnergy,h0]

/-- Extend inside the actual compact gasket from any word of child indices. -/
def extend : List (Fin 3) → ZeroCorner → ZeroCorner
  | [], v => v
  | i::w, v => single i (extend w v)

theorem extend_value (w : List (Fin 3)) (v : ZeroCorner) (x : Compact) :
    (extend w v).val (cellWord w x) = v.val x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (single i (extend w v)).val (cell i (cellWord w x)) = _
    rw [single_value,ite_eq_left rfl,ih]

theorem extend_zero (w : List (Fin 3)) (v : ZeroCorner) (x : Compact)
    (hx : x ∉ range (cellWord w)) : (extend w v).val x = 0 := by
  induction w generalizing x with
  | nil => exact False.elim (hx ⟨x,rfl⟩)
  | cons i w ih =>
    obtain ⟨⟨j,y⟩,rfl⟩ := cover_surjective x
    change (single i (extend w v)).val (cell j y) = _
    rw [single_value]
    split
    · rename_i he
      subst j
      apply ih
      rintro ⟨z,rfl⟩
      exact hx ⟨z,rfl⟩
    · rfl

theorem extend_energy (w : List (Fin 3)) (v : ZeroCorner) :
    formEnergy (extend w v).val = (ENNReal.ofReal (5/3:ℝ))^w.length * formEnergy v.val := by
  induction w with
  | nil => simp [extend]
  | cons i w ih =>
    change formEnergy (single i (extend w v)).val =
      (ENNReal.ofReal (5/3:ℝ))^(w.length+1)*formEnergy v.val
    rw [single_energy,ih,pow_succ',mul_assoc]

end BCCK.GasketCellZeroTest
