module
public import BCCK.GasketResistanceBound

/-! Decaying actual cell energies and resistance bounds at every finite descendant vertex.
Passage to all compact points and the resistance-form completeness axioms is separate. -/
@[expose] public section
open scoped ENNReal
noncomputable section
namespace BCCK.GasketCellResistance
open GasketCompactSet GasketEnergyLimit GasketFiniteTrace

/-- The exact structural energy contraction on each literal affine child. -/
theorem child_energy (f : Plane → ℝ) (i : Fin 3) :
    limitEnergy (f ∘ map i) ≤ ENNReal.ofReal (3/5 : ℝ) * limitEnergy f := by
  have h : ENNReal.ofReal (5/3 : ℝ) * limitEnergy (f ∘ map i) ≤ limitEnergy f := by
    rw [limitEnergy_selfsimilar f]
    have hi : limitEnergy (f ∘ map i) ≤ ∑ j : Fin 3, limitEnergy (f ∘ map j) :=
      Finset.single_le_sum (f := fun j : Fin 3 ↦ limitEnergy (f ∘ map j))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact mul_le_mul_right hi _
  have hc : ENNReal.ofReal (3/5 : ℝ) * ENNReal.ofReal (5/3 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/5)]
    norm_num
  calc
    _ = ENNReal.ofReal (3/5 : ℝ) *
        (ENNReal.ofReal (5/3 : ℝ) * limitEnergy (f ∘ map i)) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- Literal finite word in the three source affine maps, in outer-to-inner order. -/
def cellMap : List (Fin 3) → Plane → Plane
  | [] => id
  | i :: w => map i ∘ cellMap w

theorem word_energy (w : List (Fin 3)) (f : Plane → ℝ) :
    limitEnergy (f ∘ cellMap w) ≤ ENNReal.ofReal (3/5 : ℝ)^w.length * limitEnergy f := by
  induction w generalizing f with
  | nil => simp [cellMap]
  | cons i w ih =>
    change limitEnergy ((f ∘ map i) ∘ cellMap w) ≤
      ENNReal.ofReal (3/5 : ℝ)^(w.length+1) * limitEnergy f
    calc
      _ ≤ ENNReal.ofReal (3/5 : ℝ)^w.length * limitEnergy (f ∘ map i) := ih _
      _ ≤ ENNReal.ofReal (3/5 : ℝ)^w.length *
          (ENNReal.ofReal (3/5 : ℝ) * limitEnergy f) := mul_le_mul_right (child_energy f i) _
      _ = _ := by rw [pow_succ, mul_assoc]

/-- The oscillation at every actual descendant vertex decays at the resistance scale. -/
theorem vertex_oscillation (w : List (Fin 3)) (n : ℕ) (f : Plane → ℝ) (z : ℤ × ℤ)
    (hz : z ∈ PAM.GasketFiniteCells.vertices n) :
    ENNReal.ofReal ((f (cellMap w (embed n z)) - f (cellMap w (vertex 0)))^2) ≤
      ENNReal.ofReal (3/5 : ℝ)^w.length * limitEnergy f := by
  exact (GasketResistanceBound.from_origin_limit n (f ∘ cellMap w) z hz).trans
    (word_energy w f)

end BCCK.GasketCellResistance
