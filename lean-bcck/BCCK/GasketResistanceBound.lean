module
public import BCCK.GasketFiniteTrace
public import PAM.GasketStageOscillation

/-! A genuine uniform resistance bound on the actual finite Euclidean vertex sets.
The infinite graph energy and its heat estimates are not used. -/
@[expose] public section
open scoped ENNReal
noncomputable section
namespace BCCK.GasketResistanceBound
open GasketCompactSet GasketCellEnergy GasketEnergyLimit
  GasketFiniteTrace

/-- Every actual mesh2⁻ⁿ vertex is controlled by its own normalized finite energy. -/
theorem from_origin (n : ℕ) (f : Plane → ℝ) (z : ℤ × ℤ)
    (hz : z ∈ PAM.GasketFiniteCells.vertices n) :
    (f (embed n z) - f (vertex 0))^2 ≤ energy n f := by
  have h := PAM.GasketStageOscillation.from_origin n (f ∘ embed n) z hz
  rw [← rawEnergy_eq_cellEnergy] at h
  simpa only [Function.comp_apply, embed_zero, energy] using h

/-- Every pair of actual same-stage vertices has a finite-energy resistance bound. -/
theorem pair (n : ℕ) (f : Plane → ℝ) (z w : ℤ × ℤ)
    (hz : z ∈ PAM.GasketFiniteCells.vertices n) (hw : w ∈ PAM.GasketFiniteCells.vertices n) :
    (f (embed n z) - f (embed n w))^2 ≤ 4 * energy n f := by
  have h := PAM.GasketStageOscillation.pair n (f ∘ embed n) z w hz hw
  rw [← rawEnergy_eq_cellEnergy] at h
  simpa only [Function.comp_apply, energy, mul_assoc] using h

/-- The true infinite supremum controls each actual vertex, with no finiteness substituted. -/
theorem from_origin_limit (n : ℕ) (f : Plane → ℝ) (z : ℤ × ℤ)
    (hz : z ∈ PAM.GasketFiniteCells.vertices n) :
    ENNReal.ofReal ((f (embed n z) - f (vertex 0))^2) ≤ limitEnergy f :=
  (ENNReal.ofReal_le_ofReal (from_origin n f z hz)).trans (energy_le_limit n f)

end BCCK.GasketResistanceBound
