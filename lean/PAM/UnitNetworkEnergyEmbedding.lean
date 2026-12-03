module

public import PAM.UnitTreeDirichlet

/-! # Full unit-network energy under an actual injective graph map

Only the original unoriented edges and full nonnegative energy sums are used.
No local finiteness, square integrability or compact support is imposed.
-/

@[expose] public section
open scoped ENNReal
noncomputable section
namespace PAM.UnitNetworkEnergyEmbedding

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- An actual injective graph map cannot create energy that the target network lacks. -/
theorem orientedEnergy_le (φ : V → W) (hφ : Function.Injective φ)
    (hadj : ∀ {x y}, G.Adj x y → H.Adj (φ x) (φ y)) (f : W → ℝ) :
    UnitTreeDirichlet.orientedEnergy G (f ∘ φ) ≤ UnitTreeDirichlet.orientedEnergy H f := by
  classical
  let F : V × V → W × W := fun p ↦ (φ p.1, φ p.2)
  have hF : Function.Injective F := by
    intro p q he
    exact Prod.ext (hφ (congrArg Prod.fst he)) (hφ (congrArg Prod.snd he))
  let g : W × W → ℝ≥0∞ := fun p ↦
    if H.Adj p.1 p.2 then ENNReal.ofReal ((f p.2 - f p.1) ^ 2) else 0
  unfold UnitTreeDirichlet.orientedEnergy
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ ∑' p : V × V, g (F p) := by
      apply tsum_le_tsum
      intro p
      by_cases hp : G.Adj p.1 p.2
      · simp [hp, g, F, hadj hp]
      · simp only [hp, ite_false]
        exact zero_le
    _ ≤ ∑' p : W × W, g p := tsum_comp_le_tsum_of_injective hF g

/-- Exact unoriented energy comparison, retaining infinite energies and the half factor. -/
theorem energy_le (φ : V → W) (hφ : Function.Injective φ)
    (hadj : ∀ {x y}, G.Adj x y → H.Adj (φ x) (φ y)) (f : W → ℝ) :
    UnitTreeDirichlet.energy G (f ∘ φ) ≤ UnitTreeDirichlet.energy H f := by
  rw [UnitTreeDirichlet.energy_eq_orientedEnergy,
    UnitTreeDirichlet.energy_eq_orientedEnergy]
  exact orientedEnergy_le G H φ hφ hadj f

end PAM.UnitNetworkEnergyEmbedding
