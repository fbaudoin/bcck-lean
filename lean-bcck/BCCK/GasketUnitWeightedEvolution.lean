module
public import BCCK.GasketUnitMixedEnergy
public import BCCK.AssociatedWeightedEvolution
public import BCCK.GasketCanonicalSemigroup

/-! # Uniform weighted contraction of the canonical gasket semigroup -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitWeightedEvolution
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketExponentialMultiplier GasketUnitMixedEnergy

local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "T" => GasketCanonicalSemigroup.operator

theorem exists_weighted_bound :
    ∃ η ω : ℝ, 0 < η ∧ 0 ≤ ω ∧ ∀ (x : Space) (L : ℝ) (hL : 0 ≤ L) (t : ℝ≥0) (f : H),
      ‖operator (capped x L) L (fun y ↦ capped_bound x y hL) η (T t f)‖ ≤
        Real.exp (ω*t)*‖operator (capped x L) L (fun y ↦ capped_bound x y hL) η f‖ := by
  obtain ⟨η,ω,hη,hω,h⟩ := exists_mixed_bound
  refine ⟨η,ω,hη,hω,fun x L hL t f ↦ ?_⟩
  let ψ := capped x L
  let hb := fun y ↦ capped_bound x y hL
  let hE := capped_finite x L
  let W := operator ψ L hb η
  let w := onForm ψ L hL hb hE η
  have hw (u : Domain) : inclusion (w u) = W (inclusion u) := rfl
  have hm (u : Domain) : -(ω * ‖W (inclusion u)‖^2) ≤
      ClosedFormAssociation.energy inclusion u (w (w u)) := by
    have hu := h x L hL (w u)
    change -(ω * ‖inclusion (w u)‖^2) ≤ ClosedFormAssociation.energy inclusion
      (onForm ψ L hL hb hE (-η) (w u)) (w (w u)) at hu
    rw [hw,show onForm ψ L hL hb hE (-η) (w u) = u from
      cancel_onForm ψ L hL hb hE η u] at hu
    exact hu
  exact AssociatedWeightedEvolution.norm_le inclusion ambient_norm_le
    GasketRegularDirichletForm.dense_inclusion W w (symmetric ψ L hb η) hw ω hm t f

end BCCK.GasketUnitWeightedEvolution
