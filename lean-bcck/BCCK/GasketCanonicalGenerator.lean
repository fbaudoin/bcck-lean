module
public import BCCK.GasketCanonicalSemigroup

/-! # Self-adjointness and sign of the original gasket generator -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalGenerator
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert

local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "hd" => GasketRegularDirichletForm.dense_inclusion

/-- The closed generator with its original proper domain in normalized L². -/
abbrev generator : H →ₗ.[ℝ] H := ClosedFormResolvent.generator j hd

theorem selfAdjoint : IsSelfAdjoint generator :=
  SymmetricResolventOperator.isSelfAdjoint_operator
    (ClosedFormResolvent.resolvent j) (ClosedFormResolvent.injective j hd)
    (ClosedFormResolvent.positive j).inner_left_eq_inner_right

theorem nonpositive (f : generator.domain) : inner ℝ (generator f) (f : H) ≤ 0 := by
  have hgraph := (ClosedFormResolvent.weak_graph j hd _ _).mp (generator.mem_graph f)
  obtain ⟨u,hu,he⟩ := hgraph
  have h := he u
  rw [hu] at h
  linarith [ClosedFormAssociation.energy_nonneg j ambient_norm_le u]

end BCCK.GasketCanonicalGenerator
