module
public import BCCK.GasketEnergyHilbertComplete
public import BCCK.ClosedFormAssociation

/-! # Normal contractions for the actual gasket form -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyMarkov
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
  GasketEnergyLinearDomain GasketInfiniteEnergyDomain

local notation "D" => Domain
local notation "E" => GasketInfiniteEnergy.energy

theorem contract_memLp (χ : ℝ → ℝ) (hχ : LipschitzWith 1 χ) (h0 : χ 0 = 0) (u : D) :
    MemLp (χ ∘ profiles (toSubmodule u)) 2 normalized := by
  let v := profiles (toSubmodule u)
  obtain ⟨hm,hc,_,_⟩ := representative_spec (toSubmodule u)
  refine hm.mono (hχ.continuous.comp hc).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  have h := hχ.dist_le_mul (v x) 0
  change ‖χ (v x)‖ ≤ ‖v x‖
  simpa only [h0,NNReal.coe_one,one_mul,dist_zero_right] using h

theorem contract_energy_le (χ : ℝ → ℝ) (hχ : LipschitzWith 1 χ) (u : D) :
    E (χ ∘ profiles (toSubmodule u)) ≤ E (profiles (toSubmodule u)) :=
  GasketInfiniteEnergy.energy_contraction χ (fun a b ↦ by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hχ.dist_le_mul a b) _

/-- The original normalized L² class after applying an arbitrary normal contraction. -/
def contract (χ : ℝ → ℝ) (hχ : LipschitzWith 1 χ) (h0 : χ 0 = 0) (u : D) : D := by
  let v := χ ∘ profiles (toSubmodule u)
  let hv := contract_memLp χ hχ h0 u
  have hc := hχ.continuous.comp (representative_spec (toSubmodule u)).choose_spec.1
  have he := (contract_energy_le χ hχ u).trans_lt (quadratic_finite (toSubmodule u))
  exact ⟨hv.toLp v,⟨v,hv,hc,he,rfl⟩⟩

theorem profile_contract (χ : ℝ → ℝ) (hχ : LipschitzWith 1 χ) (h0 : χ 0 = 0) (u : D) :
    profiles (toSubmodule (contract χ hχ h0 u)) = χ ∘ profiles (toSubmodule u) := by
  let v := toSubmodule (contract χ hχ h0 u)
  obtain ⟨hm,hc,_,he⟩ := representative_spec v
  exact representative_unique _ _ hc
    (hχ.continuous.comp (representative_spec (toSubmodule u)).choose_spec.1)
    hm (contract_memLp χ hχ h0 u) he

/-- Normal contractions decrease the actual unshifted Dirichlet energy. -/
theorem contraction_energy (χ : ℝ → ℝ) (hχ : LipschitzWith 1 χ) (h0 : χ 0 = 0) (u : D) :
    ClosedFormAssociation.energy inclusion (contract χ hχ h0 u) (contract χ hχ h0 u) ≤
      ClosedFormAssociation.energy inclusion u u := by
  rw [ClosedFormAssociation.energy,ClosedFormAssociation.energy,original_energy,original_energy,
    GasketBilinearEnergy.diagonal,GasketBilinearEnergy.diagonal]
  apply ENNReal.toReal_mono (quadratic_finite _).ne
  change E (profiles (toSubmodule (contract χ hχ h0 u))) ≤ E (profiles (toSubmodule u))
  rw [profile_contract]
  exact GasketInfiniteEnergy.energy_contraction χ (fun a b ↦ by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hχ.dist_le_mul a b) _

theorem unit_truncation (u : D) :
    ∃ v : D, profiles (toSubmodule v) = (fun x ↦ max 0 (min
      (profiles (toSubmodule u) x) 1)) ∧
      ClosedFormAssociation.energy inclusion v v ≤ ClosedFormAssociation.energy inclusion u u := by
  let χ (r : ℝ) := max 0 (min r 1)
  have hχ : LipschitzWith 1 χ := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const 1).const_max 0
  have h0 : χ 0 = 0 := by norm_num [χ]
  exact ⟨contract χ hχ h0 u, profile_contract χ hχ h0 u, contraction_energy χ hχ h0 u⟩

end BCCK.GasketEnergyMarkov
