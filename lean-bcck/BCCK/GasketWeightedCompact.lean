module
public import BCCK.GasketWeightedMesh

/-! # The local exponential-weight bound passes to the exact compact energy -/

@[expose] public section
open Filter
open scoped ENNReal Topology
noncomputable section

namespace BCCK.GasketWeightedCompact
open GasketCompactSet GasketWeightedMesh

local notation "E" => GasketEnergyLimit.limitEnergy
local notation "e" => GasketEnergyLimit.energy

/-- Polarization at every finite depth uses the original renormalization. -/
def meshPair (n : ℕ) (f g : Plane → ℝ) : ℝ := (5/3:ℝ)^n * rawPair n f g

theorem meshPair_polar (n : ℕ) (f g : Plane → ℝ) :
    meshPair n f g = (e n (f+g)-e n (f-g))/4 := by
  rw [meshPair,rawPair_eq_polarization,GasketEnergyLimit.energy,GasketEnergyLimit.energy]
  ring

/-- Bilinear polarization of the two finite compact limiting energies. -/
def pair (f g : Plane → ℝ) : ℝ := ((E (f+g)).toReal-(E (f-g)).toReal)/4

theorem energy_tendsto (f : Plane → ℝ) (hf : E f ≠ ∞) :
    Tendsto (fun n : ℕ ↦ e n f) atTop (𝓝 ((E f).toReal)) := by
  have hm := tendsto_atTop_iSup (GasketEnergyLimit.extended_monotone f)
  have h := (ENNReal.tendsto_toReal hf).comp hm
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (GasketEnergyLimit.energy_nonneg _ _)] using h

theorem pair_tendsto (f g : Plane → ℝ) (hadd : E (f+g) ≠ ∞) (hsub : E (f-g) ≠ ∞) :
    Tendsto (fun n : ℕ ↦ meshPair n f g) atTop (𝓝 (pair f g)) := by
  simpa only [meshPair_polar,pair] using
    ((energy_tendsto (f+g) hadd).sub (energy_tendsto (f-g) hsub)).div_const 4

/-- The actual compact mixed-energy bound retains the weight's own energy. -/
theorem pair_lower (η M : ℝ) (ψ f : Plane → ℝ)
    (hM : 0 ≤ M) (hf : ∀ x ∈ compact, |f x| ≤ M)
    (hη : ∀ x ∈ compact, ∀ y ∈ compact, |η*(ψ x-ψ y)| ≤ 1)
    (hEf : E f ≠ ∞) (hEψ : E ψ ≠ ∞)
    (hplus : E (weighted (-η) ψ f + weighted η ψ f) ≠ ∞)
    (hminus : E (weighted (-η) ψ f - weighted η ψ f) ≠ ∞) :
    (E f).toReal-(2*Real.exp 1*η^2*M^2)*(E ψ).toReal ≤
      pair (weighted (-η) ψ f) (weighted η ψ f) := by
  let C := 2*Real.exp 1*η^2*M^2
  apply le_of_tendsto_of_tendsto
    ((energy_tendsto f hEf).sub ((energy_tendsto ψ hEψ).const_mul C))
    (pair_tendsto _ _ hplus hminus)
  apply Eventually.of_forall
  intro n
  have hm := mul_le_mul_of_nonneg_left (rawPair_lower n η M ψ f hM hf hη)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) n)
  change e n f-C*e n ψ ≤ meshPair n (weighted (-η) ψ f) (weighted η ψ f)
  have he : e n f-C*e n ψ =
      (5/3:ℝ)^n * (GasketEnergyLimit.rawEnergy n f-C*GasketEnergyLimit.rawEnergy n ψ) := by
    rw [GasketEnergyLimit.energy,GasketEnergyLimit.energy]
    ring
  rw [he,meshPair]
  exact hm

end BCCK.GasketWeightedCompact
