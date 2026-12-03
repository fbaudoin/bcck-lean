module
public import BCCK.GasketCompactHarmonicOrthogonal

/-! # The finite compact energy pairing on the original test functions -/

@[expose] public section
open Filter
open scoped ENNReal Topology
noncomputable section

namespace BCCK.GasketCompactPair
open GasketCompactSet GasketWeightedCompact GasketEnergyLimit

local notation "E" => GasketEnergyLimit.limitEnergy
local notation "e" => GasketEnergyLimit.energy

theorem finite_add_sub (f g : Plane → ℝ) (hf : E f < ∞) (hg : E g < ∞) :
    E (f+g) < ∞ ∧ E (f-g) < ∞ := by
  have h : E (f+g)+E (f-g) < ∞ := by
    rw [GasketInfiniteEnergyQuadratic.compact_parallelogram]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf,ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg⟩
  exact ⟨le_self_add.trans_lt h,le_add_self.trans_lt h⟩

theorem meshPair_eq_half_polar (n : ℕ) (f g : Plane → ℝ) :
    meshPair n f g = QuadraticMap.polar (GasketFiniteQuadratic.mesh n) f g / 2 := by
  let Q := GasketFiniteQuadratic.mesh n
  have h1 := QuadraticMap.map_add Q f g
  have h2 := QuadraticMap.map_add Q f (-g)
  rw [QuadraticMap.polar_neg_right,QuadraticMap.map_neg] at h2
  simp only [Q,GasketFiniteQuadratic.mesh_eq] at h1 h2
  rw [meshPair_polar,show f-g=f + -g from sub_eq_add_neg f g]
  linarith

theorem pair_limit (f g : Plane → ℝ) (hf : E f < ∞) (hg : E g < ∞) :
    Tendsto (fun n : ℕ ↦ meshPair n f g) atTop (𝓝 (pair f g)) :=
  pair_tendsto _ _ (finite_add_sub f g hf hg).1.ne (finite_add_sub f g hf hg).2.ne

theorem add_left (f g h : Plane → ℝ) (hf : E f < ∞) (hg : E g < ∞) (hh : E h < ∞) :
    pair (f+g) h = pair f h+pair g h := by
  apply tendsto_nhds_unique (pair_limit _ _ (finite_add_sub f g hf hg).1 hh)
  apply ((pair_limit _ _ hf hh).add (pair_limit _ _ hg hh)).congr
  intro n
  simp only [meshPair_eq_half_polar,QuadraticMap.polar_add_left]
  ring

theorem diagonal (f : Plane → ℝ) (hf : E f < ∞) : pair f f = (E f).toReal := by
  apply tendsto_nhds_unique (pair_limit _ _ hf hf)
  apply (energy_tendsto f hf.ne).congr
  intro n
  rw [meshPair_eq_half_polar,QuadraticMap.polar_self,GasketFiniteQuadratic.mesh_eq]
  simp

theorem zero_right (f : Plane → ℝ) : pair f 0 = 0 := by
  simp [pair]

theorem pair_congr (f g f' g' : Plane → ℝ)
    (hf : Set.EqOn f f' (compact : Set Plane)) (hg : Set.EqOn g g' (compact : Set Plane)) :
    pair f g = pair f' g' := by
  unfold pair
  have h₁ : E (f+g) = E (f'+g') := GasketInfiniteEnergy.limit_congr _ _
    (fun x hx ↦ congrArg₂ (· + ·) (hf hx) (hg hx))
  have h₂ : E (f-g) = E (f'-g') := GasketInfiniteEnergy.limit_congr _ _
    (fun x hx ↦ congrArg₂ (· - ·) (hf hx) (hg hx))
  rw [h₁,h₂]

end BCCK.GasketCompactPair
