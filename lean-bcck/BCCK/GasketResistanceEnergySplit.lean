module

public import BCCK.GasketInfiniteEnergyQuadratic

/-! # Splitting a profile at a level decreases the total gasket energy -/

@[expose] public section

open Set
open scoped ENNReal

noncomputable section

namespace BCCK.GasketResistanceEnergySplit

open GasketCompactSet GasketInfiniteEnergy GasketDilationSpace GasketAddresses

private theorem edge (a b s : ℝ) :
    (min a s - min b s) ^ 2 + (max a s - max b s) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a s with ha | ha <;> rcases le_total b s with hb | hb
  · simp [min_eq_left ha, min_eq_left hb, max_eq_right ha, max_eq_right hb]
  · rw [min_eq_left ha, min_eq_right hb, max_eq_right ha, max_eq_left hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [min_eq_right ha, min_eq_left hb, max_eq_left ha, max_eq_right hb]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · simp [min_eq_right ha, min_eq_right hb, max_eq_left ha, max_eq_left hb]

private theorem raw_le (n : ℕ) (u : Plane → ℝ) (s : ℝ) :
    GasketEnergyLimit.rawEnergy n (fun x ↦ min (u x) s) +
      GasketEnergyLimit.rawEnergy n (fun x ↦ max (u x) s) ≤
      GasketEnergyLimit.rawEnergy n u := by
  induction n generalizing u with
  | zero =>
    dsimp [GasketEnergyLimit.rawEnergy, GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy]
    linarith [edge (u (vertex 0)) (u (vertex 1)) s, edge (u (vertex 0)) (u (vertex 2)) s,
      edge (u (vertex 1)) (u (vertex 2)) s]
  | succ n ih =>
    simp only [GasketEnergyLimit.rawEnergy, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ ↦ ih (u ∘ map i))

private theorem extended_le (u : Plane → ℝ) (s : ℝ) :
    GasketEnergyLimit.limitEnergy (fun x ↦ min (u x) s) +
      GasketEnergyLimit.limitEnergy (fun x ↦ max (u x) s) ≤
      GasketEnergyLimit.limitEnergy u := by
  let f : Plane → ℝ := fun x ↦ min (u x) s
  let g : Plane → ℝ := fun x ↦ max (u x) s
  have mon (v : Plane → ℝ) : Monotone (fun n ↦ ENNReal.ofReal (GasketEnergyLimit.energy n v)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (GasketEnergyLimit.energy_monotone v h)
  change GasketEnergyLimit.limitEnergy f + GasketEnergyLimit.limitEnergy g ≤ _
  simp only [GasketEnergyLimit.limitEnergy]
  rw [ENNReal.iSup_add_iSup_of_monotone (mon f) (mon g)]
  apply iSup_mono
  intro n
  rw [← ENNReal.ofReal_add (GasketEnergyLimit.energy_nonneg n f) (GasketEnergyLimit.energy_nonneg n g)]
  apply ENNReal.ofReal_le_ofReal
  simp only [GasketEnergyLimit.energy, ← mul_add]
  exact mul_le_mul_of_nonneg_left (raw_le n u s) (by positivity)

/-- Both pieces use the original quadratic cell energy. Their summed energy
is bounded by the original energy at every level and on the infinite gasket. -/
theorem split_le (u : Space → ℝ) (s : ℝ) :
    energy (fun x ↦ min (u x) s) + energy (fun x ↦ max (u x) s) ≤ energy u := by
  let f : Space → ℝ := fun x ↦ min (u x) s
  let g : Space → ℝ := fun x ↦ max (u x) s
  change energy f + energy g ≤ energy u
  simp only [energy_eq_nat]
  have hfmono : Monotone (fun m : ℕ ↦ onCopy f (m : ℤ)) :=
    (onCopy_monotone f).comp Nat.mono_cast
  have hgmono : Monotone (fun m : ℕ ↦ onCopy g (m : ℤ)) :=
    (onCopy_monotone g).comp Nat.mono_cast
  rw [ENNReal.iSup_add_iSup_of_monotone hfmono hgmono]
  apply iSup_mono
  intro m
  have hf : EqOn (sample f m) (fun x ↦ min (sample u m x) s) (compact : Set Plane) := by
    intro x hx
    let z : Compact := ⟨x, hx⟩
    change sample f m z.val = min (sample u m z.val) s
    rw [sample_at, sample_at]
  have hg : EqOn (sample g m) (fun x ↦ max (sample u m x) s) (compact : Set Plane) := by
    intro x hx
    let z : Compact := ⟨x, hx⟩
    change sample g m z.val = max (sample u m z.val) s
    rw [sample_at, sample_at]
  simp only [onCopy, limit_congr _ _ hf, limit_congr _ _ hg, ← mul_add]
  exact mul_le_mul' le_rfl (extended_le (sample u m) s)

end BCCK.GasketResistanceEnergySplit
