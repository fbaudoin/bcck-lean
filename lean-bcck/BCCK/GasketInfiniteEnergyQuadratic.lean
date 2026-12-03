module
public import BCCK.GasketInfiniteEnergy

/-! # Quadratic identities of the literal infinite gasket energy -/

@[expose] public section
open Set Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyQuadratic
open GasketCompactSet GasketDilationSpace GasketAddresses GasketEnergyLimit

local notation "E" => GasketInfiniteEnergy.energy
local notation "S" => GasketInfiniteEnergy.sample
local notation "Q" => GasketInfiniteEnergy.onCopy

private theorem sup_pair {J : Type*} [Preorder J] [IsDirectedOrder J]
    {f g : J → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    2 * (⨆ j, f j) + 2 * (⨆ j, g j) = ⨆ j, 2 * f j + 2 * g j := by
  simp only [ENNReal.mul_iSup]
  apply ENNReal.iSup_add_iSup_of_monotone
  · intro i j hij
    exact mul_le_mul' le_rfl (hf hij)
  · intro i j hij
    exact mul_le_mul' le_rfl (hg hij)

/-- The actual compact limit obeys the extended parallelogram law. -/
theorem compact_parallelogram (f g : Plane → ℝ) :
    limitEnergy (f+g) + limitEnergy (f-g) = 2*limitEnergy f + 2*limitEnergy g := by
  unfold limitEnergy
  rw [ENNReal.iSup_add_iSup_of_monotone (extended_monotone (f+g)) (extended_monotone (f-g)),
    sup_pair (extended_monotone f) (extended_monotone g)]
  apply iSup_congr
  intro n
  have h : energy n (f+g) + energy n (f-g) = 2*energy n f + 2*energy n g := by
    simp only [energy, ← mul_add]
    rw [show rawEnergy n (f+g) + rawEnergy n (f-g) =
      2*rawEnergy n f + 2*rawEnergy n g from rawEnergy_parallelogram n f g]
    ring
  rw [← ENNReal.ofReal_add (energy_nonneg n _) (energy_nonneg n _),h,
    ENNReal.ofReal_add (by positivity [energy_nonneg n f]) (by positivity [energy_nonneg n g]),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

private theorem sample_add (u v : Space → ℝ) (m : ℤ) :
    EqOn (S (u+v) m) (S u m + S v m) (compact : Set Plane) := by
  intro x hx
  let y : Compact := ⟨x,hx⟩
  change S (u+v) m y.val = S u m y.val + S v m y.val
  rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
  rfl

private theorem sample_sub (u v : Space → ℝ) (m : ℤ) :
    EqOn (S (u-v) m) (S u m - S v m) (compact : Set Plane) := by
  intro x hx
  let y : Compact := ⟨x,hx⟩
  change S (u-v) m y.val = S u m y.val - S v m y.val
  rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
  rfl

theorem onCopy_parallelogram (u v : Space → ℝ) (m : ℤ) :
    Q (u+v) m + Q (u-v) m = 2*Q u m + 2*Q v m := by
  unfold GasketInfiniteEnergy.onCopy
  rw [← mul_add,GasketInfiniteEnergy.limit_congr _ _ (sample_add u v m),
    GasketInfiniteEnergy.limit_congr _ _ (sample_sub u v m),compact_parallelogram,mul_add]
  rw [mul_left_comm _ 2,mul_left_comm _ 2]

/-- The infinite supremum remains quadratic even in the extended range. -/
theorem energy_parallelogram (u v : Space → ℝ) :
    E (u+v) + E (u-v) = 2*E u + 2*E v := by
  unfold GasketInfiniteEnergy.energy
  rw [ENNReal.iSup_add_iSup_of_monotone (GasketInfiniteEnergy.onCopy_monotone (u+v))
    (GasketInfiniteEnergy.onCopy_monotone (u-v)),
    sup_pair (GasketInfiniteEnergy.onCopy_monotone u) (GasketInfiniteEnergy.onCopy_monotone v)]
  exact iSup_congr (onCopy_parallelogram u v)

theorem energy_add_le (u v : Space → ℝ) :
    E (u+v) ≤ 2*E u + 2*E v :=
  le_add_right le_rfl |>.trans_eq (energy_parallelogram u v)

theorem energy_smul (a : ℝ) (u : Space → ℝ) :
    E (a • u) = ENNReal.ofReal (a^2)*E u := by
  have h (m : ℤ) : Q (a • u) m = ENNReal.ofReal (a^2)*Q u m := by
    have he : EqOn (S (a • u) m) (fun x ↦ a*S u m x) (compact : Set Plane) := by
      intro x hx
      let y : Compact := ⟨x,hx⟩
      change S (a • u) m y.val = a * S u m y.val
      rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
      rfl
    unfold GasketInfiniteEnergy.onCopy
    rw [GasketInfiniteEnergy.limit_congr _ _ he,limitEnergy_smul,mul_left_comm]
  simp only [GasketInfiniteEnergy.energy,h,ENNReal.mul_iSup]

theorem energy_const (c : ℝ) : E (fun _ ↦ c) = 0 := by
  have h (m : ℤ) : Q (fun _ ↦ c) m = 0 := by
    have he : EqOn (S (fun _ ↦ c) m) (fun _ ↦ c) (compact : Set Plane) := by
      intro x hx
      exact GasketInfiniteEnergy.sample_at (fun _ ↦ c) m ⟨x,hx⟩
    unfold GasketInfiniteEnergy.onCopy
    rw [GasketInfiniteEnergy.limit_congr _ _ he,limitEnergy_const,mul_zero]
  simp only [GasketInfiniteEnergy.energy,h,iSup_const]

end BCCK.GasketInfiniteEnergyQuadratic
