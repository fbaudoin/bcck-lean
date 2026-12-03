module
public import BCCK.GasketEnergyCutoffs

/-! # Bounded products for the actual gasket energy -/

@[expose] public section
open Filter Function
open Set hiding inclusion
open scoped BigOperators ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyProducts
open GasketCompactSet GasketAddresses GasketDilationSpace GasketEnergyLimit

local notation "S" => GasketInfiniteEnergy.sample
local notation "E" => GasketInfiniteEnergy.energy

private theorem edge_product_sq (f₀ f₁ g₀ g₁ A B : ℝ)
    (hA : |f₀| ≤ A) (hB : |g₁| ≤ B) :
    (f₀*g₀-f₁*g₁)^2 ≤ 2*(A^2*(g₀-g₁)^2+B^2*(f₀-f₁)^2) := by
  have hA' : f₀^2 ≤ A^2 := (sq_le_sq).mpr (hA.trans (le_abs_self A))
  have hB' : g₁^2 ≤ B^2 := (sq_le_sq).mpr (hB.trans (le_abs_self B))
  have ha := mul_le_mul_of_nonneg_right hA' (sq_nonneg (g₀-g₁))
  have hb := mul_le_mul_of_nonneg_right hB' (sq_nonneg (f₀-f₁))
  have hsq := sq_nonneg (f₀*(g₀-g₁)-g₁*(f₀-f₁))
  nlinarith

/-- The literal finite energy controls products of functions on the compact gasket. -/
theorem raw_product (n : ℕ) (f g : Plane → ℝ) (A B : ℝ)
    (hA : ∀ x ∈ (compact : Set Plane), |f x| ≤ A)
    (hB : ∀ x ∈ (compact : Set Plane), |g x| ≤ B) :
    rawEnergy n (f*g) ≤ 2*(A^2*rawEnergy n g+B^2*rawEnergy n f) := by
  induction n generalizing f g with
  | zero =>
    have h (j k : Fin 3) := edge_product_sq (f (vertex j)) (f (vertex k))
      (g (vertex j)) (g (vertex k)) A B (hA _ (GasketEdges.vertex_mem j))
      (hB _ (GasketEdges.vertex_mem k))
    simp only [rawEnergy,GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy,Pi.mul_apply]
    nlinarith only [h 0 1,h 0 2,h 1 2]
  | succ n ih =>
    simp only [rawEnergy,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact ih (f ∘ map i) (g ∘ map i)
      (fun x hx ↦ hA _ (GasketEdges.map_mem i hx))
      (fun x hx ↦ hB _ (GasketEdges.map_mem i hx))

private theorem limit_product (f g : Plane → ℝ) (A B : ℝ)
    (hA : ∀ x ∈ (compact : Set Plane), |f x| ≤ A)
    (hB : ∀ x ∈ (compact : Set Plane), |g x| ≤ B) :
    limitEnergy (f*g) ≤ 2*(ENNReal.ofReal (A^2)*limitEnergy g+
      ENNReal.ofReal (B^2)*limitEnergy f) := by
  apply iSup_le
  intro n
  have H := mul_le_mul_of_nonneg_left (raw_product n f g A B hA hB)
    (pow_nonneg (show (0:ℝ) ≤ 5/3 by norm_num) n)
  have h : energy n (f*g) ≤ 2*(A^2*energy n g+B^2*energy n f) := by
    simpa only [energy,left_distrib,mul_left_comm ((5/3:ℝ)^n)] using H
  calc
    _ ≤ ENNReal.ofReal (2*(A^2*energy n g+B^2*energy n f)) := ENNReal.ofReal_le_ofReal h
    _ = 2*(ENNReal.ofReal (A^2)*ENNReal.ofReal (energy n g)+
          ENNReal.ofReal (B^2)*ENNReal.ofReal (energy n f)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (energy_nonneg _ _))
          (mul_nonneg (sq_nonneg _) (energy_nonneg _ _)),
        ENNReal.ofReal_mul (sq_nonneg A),ENNReal.ofReal_mul (sq_nonneg B)]
      norm_num
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' le_rfl (energy_le_limit n g)) (mul_le_mul' le_rfl (energy_le_limit n f)))

/-- The global literal energy of a bounded product satisfies the ordinary
Leibniz energy bound with the exact component energies. -/
theorem energy_product (u v : Space → ℝ) (A B : ℝ)
    (hA : ∀ x, |u x| ≤ A) (hB : ∀ x, |v x| ≤ B) :
    E (u*v) ≤ 2*(ENNReal.ofReal (A^2)*E v+ENNReal.ofReal (B^2)*E u) := by
  change ⨆ m : ℤ, GasketInfiniteEnergy.onCopy (u*v) m ≤ _
  apply iSup_le
  intro m
  have he : limitEnergy (S (u*v) m) = limitEnergy (S u m * S v m) := by
    apply GasketInfiniteEnergy.limit_congr
    intro x hx
    let y : Compact := ⟨x,hx⟩
    change S (u*v) m y.val = S u m y.val * S v m y.val
    rw [GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at,GasketInfiniteEnergy.sample_at]
    rfl
  have hSu (x : Plane) (hx : x ∈ (compact : Set Plane)) : |S u m x| ≤ A := by
    have h := GasketInfiniteEnergy.sample_at u m (⟨x,hx⟩ : Compact)
    rw [show S u m x = _ from h]
    exact hA _
  have hSv (x : Plane) (hx : x ∈ (compact : Set Plane)) : |S v m x| ≤ B := by
    have h := GasketInfiniteEnergy.sample_at v m (⟨x,hx⟩ : Compact)
    rw [show S v m x = _ from h]
    exact hB _
  let a := ENNReal.ofReal ((3/5:ℝ)^m)
  have hm : GasketInfiniteEnergy.onCopy (u*v) m ≤
      2*(ENNReal.ofReal (A^2)*GasketInfiniteEnergy.onCopy v m+
        ENNReal.ofReal (B^2)*GasketInfiniteEnergy.onCopy u m) := by
    unfold GasketInfiniteEnergy.onCopy
    rw [he]
    change a * limitEnergy (S u m * S v m) ≤ _
    calc
      _ ≤ a * (2*(ENNReal.ofReal (A^2)*limitEnergy (S v m)+
          ENNReal.ofReal (B^2)*limitEnergy (S u m))) :=
        mul_le_mul' le_rfl (limit_product (S u m) (S v m) A B hSu hSv)
      _ = _ := by change _ = 2*(_*(a*_)+_* (a*_)); ring
  exact hm.trans (mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' le_rfl (le_iSup (GasketInfiniteEnergy.onCopy v) m))
    (mul_le_mul' le_rfl (le_iSup (GasketInfiniteEnergy.onCopy u) m))))

end BCCK.GasketEnergyProducts
