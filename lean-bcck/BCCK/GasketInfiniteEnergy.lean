module
public import BCCK.GasketEnergyLimit
public import BCCK.GasketInfinitePaths

/-! # Increasing resistance energies on the original one-sided infinite gasket -/

@[expose] public section
open Set Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergy
open GasketCompactSet GasketDilationSpace GasketAddresses GasketInfinitePaths
  GasketEnergyLimit

/-- The finite mesh energy only sees values on the actual compact carrier. -/
theorem raw_congr (n : ℕ) (f g : Plane → ℝ)
    (h : EqOn f g (compact : Set Plane)) : rawEnergy n f = rawEnergy n g := by
  induction n generalizing f g with
  | zero =>
    simp only [rawEnergy, GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy, h (GasketEdges.vertex_mem 0),
      h (GasketEdges.vertex_mem 1), h (GasketEdges.vertex_mem 2)]
  | succ n ih =>
    simp only [rawEnergy]
    apply Finset.sum_congr rfl
    intro i _
    exact ih _ _ (fun _ hx ↦ h (GasketEdges.map_mem i hx))

theorem limit_congr (f g : Plane → ℝ)
    (h : EqOn f g (compact : Set Plane)) : limitEnergy f = limitEnergy g := by
  simp only [limitEnergy,energy,raw_congr _ f g h]

/-- A plane extension used only to evaluate the literal cell polynomials. -/
def planeVersion (u : Space → ℝ) (x : Plane) : ℝ := by
  classical
  exact if hx : x ∈ carrier then u ⟨x,hx⟩ else 0

theorem planeVersion_at (u : Space → ℝ) (x : Space) : planeVersion u x.val = u x := by
  classical
  unfold planeVersion
  rw [dite_eq_left x.property]

/-- The restriction of the original function to the dilated compact copy, in compact coordinates. -/
def sample (u : Space → ℝ) (m : ℤ) (x : Plane) : ℝ :=
  planeVersion u (((2:ℝ)^m) • x)

theorem sample_at (u : Space → ℝ) (m : ℤ) (x : Compact) :
    sample u m x.val = u (dilation m (inclusion x)) :=
  planeVersion_at u (dilation m (inclusion x))

/-- Physical renormalization is the inverse of the compact cell refinement factor. -/
def onCopy (u : Space → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3/5:ℝ)^m) * limitEnergy (sample u m)

/-- The source infinite energy retains the extended supremum over all expanding copies. -/
def energy (u : Space → ℝ) : ℝ≥0∞ := ⨆ m : ℤ, onCopy u m

theorem sample_succ_zero (u : Space → ℝ) (m : ℤ) :
    sample u (m+1) ∘ GasketCompactSet.map 0 = sample u m := by
  funext x
  simp only [sample, Function.comp_apply, map_zero, ← mul_smul]
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_assoc,
    show (2:ℝ)*(1/2)=1 by norm_num,mul_one]

/-- The energy of the inner copy is dominated by the full energy of the next copy. -/
theorem onCopy_step (u : Space → ℝ) (m : ℤ) : onCopy u m ≤ onCopy u (m+1) := by
  have h : limitEnergy (sample u m) ≤
      ∑ i : Fin 3, limitEnergy (sample u (m+1) ∘ GasketCompactSet.map i) := by
    rw [← sample_succ_zero u m]
    exact Finset.single_le_sum
      (f := fun i : Fin 3 ↦ limitEnergy (sample u (m+1) ∘ GasketCompactSet.map i))
      (fun _ _ ↦ bot_le) (Finset.mem_univ 0)
  unfold onCopy
  rw [limitEnergy_selfsimilar (sample u (m+1)),← mul_assoc,
    ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num : (0:ℝ) ≤ 3/5) _),
    zpow_add₀ (by norm_num : (3/5:ℝ) ≠ 0),zpow_one,mul_assoc,
    show (3/5:ℝ)*(5/3)=1 by norm_num,mul_one]
  exact mul_le_mul' le_rfl h

theorem onCopy_monotone (u : Space → ℝ) : Monotone (onCopy u) :=
  monotone_int_of_le_succ (onCopy_step u)

/-- Integer indices give exactly the same supremum as the original expanding exhaustion. -/
theorem energy_eq_nat (u : Space → ℝ) : energy u = ⨆ m : ℕ, onCopy u (m:ℤ) := by
  apply le_antisymm
  · apply iSup_le
    intro m
    exact ((onCopy_monotone u) (Int.self_le_toNat m)).trans
      (le_iSup (fun n : ℕ ↦ onCopy u (n:ℤ)) m.toNat)
  · exact iSup_le fun m ↦ le_iSup (onCopy u) (m:ℤ)

theorem dilation_add (n m : ℤ) (x : Space) :
    dilation n (dilation m x) = dilation (m+n) x := by
  apply Subtype.ext
  change ((2:ℝ)^n) • (((2:ℝ)^m) • x.val) = ((2:ℝ)^(m+n)) • x.val
  rw [← mul_smul,mul_comm,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem sample_dilation (u : Space → ℝ) (m n : ℤ) :
    EqOn (sample (u ∘ dilation n) m) (sample u (m+n)) (compact : Set Plane) := by
  intro x hx
  let y : Compact := ⟨x,hx⟩
  change sample (u ∘ dilation n) m y.val = sample u (m+n) y.val
  rw [sample_at,sample_at,Function.comp_apply,dilation_add]

theorem onCopy_dilation (u : Space → ℝ) (m n : ℤ) :
    onCopy (u ∘ dilation n) m = ENNReal.ofReal ((5/3:ℝ)^n)*onCopy u (m+n) := by
  have h := limit_congr _ _ (sample_dilation u m n)
  unfold onCopy
  rw [h,← mul_assoc,← ENNReal.ofReal_mul (zpow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) _)]
  congr 2
  have he : (5/3:ℝ) = (3/5:ℝ)⁻¹ := by norm_num
  rw [he,inv_zpow,zpow_add₀ (by norm_num : (3/5:ℝ) ≠ 0),mul_left_comm,
    inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)),mul_one]

/-- Exact scaling for the original infinite energy, including every negative order and infinity. -/
theorem energy_dilation (u : Space → ℝ) (n : ℤ) :
    energy (u ∘ dilation n) = ENNReal.ofReal ((5/3:ℝ)^n)*energy u := by
  have h : (⨆ m : ℤ, onCopy u (m+n)) = ⨆ m : ℤ, onCopy u m := by
    apply le_antisymm
    · exact iSup_le fun m : ℤ ↦ le_iSup (onCopy u) (m+n)
    · apply iSup_le
      intro m
      have hk := le_iSup (fun k : ℤ ↦ onCopy u (k+n)) (m-n)
      rwa [sub_add_cancel] at hk
  simp only [energy,onCopy_dilation]
  rw [← ENNReal.mul_iSup,h]

/-- Composing with a scalar normal contraction decreases the actual infinite energy. -/
theorem energy_contraction (χ : ℝ → ℝ) (hχ : ∀ a b, |χ a-χ b| ≤ |a-b|) (u : Space → ℝ) :
    energy (χ ∘ u) ≤ energy u := by
  apply iSup_mono
  intro m
  have h : EqOn (sample (χ ∘ u) m) (χ ∘ sample u m) (compact : Set Plane) := by
    intro x hx
    let y : Compact := ⟨x,hx⟩
    change sample (χ ∘ u) m y.val = χ (sample u m y.val)
    rw [sample_at,sample_at,Function.comp_apply]
  unfold onCopy
  rw [limit_congr _ _ h]
  exact mul_le_mul' le_rfl (limitEnergy_contraction χ hχ _)

end BCCK.GasketInfiniteEnergy
