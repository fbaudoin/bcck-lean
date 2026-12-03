module
public import BCCK.GasketHarmonicApproximation
public import BCCK.GasketCellNeighborhood

/-! # Harmonic interpolation with the exact finite mesh energy -/

@[expose] public section
open Set Function
open scoped BigOperators ENNReal
noncomputable section

namespace BCCK.GasketExactMeshInterpolation
open GasketCompactSet GasketCellGluing GasketMeshWords GasketCellResistance
  GasketAddresses GasketContinuousEnergy GasketInterpolants GasketHarmonicApproximation
  GasketEnergyLimit GasketSpatialCovers

/-- Interpolation with the literal finite renormalized energy and the range of every cell. -/
theorem exists_interpolation (n : ℕ) (f : Plane → ℝ) :
    ∃ v : Interpolant f,
      formEnergy v.value = ENNReal.ofReal (GasketEnergyLimit.energy n f) ∧
      ∀ w : List (Fin 3), w.length = n → ∀ z : Compact,
        v.value (cellWord w z) ∈ Icc (low (f ∘ GasketCellResistance.cellMap w))
          (high (f ∘ GasketCellResistance.cellMap w)) := by
  induction n generalizing f with
  | zero =>
    have hb (j : Fin 3) : f (vertex j) ∈ Icc (low f) (high f) := by
      fin_cases j <;> simp [low,high]
    obtain ⟨u,hcorner,hrange,he⟩ := GasketCompactHarmonic.exists_minimizer
      (fun j ↦ f (vertex j)) (low f) (high f) hb
    refine ⟨⟨u,hcorner⟩,?_,?_⟩
    · simpa only [GasketEnergyLimit.energy,pow_zero,one_mul,rawEnergy,
        GasketCellEnergy.boundaryEnergy] using he
    · intro w hw z
      have hx := List.length_eq_zero_iff.mp hw
      subst w
      exact hrange z
  | succ n ih =>
    choose v henergy hrange using fun i : Fin 3 ↦ ih (f ∘ map i)
    refine ⟨refine f v,?_,?_⟩
    · rw [refine_energy,energy_succ,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/3),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ energy_nonneg n (f ∘ map i))]
      simp only [henergy]
    · intro w hw z
      cases w with
      | nil => simp at hw
      | cons i w =>
        have hw' : w.length = n := Nat.succ.inj hw
        have h := hrange i w hw' z
        change glue (fun j ↦ (v j).value) (childCompatible f v)
          (GasketCellGluing.cell i (cellWord w z)) ∈ _
        rw [glue_cell]
        exact h

theorem extension_fin {n : ℕ} (w : Words n) (i : Fin n) : extension w i = w i := by
  simp only [extension,dite_eq_left i.isLt]

theorem word_cons (n : ℕ) (i : Fin 3) (w : Words n) :
    word (extension (Fin.cons i w)) (n+1) =
      map i ∘ word (extension w) n := by
  rw [← GasketMeshWords.ofFn_word, ← GasketMeshWords.ofFn_word, List.ofFn_succ]
  simp only [extension_fin,Fin.cons_zero,Fin.cons_succ,GasketCellResistance.cellMap]

/-- The finite energy is the sum over the original address words of this depth. -/
theorem raw_energy_sum_words (n : ℕ) (f : Plane → ℝ) :
    rawEnergy n f = ∑ w : Words n,
      GasketCellEnergy.boundaryEnergy (f ∘ word (extension w) n) := by
  classical
  induction n generalizing f with
  | zero => simp [rawEnergy,word]
  | succ n ih =>
    rw [rawEnergy]
    simp_rw [ih]
    let g (p : Fin 3 × Words n) :=
      GasketCellEnergy.boundaryEnergy ((f ∘ map p.1) ∘ word (extension p.2) n)
    have hg : (∑ p : Fin 3 × Words n, g p) = ∑ i : Fin 3, ∑ w : Words n, g (i,w) :=
      Fintype.sum_prod_type _
    change (∑ i : Fin 3, ∑ w : Words n, g (i,w)) = _
    rw [← hg]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin 3))
    rintro ⟨i,w⟩
    change GasketCellEnergy.boundaryEnergy ((f ∘ map i) ∘ word (extension w) n) =
      GasketCellEnergy.boundaryEnergy (f ∘ word (extension (Fin.cons i w)) (n+1))
    rw [word_cons]
    rfl

end BCCK.GasketExactMeshInterpolation
