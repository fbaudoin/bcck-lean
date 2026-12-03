module
public import BCCK.GasketGlobalHarmonicWeight

/-! # Exact decomposition of each finite-copy energy into its physical unit cells -/

@[expose] public section
open Set Function
open scoped BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketPhysicalCellEnergy
open GasketDilationSpace GasketCompactSet GasketAddresses GasketSpatialCovers
open GasketContinuousEnergy GasketEnergyLimit GasketExactMeshInterpolation
open GasketGlobalHarmonicWeight

/-- At any depth, the original compact energy splits into the exact renormalized cell energies. -/
theorem limitEnergy_sum_words (n : ℕ) (f : Plane → ℝ) :
    limitEnergy f = (ENNReal.ofReal (5/3:ℝ))^n * ∑ v : Words n,
      limitEnergy (f ∘ word (extension v) n) := by
  classical
  induction n generalizing f with
  | zero => simp [word]
  | succ n ih =>
    rw [limitEnergy_selfsimilar]
    rw [show (∑ i : Fin 3, limitEnergy (f ∘ map i)) =
      ∑ i : Fin 3, (ENNReal.ofReal (5/3:ℝ))^n * ∑ v : Words n,
        limitEnergy ((f ∘ map i) ∘ word (extension v) n) by
      apply Finset.sum_congr rfl
      intro i _
      exact ih (f ∘ map i)]
    let C := ENNReal.ofReal (5/3:ℝ)
    let g (p : Fin 3 × Words n) :=
      limitEnergy ((f ∘ map p.1) ∘ word (extension p.2) n)
    have hg : (∑ p : Fin 3 × Words n, g p) = ∑ i : Fin 3, ∑ v : Words n, g (i,v) :=
      Fintype.sum_prod_type _
    change C * (∑ i : Fin 3, C^n * ∑ v : Words n, g (i,v)) =
      C^(n+1) * ∑ v : Words (n+1), limitEnergy (f ∘ word (extension v) (n+1))
    rw [← Finset.mul_sum,pow_succ',← mul_assoc,← hg]
    congr 1
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin 3))
    rintro ⟨i,v⟩
    change limitEnergy ((f ∘ map i) ∘ word (extension v) n) =
      limitEnergy (f ∘ word (extension (Fin.cons i v)) (n+1))
    rw [word_cons]
    rfl

/-- The original restriction of a continuous ambient function to one physical unit cell. -/
def restriction (f : C(Space,ℝ)) (n : ℕ) (v : Words n) : C(Compact,ℝ) :=
  ⟨f ∘ unitCell n v,f.continuous.comp (continuous_unitCell n v)⟩

theorem restriction_energy (f : C(Space,ℝ)) (n : ℕ) (v : Words n) :
    formEnergy (restriction f n v) =
      limitEnergy (GasketInfiniteEnergy.sample f (n:ℤ) ∘ word (extension v) n) := by
  unfold formEnergy
  apply GasketInfiniteEnergy.limit_congr
  intro z hz
  let u : Compact := ⟨z,hz⟩
  have ha := planeVersion_at (restriction f n v) u
  have hb := GasketInfiniteEnergy.sample_at f (n:ℤ)
    ⟨word (extension v) n z,word_mem (extension v) n hz⟩
  exact ha.trans hb.symm

/-- In a physical unit-cell partition of an actual expanding copy, the renormalization cancels. -/
theorem onCopy_eq_sum (f : C(Space,ℝ)) (n : ℕ) :
    GasketInfiniteEnergy.onCopy f (n:ℤ) =
      ∑ v : Words n, formEnergy (restriction f n v) := by
  unfold GasketInfiniteEnergy.onCopy
  rw [limitEnergy_sum_words n, zpow_natCast, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/5)]
  simp_rw [← restriction_energy]
  rw [← mul_assoc,← mul_pow,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/5:ℝ)*(5/3) = 1 by norm_num,ENNReal.ofReal_one,one_pow,one_mul]

/-- The global form is exactly the increasing limit of the original finite physical cell sums. -/
theorem energy_eq_iSup_sum (f : C(Space,ℝ)) :
    GasketInfiniteEnergy.energy f = ⨆ n : ℕ, ∑ v : Words n, formEnergy (restriction f n v) := by
  rw [GasketInfiniteEnergy.energy_eq_nat]
  simp_rw [onCopy_eq_sum]

end BCCK.GasketPhysicalCellEnergy
