module
public import BCCK.GasketExactMeshInterpolation
public import BCCK.GasketLocalResistance

/-! # A bounded-energy cutoff around an original finite cell -/

@[expose] public section
open Set Function
open scoped BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCompactCellCutoff
open GasketCompactSet GasketCellGluing GasketMeshWords GasketAddresses
  GasketContinuousEnergy GasketEnergyLimit GasketSpatialCovers
  GasketHarmonicApproximation GasketExactMeshInterpolation
open GasketDilationSpace GasketInfinitePaths GasketIntrinsicMetric

/-- The interpolation data assign one precisely to the three chosen cell corners. -/
def data (n : ℕ) (v : Words n) (z : Plane) : ℝ := by
  classical
  exact if ∃ i : Fin 3, word (extension v) n (vertex i) = z then 1 else 0

private theorem data_range (n : ℕ) (v : Words n) (z : Plane) :
    data n v z ∈ Icc (0:ℝ) 1 := by
  unfold data
  split <;> norm_num

theorem data_chosen (n : ℕ) (v : Words n) (i : Fin 3) :
    data n v (word (extension v) n (vertex i)) = 1 := by
  unfold data
  rw [ite_eq_left ⟨i,rfl⟩]

private theorem data_active (n : ℕ) (v w : Words n) (i : Fin 3)
    (h : data n v (word (extension w) n (vertex i)) ≠ 0) :
    ∃ k : Fin 3, cellMap n v (corner k) = cellMap n w (corner i) := by
  unfold data at h
  split at h
  · rename_i hb
    obtain ⟨k,hk⟩ := hb
    exact ⟨k,Subtype.ext hk⟩
  · exact False.elim (h rfl)

private theorem data_range_energy (n : ℕ) (v w : Words n) :
    GasketCellEnergy.boundaryEnergy (data n v ∘ word (extension w) n) ≤ 3 := by
  have h (i k : Fin 3) :
      (data n v (word (extension w) n (vertex i)) -
        data n v (word (extension w) n (vertex k)))^2 ≤ 1 := by
    have hi := data_range n v (word (extension w) n (vertex i))
    have hk := data_range n v (word (extension w) n (vertex k))
    have hl : |data n v (word (extension w) n (vertex i)) -
        data n v (word (extension w) n (vertex k))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hi.1,hk.2],by linarith [hi.2,hk.1]⟩
    have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr hl
    simpa only [sq_abs,one_pow] using hs
  simp only [GasketCellEnergy.boundaryEnergy,PAM.GasketHarmonicExtension.boundaryEnergy,
    Function.comp_apply]
  linarith [h 0 1,h 0 2,h 1 2]

private theorem outside_nearby_zero (n : ℕ) (v w : Words n)
    (hw : w ∉ GasketCellNeighborhood.nearby n v) (i : Fin 3) :
    data n v (word (extension w) n (vertex i)) = 0 := by
  by_contra hd
  obtain ⟨k,hk⟩ := data_active n v w i hd
  apply hw
  refine GasketCellNeighborhood.of_distance n v w
    (mem_range_self (corner k)) (mem_range_self (corner i)) ?_
  rw [hk,dist_self]
  positivity

/-- At most 49 literal mesh cells can contribute energy for the chosen three vertices. -/
theorem raw_bound (n : ℕ) (v : Words n) : rawEnergy n (data n v) ≤ 147 := by
  classical
  rw [raw_energy_sum_words]
  let s := GasketCellNeighborhood.nearby n v
  have hz (w : Words n) (hw : w ∉ s) :
      GasketCellEnergy.boundaryEnergy (data n v ∘ word (extension w) n) = 0 := by
    simp only [GasketCellEnergy.boundaryEnergy,PAM.GasketHarmonicExtension.boundaryEnergy,
      Function.comp_apply,outside_nearby_zero n v w hw,sub_self,zero_pow two_ne_zero,add_zero]
  have he : ∑ w : Words n, GasketCellEnergy.boundaryEnergy (data n v ∘ word (extension w) n) =
      ∑ w ∈ s, GasketCellEnergy.boundaryEnergy (data n v ∘ word (extension w) n) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun w _ hw ↦ hz w hw)
  rw [he]
  calc
    _ ≤ ∑ _ ∈ s, (3:ℝ) := Finset.sum_le_sum (fun w _ ↦ data_range_energy n v w)
    _ ≤ 147 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (s.card : ℝ) ≤ 49 := by exact_mod_cast GasketCellNeighborhood.card_nearby n v
      linarith

/-- The quantitative compact cutoff has unit value on its chosen cell and only its star can contribute. -/
theorem exists_cutoff (n : ℕ) (v : Words n) :
    ∃ u : C(Compact,ℝ),
      (∀ j, u (corner j) = data n v (vertex j)) ∧
      formEnergy u ≤ ENNReal.ofReal ((5/3:ℝ)^n * 147) ∧
      (∀ w : Words n, ∀ z : Compact, u (cellWord (List.ofFn w) z) ∈ Icc (0:ℝ) 1) ∧
      (∀ z : Compact, u (cellWord (List.ofFn v) z) = 1) ∧
      ∀ (w : Words n) (z : Compact), u (cellWord (List.ofFn w) z) ≠ 0 →
        ∃ i k : Fin 3, cellMap n v (corner k) = cellMap n w (corner i) := by
  obtain ⟨f,henergy,hrange⟩ := exists_interpolation n (data n v)
  have hword (w : Words n) :
      GasketCellResistance.cellMap (List.ofFn w) = word (extension w) n := by
    convert GasketMeshWords.ofFn_word (extension w) n using 2
    simp only [extension,dite_eq_left (Fin.isLt _)]
  have hr (w : Words n) (z : Compact) :
      f.value (cellWord (List.ofFn w) z) ∈ Icc
        (low (data n v ∘ word (extension w) n))
        (high (data n v ∘ word (extension w) n)) := by
    simpa only [hword] using hrange (List.ofFn w) (List.length_ofFn) z
  refine ⟨f.value,f.boundary,?_,?_,?_,?_⟩
  · rw [henergy,GasketEnergyLimit.energy]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (raw_bound n v) (by positivity))
  · intro w z
    have ha i := data_range n v (word (extension w) n (vertex i))
    apply Icc_subset_Icc _ _ (hr w z)
    · exact le_min (ha 0).1 (le_min (ha 1).1 (ha 2).1)
    · exact max_le (ha 0).2 (max_le (ha 1).2 (ha 2).2)
  · intro z
    have hz := hr v z
    have he : ∀ j, (data n v ∘ word (extension v) n) (vertex j) = 1 :=
      data_chosen n v
    simp only [low,high,he,min_self,max_self,mem_Icc] at hz
    exact le_antisymm hz.2 hz.1
  · intro w z hz
    by_contra hn
    have he (j : Fin 3) : (data n v ∘ word (extension w) n) (vertex j) = 0 := by
      by_contra hj
      obtain ⟨k,hk⟩ := data_active n v w j hj
      exact hn ⟨j,k,hk⟩
    have hh := hr w z
    simp only [low,high,he,min_self,max_self,mem_Icc] at hh
    exact hz (le_antisymm hh.2 hh.1)

end BCCK.GasketCompactCellCutoff
