module

public import BCCK.FiniteProductL2Tensor
public import BCCK.ChronologicalTimes
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The actual occupation power is the factorial times its ordered time integral -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BCCK.GaussianOccupationSimplex

local notation "I" => fun (T : ℝ) ↦ Ioo (0 : ℝ) T
local notation "dt" => fun (T : ℝ) ↦ volume.restrict (I T)
local notation "tuple" => FiniteProductL2Tensor.tupleMeasure
local notation "perm" => FiniteProductL2Tensor.coordinatePermutation

/-- The cube-restricted Lebesgue product has a unique strictly ordered
permutation almost everywhere. -/
theorem ae_unique_order (n : ℕ) (T : ℝ) :
    ∀ᵐ s ∂(tuple (dt T) (n + 1)), ∃! q : Equiv.Perm (Fin (n + 1)), StrictMono (perm q s) := by
  have hle : tuple (dt T) (n + 1) ≤ tuple (volume : Measure ℝ) (n + 1) := by
    change Measure.pi (fun _ : Fin (n + 1) ↦ dt T) ≤ _
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin (n + 1) ↦ volume) (fun _ ↦ I T)]
    exact Measure.restrict_le_self
  have hinj := ae_mono hle (ChronologicalTimes.ae_injective n)
  filter_upwards [hinj] with s hs
  refine ⟨(Tuple.sort s).symm, ?_, ?_⟩
  · change StrictMono (perm (Tuple.sort s).symm s)
    rw [FiniteProductL2Tensor.coordinatePermutation_apply, Equiv.symm_symm]
    exact (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)
  · intro q hq
    change StrictMono (perm q s) at hq
    rw [FiniteProductL2Tensor.coordinatePermutation_apply] at hq
    have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr hq.monotone
    have hperm : q.symm = Tuple.sort s := Equiv.ext (fun i ↦ hs (congrFun he i))
    simpa only [Equiv.symm_symm] using congrArg Equiv.symm hperm

/-- Strict order is measurable on the actual time tuple space. -/
theorem measurableSet_chamber (k : ℕ) :
    MeasurableSet {s : Fin k → ℝ | StrictMono s} := by
  simp only [StrictMono, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
    MeasurableSet.iInter (fun _ : i < j ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))))

/-- The exact factorial cancellation for any integrable permutation-invariant
original time-tuple integrand. -/
theorem integral_chamber (n : ℕ) (T : ℝ) (F : (Fin (n + 1) → ℝ) → ℝ)
    (hF : Integrable F (tuple (dt T) (n + 1))) (hsym : ∀ q s, F (perm q s) = F s) :
    (∫ s, F s ∂(tuple (dt T) (n + 1))) =
      ((n + 1).factorial : ℝ) *
        ∫ s in {s : Fin (n + 1) → ℝ | StrictMono s}, F s ∂(tuple (dt T) (n + 1)) := by
  classical
  let S : Set (Fin (n + 1) → ℝ) := {s | StrictMono s}
  let U := S.indicator F
  let E : Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℝ) → ℝ :=
    fun q s ↦ U (perm q s)
  have hS : MeasurableSet S := measurableSet_chamber (n + 1)
  have hU : Integrable U (tuple (dt T) (n + 1)) := hF.indicator hS
  have hE (q : Equiv.Perm (Fin (n + 1))) : Integrable (E q) (tuple (dt T) (n + 1)) :=
    (FiniteProductL2Tensor.measurePreserving_permutation (dt T) q).integrable_comp_of_integrable hU
  have he : F =ᵐ[tuple (dt T) (n + 1)] fun s ↦ ∑ q, E q s := by
    filter_upwards [ae_unique_order n T] with s hs
    obtain ⟨q, hq, hq'⟩ := hs
    rw [Finset.sum_eq_single q]
    · exact (hsym q s).symm.trans (indicator_of_mem (show perm q s ∈ S from hq) F).symm
    · intro j _ hj
      exact indicator_of_notMem (fun hj' : perm j s ∈ S ↦ hj (hq' j hj')) F
    · exact fun h ↦ (h (Finset.mem_univ q)).elim
  rw [integral_congr_ae he, integral_finsetSum]
  · have hs (q : Equiv.Perm (Fin (n + 1))) :
        (∫ s, E q s ∂(tuple (dt T) (n + 1))) = ∫ s, U s ∂(tuple (dt T) (n + 1)) :=
      (FiniteProductL2Tensor.measurePreserving_permutation (dt T) q).integral_comp' U
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∫ s, U s ∂(tuple (dt T) (n + 1))) = ∫ s in S, F s ∂(tuple (dt T) (n + 1))
      from integral_indicator hS]
  · intro q _
    exact hE q

/-- For one actual path, multiplying and applying Fubini produces exactly
the ordered occupation coefficient including its factorial. -/
theorem pow_eq_ordered (n : ℕ) (T : ℝ) (g : ℝ → ℝ) (hg : Integrable g (dt T)) :
    (∫ s in I T, g s) ^ (n + 1) =
      ((n + 1).factorial : ℝ) *
        ∫ s in {s : Fin (n + 1) → ℝ | StrictMono s}, (∏ i, g (s i)) ∂(tuple (dt T) (n + 1)) := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin (n + 1) ↦ dt T) (fun _ ↦ g)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  apply integral_chamber
  · exact Integrable.fintype_prod (μ := fun _ : Fin (n + 1) ↦ dt T) (f := fun _ ↦ g)
      (fun _ ↦ hg)
  · intro q s
    rw [FiniteProductL2Tensor.coordinatePermutation_apply]
    exact Equiv.prod_comp q.symm (fun i : Fin (n + 1) ↦ g (s i))

end BCCK.GaussianOccupationSimplex
