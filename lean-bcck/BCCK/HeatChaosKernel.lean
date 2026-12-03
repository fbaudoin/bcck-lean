module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Literal physical-space heat-chain kernels

Positive orders use the exact factorial-normalized permutation average of the
strictly chronological heat chain. Tied times are assigned zero; no tensor
membership or stochastic recursion is assumed by these definitions.
-/

@[expose] public section
open scoped BigOperators
noncomputable section
namespace BCCK.HeatChaosKernel

variable {X : Type*} (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)

/-- The literal heat-chain product, before its chronological indicator. -/
def product (n : ℕ) (s : Fin (n + 1) → ℝ) (y : Fin (n + 1) → X)
    (t : ℝ) (x : X) : ℝ :=
  β ^ (n + 1) * p (t - s (Fin.last n)) x (y (Fin.last n)) *
    (∏ i : Fin n, p (s i.succ - s i.castSucc) (y i.succ) (y i.castSucc)) *
    initial (s 0) (y 0)

/-- The chronological region uses positive times and the strict terminal cutoff. -/
def chronological {k : ℕ} (s : Fin k → ℝ) (t : ℝ) : Prop :=
  StrictMono s ∧ ∀ i, 0 < s i ∧ s i < t

/-- The ordered chain has zero value outside the strict positive-time simplex. -/
def ordered (n : ℕ) (s : Fin (n + 1) → ℝ) (y : Fin (n + 1) → X)
    (t : ℝ) (x : X) : ℝ := by
  classical
  exact if chronological s t then product p initial β n s y t x else 0

/-- The original k-th kernel, k=n+1, with the literal factor 1/k!. -/
def kernel (n : ℕ) (s : Fin (n + 1) → ℝ) (y : Fin (n + 1) → X)
    (t : ℝ) (x : X) : ℝ := by
  classical
  exact ((n + 1).factorial : ℝ)⁻¹ *
    ∑ q : Equiv.Perm (Fin (n + 1)), ordered p initial β n (s ∘ q) (y ∘ q) t x

/-- Reindexing entire time-space slots leaves the actual scalar kernel unchanged. -/
theorem kernel_permutation (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X) (q : Equiv.Perm (Fin (n + 1))) :
    kernel p initial β n (s ∘ q) (y ∘ q) t x = kernel p initial β n s y t x := by
  classical
  unfold kernel
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft q)
    (fun a : Equiv.Perm (Fin (n + 1)) ↦ ordered p initial β n (s ∘ a) (y ∘ a) t x)

/-- Any strictly increasing rearrangement is the actual sorting permutation. -/
theorem permutation_eq_sort {k : ℕ} (s : Fin k → ℝ) (q : Equiv.Perm (Fin k))
    (hq : StrictMono (s ∘ q)) : q = Tuple.sort s := by
  have hi : Function.Injective s := by
    intro i j hij
    have he := hq.injective (show (s ∘ q) (q.symm i) = (s ∘ q) (q.symm j) by simpa using hij)
    exact q.symm.injective he
  have he : s ∘ q = s ∘ Tuple.sort s :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hq.monotone
  apply Equiv.ext
  intro i
  exact hi (congrFun he i)

/-- Every term other than the uniquely sorted term vanishes by strict chronology. -/
theorem ordered_eq_zero_of_ne_sort (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X) (q : Equiv.Perm (Fin (n + 1)))
    (hq : q ≠ Tuple.sort s) : ordered p initial β n (s ∘ q) (y ∘ q) t x = 0 := by
  have hc : ¬ chronological (s ∘ q) t := fun h ↦ hq (permutation_eq_sort s q h.1)
  simp only [ordered, ite_eq_right hc]

/-- The actual finite permutation average is exactly the source sorted formula. -/
theorem kernel_sorted (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X) :
    kernel p initial β n s y t x = ((n + 1).factorial : ℝ)⁻¹ *
      ordered p initial β n (s ∘ Tuple.sort s) (y ∘ Tuple.sort s) t x := by
  classical
  unfold kernel
  congr 1
  apply Finset.sum_eq_single (Tuple.sort s)
  · intro q _ hq
    exact ordered_eq_zero_of_ne_sort p initial β n s y t x q hq
  · simp

/-- On the source strict simplex the formula has exactly beta^k/k! times the heat chain. -/
theorem kernel_sorted_product (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X)
    (hc : chronological (s ∘ Tuple.sort s) t) :
    kernel p initial β n s y t x = ((n + 1).factorial : ℝ)⁻¹ *
      product p initial β n (s ∘ Tuple.sort s) (y ∘ Tuple.sort s) t x := by
  rw [kernel_sorted, ordered, ite_eq_left hc]

/-- A time outside the original positive terminal interval forces the full kernel to vanish. -/
theorem kernel_eq_zero_of_outside (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X) (i : Fin (n + 1))
    (hi : ¬ (0 < s i ∧ s i < t)) : kernel p initial β n s y t x = 0 := by
  classical
  unfold kernel
  have hz : ∀ q : Equiv.Perm (Fin (n + 1)),
      ordered p initial β n (s ∘ q) (y ∘ q) t x = 0 := by
    intro q
    have hc : ¬ chronological (s ∘ q) t := by
      intro h
      apply hi
      simpa using h.2 (q.symm i)
    simp only [ordered, ite_eq_right hc]
  simp only [hz, Finset.sum_const_zero, mul_zero]

/-- Tied time coordinates are assigned zero, independently of spatial labels. -/
theorem kernel_eq_zero_of_tie (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : Fin (n + 1) → X) (t : ℝ) (x : X) (i j : Fin (n + 1))
    (hij : i ≠ j) (hs : s i = s j) : kernel p initial β n s y t x = 0 := by
  classical
  unfold kernel
  have hz : ∀ q : Equiv.Perm (Fin (n + 1)),
      ordered p initial β n (s ∘ q) (y ∘ q) t x = 0 := by
    intro q
    have hc : ¬ chronological (s ∘ q) t := by
      intro h
      have he := h.1.injective (show (s ∘ q) (q.symm i) = (s ∘ q) (q.symm j) by simpa using hs)
      exact hij (q.symm.injective he)
    simp only [ordered, ite_eq_right hc]
  simp only [hz, Finset.sum_const_zero, mul_zero]

end BCCK.HeatChaosKernel
