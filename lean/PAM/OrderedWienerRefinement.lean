module

public import PAM.OrderedWienerRectangles
public import PAM.CommonTimeRefinement
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact common-refinement algebra for ordered noise rectangles

Every finite collection of rectangle endpoints has a common ordered grid. Each
actual ordered increment product expands pointwise into the finite sum of its
contained grid-cell products. The selected cells remain strictly chronological.
This file proves finite refinement, not simplex density or the completed
multiple Wiener integral construction.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerRefinement

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

omit [μ.IsComplete] in
/-- The recursive actual rectangle word is its finite increment product. -/
theorem word_eq_prod (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) (ω : Ω) :
    OrderedWienerRectangles.word N a b y n ω =
      ∏ i : Fin n, (N.W (b i) (y i) ω - N.W (a i) (y i) ω) := by
  rw [Fin.prod_univ_eq_prod_range
    (fun i ↦ N.W (b i) (y i) ω - N.W (a i) (y i) ω)]
  induction n with
  | zero => simp [OrderedWienerRectangles.word]
  | succ n ih =>
    simp only [OrderedWienerRectangles.word, ih, Finset.prod_range_succ]

/-- Only the finitely used interval hypotheses are needed for L² membership. -/
theorem memLp_word_finite (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i < n, a i ≤ b i)
    (hsep : ∀ i j, i < j → j < n → b i ≤ a j) :
    MemLp (OrderedWienerRectangles.word N a b y n) 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => exact memLp_const 1
  | succ n ih =>
    exact PredictableOrthogonality.step_memLp N.W N.covariance N.measurable N.gaussian
      N.centered N.moment (hab n (Nat.lt_succ_self n)) (y n)
      (OrderedWienerRectangles.word N a b y n)
      (OrderedWienerRectangles.measurable_word N a b y n (a n)
        (fun i hi ↦ (hab i (Nat.lt_succ_of_lt hi)).trans
          (hsep i n hi (Nat.lt_succ_self n)))
        (fun i hi ↦ hsep i n hi (Nat.lt_succ_self n)))
      (ih (fun i hi ↦ hab i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj ↦ hsep i j hij (Nat.lt_succ_of_lt hj)))

omit [μ.IsComplete] in
/-- Products telescope on every finite common endpoint grid. This is equality
of the actual scalar functions, before any covariance-null quotient. -/
theorem word_eq_sum_cells {m n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (ha : ∀ i < n, ∃ p ≤ m, t p = a i)
    (hb : ∀ i < n, ∃ p ≤ m, t p = b i)
    (hab : ∀ i < n, a i ≤ b i) (ω : Ω) :
    OrderedWienerRectangles.word N a b y n ω =
      ∑ k : (∀ i : Fin n,
        {j // j ∈ (Finset.range m).filter (fun j ↦ a i ≤ t j ∧ t (j + 1) ≤ b i)}),
        ∏ i : Fin n, (N.W (t ((k i).val + 1)) (y i) ω -
          N.W (t (k i).val) (y i) ω) := by
  classical
  rw [word_eq_prod]
  calc
    _ = ∏ i : Fin n,
        ∑ j : {j // j ∈ (Finset.range m).filter
          (fun j ↦ a i ≤ t j ∧ t (j + 1) ≤ b i)},
          (N.W (t (j.val + 1)) (y i) ω - N.W (t j.val) (y i) ω) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [CommonTimeRefinement.increment_eq_sum_cells ht (ha i i.isLt) (hb i i.isLt)
        (hab i i.isLt) (fun s ↦ N.W s (y i) ω)]
      exact (Finset.sum_coe_sort _ _).symm
    _ = _ := Fintype.prod_sum _

omit [μ.IsComplete] in
/-- Contained cells selected from chronologically separated slots have strictly
increasing grid indices. A refinement never creates repeated time cells. -/
theorem selected_cells_strictMono {m n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b : ℕ → ℝ≥0)
    (hsep : ∀ i j, i < j → j < n → b i ≤ a j)
    (k : ∀ i : Fin n,
      {j // j ∈ (Finset.range m).filter (fun j ↦ a i ≤ t j ∧ t (j + 1) ≤ b i)}) :
    StrictMono (fun i : Fin n ↦ (k i).val) := by
  intro i j hij
  have hi := Finset.mem_filter.mp (k i).property
  have hj := Finset.mem_filter.mp (k j).property
  have hit : (k i).val + 1 ≤ m := by
    have := Finset.mem_range.mp hi.1
    omega
  have hjt : (k j).val ≤ m := by
    have := Finset.mem_range.mp hj.1
    omega
  have hle : t ((k i).val + 1) ≤ t (k j).val :=
    hi.2.2.trans ((hsep i j hij j.isLt).trans hj.2.1)
  change (k i).val < (k j).val
  exact Nat.lt_of_succ_le ((ht.le_iff_le hit hjt).mp hle)

omit [μ.IsComplete] in
/-- Two finite rectangle endpoint families admit one usable common grid,
including all zero-length slots. -/
theorem exists_common_grid (a b c d : ℕ → ℝ≥0) (n p : ℕ) :
    ∃ (m : ℕ) (t : ℕ → ℝ≥0), StrictMonoOn t (Iic m) ∧
      (∀ i < n, ∃ k ≤ m, t k = a i) ∧
      (∀ i < n, ∃ k ≤ m, t k = b i) ∧
      (∀ i < p, ∃ k ≤ m, t k = c i) ∧
      (∀ i < p, ∃ k ≤ m, t k = d i) := by
  classical
  let S := (Finset.range n).image a ∪ (Finset.range n).image b ∪
    (Finset.range p).image c ∪ (Finset.range p).image d
  obtain ⟨m, t, ht, hS⟩ := CommonTimeRefinement.exists_grid S
  refine ⟨m, t, ht, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i hi
    apply hS
    simp only [S, Finset.mem_union]
    aesop

/-- An actual grid word can use any subset of cells, not just an initial segment. -/
def gridWord (t : ℕ → ℝ≥0) (A : Finset ℕ) (y : ℕ → V) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => if n ∈ A then
      fun ω ↦ gridWord t A y n ω * (N.W (t (n + 1)) (y n) ω - N.W (t n) (y n) ω)
    else gridWord t A y n

/-- A masked grid product is measurable in the past of its last endpoint. -/
theorem measurable_gridWord (t : ℕ → ℝ≥0) (ht : Monotone t) (A : Finset ℕ)
    (y : ℕ → V) (n : ℕ) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ (t n)]
      (gridWord N t A y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := ih.mono
      ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono
        (ht (Nat.le_succ n))) le_rfl
    by_cases hn : n ∈ A
    · simp only [gridWord, hn, ↓reduceIte]
      exact hm.mul
        ((SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
          (le_refl (t (n + 1))) (y n)).sub
          (SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
            (ht (Nat.le_succ n)) (y n)))
    · simpa only [gridWord, hn, ↓reduceIte] using hm

/-- Masked common-grid products have genuine L² membership. -/
theorem memLp_gridWord (t : ℕ → ℝ≥0) (ht : Monotone t) (A : Finset ℕ)
    (y : ℕ → V) (n : ℕ) : MemLp (gridWord N t A y n) 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => exact memLp_const 1
  | succ n ih =>
    by_cases hn : n ∈ A
    · simpa only [gridWord, hn, ↓reduceIte] using
        PredictableOrthogonality.step_memLp N.W N.covariance N.measurable N.gaussian
          N.centered N.moment (ht (Nat.le_succ n)) (y n) (gridWord N t A y n)
          (measurable_gridWord N t ht A y n) ih
    · simpa only [gridWord, hn, ↓reduceIte] using ih

/-- The exact cross pairing of arbitrary common-grid subsets is a product of
local covariance factors. An unmatched occupied cell forces zero; neither
higher-order orthogonality nor higher-integral isometry is a premise. -/
theorem integral_gridWord_mul (t : ℕ → ℝ≥0) (ht : Monotone t)
    (A B : Finset ℕ) (y z : ℕ → V) (n : ℕ) :
    (∫ ω, gridWord N t A y n ω * gridWord N t B z n ω ∂μ) =
      ∏ i ∈ Finset.range n,
        if i ∈ A then
          if i ∈ B then ((t (i + 1) : ℝ) - t i) * N.covariance (y i) (z i) else 0
        else if i ∈ B then 0 else 1 := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => simp [gridWord]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    by_cases hA : n ∈ A <;> by_cases hB : n ∈ B
    · have hp := SimpleStochasticIntegral.indepFun_of_past
        (SpatialNoiseFiltration.indep_completedNatural_pair N.W N.covariance
          N.measurable N.gaussian N.centered N.moment
          (ht (Nat.le_succ n)) (ht (Nat.le_succ n)) (y n) (z n))
        ((measurable_gridWord N t ht A y n).mul (measurable_gridWord N t ht B z n))
      have hf := IndependentL2.integrable_triple_and_integral_eq hp
        ((memLp_gridWord N t ht A y n).integrable_mul (memLp_gridWord N t ht B z n))
        ((N.gaussian.hasGaussianLaw_eval (t (n + 1), y n)).memLp_two.sub
          (N.gaussian.hasGaussianLaw_eval (t n, y n)).memLp_two)
        ((N.gaussian.hasGaussianLaw_eval (t (n + 1), z n)).memLp_two.sub
          (N.gaussian.hasGaussianLaw_eval (t n, z n)).memLp_two)
      simp only [Pi.mul_apply] at hf
      simp only [gridWord, hA, hB, ↓reduceIte]
      calc
        _ = ∫ ω, (gridWord N t A y n ω * gridWord N t B z n ω) *
            ((N.W (t (n + 1)) (y n) ω - N.W (t n) (y n) ω) *
              (N.W (t (n + 1)) (z n) ω - N.W (t n) (z n) ω)) ∂μ := by
          congr 1
          funext ω
          ring
        _ = _ := by
          rw [hf.2, ih, OrderedWienerRectangles.increment_cross N _ _ (ht (Nat.le_succ n))]
    · have hz := PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
        N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ n)) (y n)
        (gridWord N t B z n) (gridWord N t A y n)
        (measurable_gridWord N t ht B z n) (measurable_gridWord N t ht A y n)
        (memLp_gridWord N t ht B z n) (memLp_gridWord N t ht A y n)
      simp only [gridWord, hA, hB, ↓reduceIte, mul_zero]
      convert hz using 1
      congr 1
      funext ω
      ring
    · simpa only [gridWord, hA, hB, ↓reduceIte, mul_zero] using
        PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
          N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ n)) (z n)
          (gridWord N t A y n) (gridWord N t B z n)
          (measurable_gridWord N t ht A y n) (measurable_gridWord N t ht B z n)
          (memLp_gridWord N t ht A y n) (memLp_gridWord N t ht B z n)
    · simpa only [gridWord, hA, hB, ↓reduceIte, mul_one] using ih

omit [μ.IsComplete] in
/-- The unused tail of a finite strictly ordered grid can be extended constantly
without imposing any additional time-grid hypothesis. -/
theorem monotone_gridExtension {m : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) : Monotone (fun k ↦ t (min k m)) := by
  intro i j hij
  exact ht.monotoneOn (show min i m ∈ Iic m from min_le_right i m)
    (show min j m ∈ Iic m from min_le_right j m) (min_le_min_right m hij)

omit [μ.IsComplete] in
/-- A masked grid word is exactly the finite product over its selected cells. -/
theorem gridWord_eq_prod (t : ℕ → ℝ≥0) (A : Finset ℕ) (y : ℕ → V)
    (n : ℕ) (ω : Ω) :
    gridWord N t A y n ω = ∏ i ∈ Finset.range n,
      if i ∈ A then N.W (t (i + 1)) (y i) ω - N.W (t i) (y i) ω else 1 := by
  induction n with
  | zero => simp [gridWord]
  | succ n ih =>
    by_cases hn : n ∈ A <;>
      simp only [gridWord, hn, ↓reduceIte, Finset.prod_range_succ, ih, mul_one]

/-- An unmatched common-grid cell gives exact orthogonality for arbitrary
occupied subsets, even when the two products have equal order. -/
theorem integral_gridWord_mul_eq_zero (t : ℕ → ℝ≥0) (ht : Monotone t)
    (A B : Finset ℕ) (y z : ℕ → V) (n : ℕ)
    (h : ∃ i < n, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B)) :
    (∫ ω, gridWord N t A y n ω * gridWord N t B z n ω ∂μ) = 0 := by
  rw [integral_gridWord_mul N t ht A B y z n]
  obtain ⟨i, hin, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hin)
  rcases hi with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp [hA, hB]

/-- Equal occupied subsets retain the product of all original signed spatial
covariances. This applies to arbitrary common-grid cell subsets. -/
theorem integral_gridWord_mul_same (t : ℕ → ℝ≥0) (ht : Monotone t)
    (A : Finset ℕ) (y z : ℕ → V) (n : ℕ) :
    (∫ ω, gridWord N t A y n ω * gridWord N t A z n ω ∂μ) =
      ∏ i ∈ (Finset.range n).filter (fun i ↦ i ∈ A),
        ((t (i + 1) : ℝ) - t i) * N.covariance (y i) (z i) := by
  rw [integral_gridWord_mul N t ht A A y z n, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

end PAM.OrderedWienerRefinement
