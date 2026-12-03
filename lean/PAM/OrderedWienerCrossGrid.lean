module

public import PAM.OrderedWienerRefinement
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Cross pairings of arbitrary chronological cell selections

The pairing of arbitrary equal-order chronological selections from a common grid
vanishes unless their cell tuples agree. This is derived from actual whole-past
independence, not a higher-integral isometry or chaos orthogonality premise.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerCrossGrid

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every chronological finite cell selection is an actual L² ordered word. -/
theorem memLp_cells (t : ℕ → ℝ≥0) (ht : Monotone t) (k : ℕ → ℕ) (y : ℕ → V)
    (n : ℕ) (hk : ∀ i j, i < j → j < n → k i < k j) :
    MemLp (OrderedWienerRectangles.word N (fun i ↦ t (k i))
      (fun i ↦ t (k i + 1)) y n) 2 μ := by
  apply OrderedWienerRefinement.memLp_word_finite N
  · intro i _
    exact ht (Nat.le_succ (k i))
  · intro i j hij hj
    exact ht (Nat.succ_le_of_lt (hk i j hij hj))

/-- The prefix of a cell selection is measurable before its next chosen cell. -/
theorem measurable_cells_prefix (t : ℕ → ℝ≥0) (ht : Monotone t) (k : ℕ → ℕ)
    (y : ℕ → V) (n : ℕ) (hk : ∀ i < n, k i < k n) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ (t (k n))]
      (OrderedWienerRectangles.word N (fun i ↦ t (k i)) (fun i ↦ t (k i + 1)) y n) := by
  apply OrderedWienerRectangles.measurable_word N
  · intro i hi
    exact ht (hk i hi).le
  · intro i hi
    exact ht (Nat.succ_le_of_lt (hk i hi))

/-- Actual equal-order cell words have the precise matching-tuple pairing.
The grid may have zero-length cells, and the spatial covariance stays signed. -/
theorem integral_cells_mul (t : ℕ → ℝ≥0) (ht : Monotone t)
    (k l : ℕ → ℕ) (y z : ℕ → V) (n : ℕ)
    (hk : ∀ i j, i < j → j < n → k i < k j)
    (hl : ∀ i j, i < j → j < n → l i < l j) :
    (∫ ω, OrderedWienerRectangles.word N (fun i ↦ t (k i))
        (fun i ↦ t (k i + 1)) y n ω *
      OrderedWienerRectangles.word N (fun i ↦ t (l i))
        (fun i ↦ t (l i + 1)) z n ω ∂μ) =
      if ∀ i < n, k i = l i then
        ∏ i ∈ Finset.range n, ((t (k i + 1) : ℝ) - t (k i)) * N.covariance (y i) (z i)
      else 0 := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => simp [OrderedWienerRectangles.word]
  | succ n ih =>
    have hk' : ∀ i j, i < j → j < n → k i < k j :=
      fun i j hij hj ↦ hk i j hij (Nat.lt_succ_of_lt hj)
    have hl' : ∀ i j, i < j → j < n → l i < l j :=
      fun i j hij hj ↦ hl i j hij (Nat.lt_succ_of_lt hj)
    have hmk := measurable_cells_prefix N t ht k y n
      (fun i hi ↦ hk i n hi (Nat.lt_succ_self n))
    have hml := measurable_cells_prefix N t ht l z n
      (fun i hi ↦ hl i n hi (Nat.lt_succ_self n))
    by_cases hlast : k n = l n
    · have hml' : Measurable[
          SpatialNoiseFiltration.completedNatural N.W N.measurable μ (t (k n))]
          (OrderedWienerRectangles.word N (fun i ↦ t (l i))
            (fun i ↦ t (l i + 1)) z n) := by
        exact hml.mono ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono
          (ht hlast.ge)) le_rfl
      have hp := SimpleStochasticIntegral.indepFun_of_past
        (SpatialNoiseFiltration.indep_completedNatural_pair N.W N.covariance
          N.measurable N.gaussian N.centered N.moment
          (ht (Nat.le_succ (k n))) (ht (Nat.le_succ (k n))) (y n) (z n))
        (hmk.mul hml')
      have hf := IndependentL2.integrable_triple_and_integral_eq hp
        ((memLp_cells N t ht k y n hk').integrable_mul (memLp_cells N t ht l z n hl'))
        ((N.gaussian.hasGaussianLaw_eval (t (k n + 1), y n)).memLp_two.sub
          (N.gaussian.hasGaussianLaw_eval (t (k n), y n)).memLp_two)
        ((N.gaussian.hasGaussianLaw_eval (t (k n + 1), z n)).memLp_two.sub
          (N.gaussian.hasGaussianLaw_eval (t (k n), z n)).memLp_two)
      simp only [Pi.mul_apply] at hf
      have hpred : (∀ i < n + 1, k i = l i) ↔ (∀ i < n, k i = l i) := by
        constructor
        · intro h i hi
          exact h i (Nat.lt_succ_of_lt hi)
        · intro h i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
          · exact h i hin
          · exact hlast
      calc
        _ = ∫ ω, (OrderedWienerRectangles.word N (fun i ↦ t (k i))
            (fun i ↦ t (k i + 1)) y n ω *
          OrderedWienerRectangles.word N (fun i ↦ t (l i))
            (fun i ↦ t (l i + 1)) z n ω) *
            ((N.W (t (k n + 1)) (y n) ω - N.W (t (k n)) (y n) ω) *
              (N.W (t (k n + 1)) (z n) ω - N.W (t (k n)) (z n) ω)) ∂μ := by
          congr 1
          funext ω
          simp only [OrderedWienerRectangles.word, hlast]
          ring
        _ = _ := by
          rw [hf.2, ih hk' hl', OrderedWienerRectangles.increment_cross N _ _
            (ht (Nat.le_succ (k n))), Finset.prod_range_succ]
          by_cases hp : ∀ i < n, k i = l i
          · rw [ite_eq_left hp, ite_eq_left (hpred.mpr hp)]
          · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp (hpred.mp h)), zero_mul]
    · have hpred : ¬ ∀ i < n + 1, k i = l i := by
        intro h
        exact hlast (h n (Nat.lt_succ_self n))
      rw [ite_eq_right hpred]
      rcases Nat.lt_or_gt_of_ne hlast with hlt | hgt
      · have hother := OrderedWienerRectangles.measurable_word N
          (fun i ↦ t (k i)) (fun i ↦ t (k i + 1)) y (n + 1) (t (l n))
          (fun i hi ↦ ht (by
            have : k i ≤ k n := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
              · exact (hk i n hin (Nat.lt_succ_self n)).le
              · exact le_rfl
            omega))
          (fun i hi ↦ ht (by
            have : k i ≤ k n := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
              · exact (hk i n hin (Nat.lt_succ_self n)).le
              · exact le_rfl
            omega))
        simpa only [OrderedWienerRectangles.word] using
          PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
            N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ (l n))) (z n)
            _ _ hother hml (memLp_cells N t ht k y (n + 1) hk)
            (memLp_cells N t ht l z n hl')
      · have hother := OrderedWienerRectangles.measurable_word N
          (fun i ↦ t (l i)) (fun i ↦ t (l i + 1)) z (n + 1) (t (k n))
          (fun i hi ↦ ht (by
            have : l i ≤ l n := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
              · exact (hl i n hin (Nat.lt_succ_self n)).le
              · exact le_rfl
            omega))
          (fun i hi ↦ ht (by
            have : l i ≤ l n := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
              · exact (hl i n hin (Nat.lt_succ_self n)).le
              · exact le_rfl
            omega))
        have hz := PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
          N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ (k n))) (y n)
          _ _ hother hmk (memLp_cells N t ht l z (n + 1) hl)
          (memLp_cells N t ht k y n hk')
        convert hz using 1
        congr 1
        funext ω
        simp only [OrderedWienerRectangles.word]
        ring

/-- The pairing formula in finite-tuple form, ready for common-refinement sums. -/
theorem integral_fin_cells_mul (t : ℕ → ℝ≥0) (ht : Monotone t) {n : ℕ}
    (k l : Fin n → ℕ) (hk : StrictMono k) (hl : StrictMono l) (y z : ℕ → V) :
    (∫ ω, (∏ i : Fin n, (N.W (t (k i + 1)) (y i) ω - N.W (t (k i)) (y i) ω)) *
      (∏ i : Fin n, (N.W (t (l i + 1)) (z i) ω - N.W (t (l i)) (z i) ω)) ∂μ) =
      if k = l then
        ∏ i : Fin n, ((t (k i + 1) : ℝ) - t (k i)) * N.covariance (y i) (z i)
      else 0 := by
  classical
  let K : ℕ → ℕ := fun i ↦ if hi : i < n then k ⟨i, hi⟩ else 0
  let L : ℕ → ℕ := fun i ↦ if hi : i < n then l ⟨i, hi⟩ else 0
  have hK : ∀ i j, i < j → j < n → K i < K j := by
    intro i j hij hj
    simp only [K, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact hk hij
  have hL : ∀ i j, i < j → j < n → L i < L j := by
    intro i j hij hj
    simp only [L, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact hl hij
  have heq : (∀ i < n, K i = L i) ↔ k = l := by
    constructor
    · intro h
      funext i
      simpa only [K, L, dite_eq_left i.isLt] using h i i.isLt
    · intro h i hi
      simp only [K, L, dite_eq_left hi, h]
  have hw := integral_cells_mul N t ht K L y z n hK hL
  simp only [OrderedWienerRefinement.word_eq_prod] at hw
  have hprod : (∏ i ∈ Finset.range n,
      ((t (K i + 1) : ℝ) - t (K i)) * N.covariance (y i) (z i)) =
      ∏ i : Fin n, ((t (k i + 1) : ℝ) - t (k i)) * N.covariance (y i) (z i) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp only [K, dite_eq_left i.isLt]
  rw [hprod] at hw
  by_cases h : k = l
  · rw [ite_eq_left (heq.mpr h)] at hw
    simpa only [K, L, dite_eq_left (Fin.isLt _), ite_eq_left h] using hw
  · rw [ite_eq_right (fun hh ↦ h (heq.mp hh))] at hw
    simpa only [K, L, dite_eq_left (Fin.isLt _), ite_eq_right h] using hw

/-- Finite strictly chronological cell products are genuine L² random variables. -/
theorem memLp_fin_cells (t : ℕ → ℝ≥0) (ht : Monotone t) {n : ℕ}
    (k : Fin n → ℕ) (hk : StrictMono k) (y : ℕ → V) :
    MemLp (fun ω ↦ ∏ i : Fin n,
      (N.W (t (k i + 1)) (y i) ω - N.W (t (k i)) (y i) ω)) 2 μ := by
  classical
  let K : ℕ → ℕ := fun i ↦ if hi : i < n then k ⟨i, hi⟩ else 0
  have hK : ∀ i j, i < j → j < n → K i < K j := by
    intro i j hij hj
    simp only [K, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact hk hij
  have heq : OrderedWienerRectangles.word N (fun i ↦ t (K i))
      (fun i ↦ t (K i + 1)) y n = fun ω ↦ ∏ i : Fin n,
        (N.W (t (k i + 1)) (y i) ω - N.W (t (k i)) (y i) ω) := by
    funext ω
    rw [OrderedWienerRefinement.word_eq_prod]
    simp only [K, dite_eq_left (Fin.isLt _)]
  rw [← heq]
  exact memLp_cells N t ht K y n hK

omit [μ.IsComplete] in
/-- Pointwise common-refinement expansion over one common finite tuple type.
Invalid tuples contribute zero; valid tuples retain the actual increment product. -/
theorem word_eq_sum_grid {m n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b : ℕ → ℝ≥0) (y : ℕ → V)
    (ha : ∀ i < n, ∃ p ≤ m, t p = a i)
    (hb : ∀ i < n, ∃ p ≤ m, t p = b i)
    (hab : ∀ i < n, a i ≤ b i) (ω : Ω) :
    OrderedWienerRectangles.word N a b y n ω =
      ∑ k : Fin n → Fin m,
        if ∀ i : Fin n, a i ≤ t (k i) ∧ t ((k i).val + 1) ≤ b i then
          ∏ i : Fin n, (N.W (t ((k i).val + 1)) (y i) ω - N.W (t (k i)) (y i) ω)
        else 0 := by
  classical
  rw [OrderedWienerRefinement.word_eq_prod]
  calc
    _ = ∏ i : Fin n, ∑ j : Fin m,
        if a i ≤ t j ∧ t (j.val + 1) ≤ b i then
          N.W (t (j.val + 1)) (y i) ω - N.W (t j) (y i) ω else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ if a i ≤ t j ∧ t (j + 1) ≤ b i then
          N.W (t (j + 1)) (y i) ω - N.W (t j) (y i) ω else 0),
        ← Finset.sum_filter]
      exact CommonTimeRefinement.increment_eq_sum_cells ht (ha i i.isLt) (hb i i.isLt)
        (hab i i.isLt) (fun s ↦ N.W s (y i) ω)
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fintype.prod_ite_zero]
      split_ifs <;> rfl

omit [μ.IsComplete] in
/-- A valid refinement tuple has strictly increasing cell indices. -/
theorem strictMono_of_contained {m n : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b : ℕ → ℝ≥0)
    (hsep : ∀ i j, i < j → j < n → b i ≤ a j)
    (k : Fin n → Fin m)
    (hk : ∀ i : Fin n, a i ≤ t (k i) ∧ t ((k i).val + 1) ≤ b i) :
    StrictMono (fun i ↦ (k i).val) := by
  intro i j hij
  change (k i).val < (k j).val
  apply Nat.lt_of_succ_le
  exact (ht.le_iff_le (show (k i).val + 1 ∈ Iic m by exact Nat.succ_le_of_lt (k i).isLt)
    (show (k j).val ∈ Iic m by exact (k j).isLt.le)).mp
      ((hk i).2.trans ((hsep i j hij j.isLt).trans (hk j).1))

end PAM.OrderedWienerCrossGrid
