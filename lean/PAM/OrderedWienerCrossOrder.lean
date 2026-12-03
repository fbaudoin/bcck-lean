module

public import PAM.OrderedWienerRectanglePairing

/-!
# Different orders are orthogonal across arbitrary rectangle grids

Chronological cell selections are compared from their last occupied cell.
Actual past/increment independence gives zero for unmatched cells and reduces
matched cells to the two prefixes. Common refinement then removes every grid
premise. No chaos orthogonality or higher isometry is assumed.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerCrossOrder

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Every positive-order finite cell selection is centered. -/
theorem integral_cells_succ (t : ℕ → ℝ≥0) (ht : Monotone t)
    (k : ℕ → ℕ) (y : ℕ → V) (n : ℕ)
    (hk : ∀ i j, i < j → j < n + 1 → k i < k j) :
    (∫ ω, OrderedWienerRectangles.word N (fun i ↦ t (k i))
      (fun i ↦ t (k i + 1)) y (n + 1) ω ∂μ) = 0 := by
  exact PredictableOrthogonality.step_integral_eq_zero N.W N.covariance
    N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ (k n))) (y n)
    _ (OrderedWienerCrossGrid.measurable_cells_prefix N t ht k y n
      (fun i hi ↦ hk i n hi (Nat.lt_succ_self n)))
    (OrderedWienerCrossGrid.memLp_cells N t ht k y n
      (fun i j hij hj ↦ hk i j hij (Nat.lt_succ_of_lt hj)))

/-- Arbitrary chronological cell selections of different lengths are orthogonal. -/
theorem integral_cells_mul_of_ne (t : ℕ → ℝ≥0) (ht : Monotone t)
    (k l : ℕ → ℕ) (y z : ℕ → V) (m n : ℕ)
    (hk : ∀ i j, i < j → j < m → k i < k j)
    (hl : ∀ i j, i < j → j < n → l i < l j) (hmn : m ≠ n) :
    (∫ ω, OrderedWienerRectangles.word N (fun i ↦ t (k i))
        (fun i ↦ t (k i + 1)) y m ω *
      OrderedWienerRectangles.word N (fun i ↦ t (l i))
        (fun i ↦ t (l i + 1)) z n ω ∂μ) = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact False.elim (hmn rfl)
    | succ n =>
      simpa only [OrderedWienerRectangles.word, one_mul] using
        integral_cells_succ N t ht l z n hl
  | succ m ih =>
    cases n with
    | zero =>
      simpa only [OrderedWienerRectangles.word, mul_one] using
        integral_cells_succ N t ht k y m hk
    | succ n =>
      have hk' : ∀ i j, i < j → j < m → k i < k j :=
        fun i j hij hj ↦ hk i j hij (Nat.lt_succ_of_lt hj)
      have hl' : ∀ i j, i < j → j < n → l i < l j :=
        fun i j hij hj ↦ hl i j hij (Nat.lt_succ_of_lt hj)
      have hmk := OrderedWienerCrossGrid.measurable_cells_prefix N t ht k y m
        (fun i hi ↦ hk i m hi (Nat.lt_succ_self m))
      have hml := OrderedWienerCrossGrid.measurable_cells_prefix N t ht l z n
        (fun i hi ↦ hl i n hi (Nat.lt_succ_self n))
      by_cases hlast : k m = l n
      · have hml' : Measurable[
            SpatialNoiseFiltration.completedNatural N.W N.measurable μ (t (k m))]
            (OrderedWienerRectangles.word N (fun i ↦ t (l i))
              (fun i ↦ t (l i + 1)) z n) :=
          hml.mono ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).mono
            (ht hlast.ge)) le_rfl
        have hp := SimpleStochasticIntegral.indepFun_of_past
          (SpatialNoiseFiltration.indep_completedNatural_pair N.W N.covariance
            N.measurable N.gaussian N.centered N.moment
            (ht (Nat.le_succ (k m))) (ht (Nat.le_succ (k m))) (y m) (z n))
          (hmk.mul hml')
        have hf := IndependentL2.integrable_triple_and_integral_eq hp
          ((OrderedWienerCrossGrid.memLp_cells N t ht k y m hk').integrable_mul
            (OrderedWienerCrossGrid.memLp_cells N t ht l z n hl'))
          ((N.gaussian.hasGaussianLaw_eval (t (k m + 1), y m)).memLp_two.sub
            (N.gaussian.hasGaussianLaw_eval (t (k m), y m)).memLp_two)
          ((N.gaussian.hasGaussianLaw_eval (t (k m + 1), z n)).memLp_two.sub
            (N.gaussian.hasGaussianLaw_eval (t (k m), z n)).memLp_two)
        simp only [Pi.mul_apply] at hf
        calc
          _ = ∫ ω, (OrderedWienerRectangles.word N (fun i ↦ t (k i))
              (fun i ↦ t (k i + 1)) y m ω *
            OrderedWienerRectangles.word N (fun i ↦ t (l i))
              (fun i ↦ t (l i + 1)) z n ω) *
              ((N.W (t (k m + 1)) (y m) ω - N.W (t (k m)) (y m) ω) *
                (N.W (t (k m + 1)) (z n) ω - N.W (t (k m)) (z n) ω)) ∂μ := by
            congr 1
            funext ω
            simp only [OrderedWienerRectangles.word, hlast]
            ring
          _ = 0 := by
            rw [hf.2, ih n hk' hl' (fun h ↦ hmn (congrArg Nat.succ h)), zero_mul]
      · rcases Nat.lt_or_gt_of_ne hlast with hlt | hgt
        · have hother := OrderedWienerRectangles.measurable_word N
            (fun i ↦ t (k i)) (fun i ↦ t (k i + 1)) y (m + 1) (t (l n))
            (fun i hi ↦ ht (by
              have : k i ≤ k m := by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
                · exact (hk i m hin (Nat.lt_succ_self m)).le
                · exact le_rfl
              omega))
            (fun i hi ↦ ht (by
              have : k i ≤ k m := by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hin | rfl
                · exact (hk i m hin (Nat.lt_succ_self m)).le
                · exact le_rfl
              omega))
          simpa only [OrderedWienerRectangles.word] using
            PredictableOrthogonality.past_mul_step_integral_eq_zero N.W N.covariance
              N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ (l n))) (z n)
              _ _ hother hml (OrderedWienerCrossGrid.memLp_cells N t ht k y (m + 1) hk)
              (OrderedWienerCrossGrid.memLp_cells N t ht l z n hl')
        · have hother := OrderedWienerRectangles.measurable_word N
            (fun i ↦ t (l i)) (fun i ↦ t (l i + 1)) z (n + 1) (t (k m))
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
            N.measurable N.gaussian N.centered N.moment (ht (Nat.le_succ (k m))) (y m)
            _ _ hother hmk (OrderedWienerCrossGrid.memLp_cells N t ht l z (n + 1) hl)
            (OrderedWienerCrossGrid.memLp_cells N t ht k y m hk')
          convert hz using 1
          congr 1
          funext ω
          simp only [OrderedWienerRectangles.word]
          ring

/-- Unequal-order covariance in finite tuple form. -/
theorem integral_fin_cells_mul_of_ne (t : ℕ → ℝ≥0) (ht : Monotone t) {m n : ℕ}
    (k : Fin m → ℕ) (l : Fin n → ℕ) (hk : StrictMono k) (hl : StrictMono l)
    (y z : ℕ → V) (hmn : m ≠ n) :
    (∫ ω, (∏ i : Fin m, (N.W (t (k i + 1)) (y i) ω - N.W (t (k i)) (y i) ω)) *
      (∏ i : Fin n, (N.W (t (l i + 1)) (z i) ω - N.W (t (l i)) (z i) ω)) ∂μ) = 0 := by
  classical
  let K : ℕ → ℕ := fun i ↦ if hi : i < m then k ⟨i, hi⟩ else 0
  let L : ℕ → ℕ := fun i ↦ if hi : i < n then l ⟨i, hi⟩ else 0
  have hK : ∀ i j, i < j → j < m → K i < K j := by
    intro i j hij hj
    simp only [K, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact hk hij
  have hL : ∀ i j, i < j → j < n → L i < L j := by
    intro i j hij hj
    simp only [L, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact hl hij
  have hw := integral_cells_mul_of_ne N t ht K L y z m n hK hL hmn
  simp only [OrderedWienerRefinement.word_eq_prod] at hw
  simpa only [K, L, dite_eq_left (Fin.isLt _)] using hw

/-- Different orders of actual ordered rectangles are orthogonal on unrelated
original grids. This includes unequal vertices and original signed covariances. -/
theorem integral_word_mul_of_ne (a b c d : ℕ → ℝ≥0) (y z : ℕ → V) (p q : ℕ)
    (hab : ∀ i < p, a i ≤ b i) (hcd : ∀ i < q, c i ≤ d i)
    (hsep : ∀ i j, i < j → j < p → b i ≤ a j)
    (hsep' : ∀ i j, i < j → j < q → d i ≤ c j) (hpq : p ≠ q) :
    (∫ ω, OrderedWienerRectangles.word N a b y p ω *
      OrderedWienerRectangles.word N c d z q ω ∂μ) = 0 := by
  classical
  have := N.gaussian.isProbabilityMeasure
  obtain ⟨m, t, hs, ha, hb, hc, hd⟩ :=
    OrderedWienerRefinement.exists_common_grid a b c d p q
  let T := fun k ↦ t (min k m)
  have hT : Monotone T := OrderedWienerRefinement.monotone_gridExtension hs
  have hsT : StrictMonoOn T (Iic m) := by
    intro i hi j hj hij
    simpa only [T, min_eq_left (show i ≤ m from hi), min_eq_left (show j ≤ m from hj)]
      using hs hi hj hij
  have haT : ∀ i < p, ∃ k ≤ m, T k = a i := by
    intro i hi
    obtain ⟨k, hk, he⟩ := ha i hi
    exact ⟨k, hk, by simpa only [T, min_eq_left hk] using he⟩
  have hbT : ∀ i < p, ∃ k ≤ m, T k = b i := by
    intro i hi
    obtain ⟨k, hk, he⟩ := hb i hi
    exact ⟨k, hk, by simpa only [T, min_eq_left hk] using he⟩
  have hcT : ∀ i < q, ∃ k ≤ m, T k = c i := by
    intro i hi
    obtain ⟨k, hk, he⟩ := hc i hi
    exact ⟨k, hk, by simpa only [T, min_eq_left hk] using he⟩
  have hdT : ∀ i < q, ∃ k ≤ m, T k = d i := by
    intro i hi
    obtain ⟨k, hk, he⟩ := hd i hi
    exact ⟨k, hk, by simpa only [T, min_eq_left hk] using he⟩
  let A := fun k : Fin p → Fin m ↦ ∀ i : Fin p, a i ≤ T (k i) ∧ T ((k i).val + 1) ≤ b i
  let B := fun k : Fin q → Fin m ↦ ∀ i : Fin q, c i ≤ T (k i) ∧ T ((k i).val + 1) ≤ d i
  let f := fun (k : Fin p → Fin m) (ω : Ω) ↦ if A k then
    ∏ i : Fin p, (N.W (T ((k i).val + 1)) (y i) ω - N.W (T (k i)) (y i) ω) else 0
  let g := fun (k : Fin q → Fin m) (ω : Ω) ↦ if B k then
    ∏ i : Fin q, (N.W (T ((k i).val + 1)) (z i) ω - N.W (T (k i)) (z i) ω) else 0
  have hf : ∀ k, MemLp (f k) 2 μ := by
    intro k
    by_cases hk : A k
    · simpa only [f, ite_eq_left hk] using OrderedWienerCrossGrid.memLp_fin_cells N T hT
        (fun i ↦ (k i).val) (OrderedWienerCrossGrid.strictMono_of_contained hsT a b hsep k hk) y
    · simpa only [f, ite_eq_right hk] using
        (memLp_const (0 : ℝ) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ)
  have hg : ∀ k, MemLp (g k) 2 μ := by
    intro k
    by_cases hk : B k
    · simpa only [g, ite_eq_left hk] using OrderedWienerCrossGrid.memLp_fin_cells N T hT
        (fun i ↦ (k i).val) (OrderedWienerCrossGrid.strictMono_of_contained hsT c d hsep' k hk) z
    · simpa only [g, ite_eq_right hk] using
        (memLp_const (0 : ℝ) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ)
  have hpair : ∀ (k : Fin p → Fin m) (l : Fin q → Fin m),
      (∫ ω, f k ω * g l ω ∂μ) = 0 := by
    intro k l
    by_cases hk : A k <;> by_cases hl : B l
    · simpa only [f, g, ite_eq_left hk, ite_eq_left hl] using
        integral_fin_cells_mul_of_ne N T hT (fun i ↦ (k i).val) (fun i ↦ (l i).val)
          (OrderedWienerCrossGrid.strictMono_of_contained hsT a b hsep k hk)
          (OrderedWienerCrossGrid.strictMono_of_contained hsT c d hsep' l hl) y z hpq
    · simp [f, g, hk, hl]
    · simp [f, g, hk, hl]
    · simp [f, g, hk, hl]
  calc
    _ = ∫ ω, (∑ k, f k ω) * (∑ l, g l ω) ∂μ := by
      congr 1
      funext ω
      rw [OrderedWienerCrossGrid.word_eq_sum_grid N hsT a b y haT hbT hab ω,
        OrderedWienerCrossGrid.word_eq_sum_grid N hsT c d z hcT hdT hcd ω]
    _ = ∑ k, ∑ l, ∫ ω, f k ω * g l ω ∂μ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hfg : ∀ k l, Integrable (fun ω ↦ f k ω * g l ω) μ :=
        fun k l ↦ (hf k).integrable_mul (hg l)
      have hsum : ∀ k, Integrable (fun ω ↦ ∑ l, f k ω * g l ω) μ :=
        fun k ↦ integrable_finsetSum Finset.univ (fun l _ ↦ hfg k l)
      rw [integral_finsetSum Finset.univ (fun k _ ↦ hsum k)]
      apply Finset.sum_congr rfl
      intro k _
      exact integral_finsetSum Finset.univ (fun l _ ↦ hfg k l)
    _ = 0 := by simp_rw [hpair, Finset.sum_const_zero]

end PAM.OrderedWienerCrossOrder
