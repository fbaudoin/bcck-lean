module

public import PAM.OrderedWienerCrossGrid
public import PAM.OrderedWienerFiniteSum
public import PAM.OrderedWienerTimeOverlap

/-!
# Common-refinement pairing of arbitrary ordered rectangles

Actual ordered words are expanded on a common grid, paired using actual noise
independence, and summed with no higher isometry or density premise.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerRectanglePairing

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Common-refinement covariance for two arbitrary ordered rectangles. Every
sum and integral is justified from actual L² membership of the refined words. -/
theorem integral_word_mul_commonGrid {m n : ℕ} (t : ℕ → ℝ≥0)
    (ht : Monotone t) (hs : StrictMonoOn t (Iic m))
    (a b c d : ℕ → ℝ≥0) (y z : ℕ → V)
    (ha : ∀ i < n, ∃ p ≤ m, t p = a i)
    (hb : ∀ i < n, ∃ p ≤ m, t p = b i)
    (hc : ∀ i < n, ∃ p ≤ m, t p = c i)
    (hd : ∀ i < n, ∃ p ≤ m, t p = d i)
    (hab : ∀ i < n, a i ≤ b i) (hcd : ∀ i < n, c i ≤ d i)
    (hsep : ∀ i j, i < j → j < n → b i ≤ a j)
    (hsep' : ∀ i j, i < j → j < n → d i ≤ c j) :
    (∫ ω, OrderedWienerRectangles.word N a b y n ω *
      OrderedWienerRectangles.word N c d z n ω ∂μ) =
      ∏ i : Fin n, ∑ j : Fin m,
        if (a i ≤ t j ∧ t (j.val + 1) ≤ b i) ∧ (c i ≤ t j ∧ t (j.val + 1) ≤ d i) then
          ((t (j.val + 1) : ℝ) - t j) * N.covariance (y i) (z i) else 0 := by
  classical
  have := N.gaussian.isProbabilityMeasure
  let A := fun k : Fin n → Fin m ↦ ∀ i : Fin n, a i ≤ t (k i) ∧ t ((k i).val + 1) ≤ b i
  let B := fun k : Fin n → Fin m ↦ ∀ i : Fin n, c i ≤ t (k i) ∧ t ((k i).val + 1) ≤ d i
  let f := fun (k : Fin n → Fin m) (ω : Ω) ↦ if A k then
    ∏ i : Fin n, (N.W (t ((k i).val + 1)) (y i) ω - N.W (t (k i)) (y i) ω) else 0
  let g := fun (k : Fin n → Fin m) (ω : Ω) ↦ if B k then
    ∏ i : Fin n, (N.W (t ((k i).val + 1)) (z i) ω - N.W (t (k i)) (z i) ω) else 0
  have hf : ∀ k, MemLp (f k) 2 μ := by
    intro k
    by_cases hk : A k
    · simpa only [f, ite_eq_left hk] using OrderedWienerCrossGrid.memLp_fin_cells N t ht
        (fun i ↦ (k i).val) (OrderedWienerCrossGrid.strictMono_of_contained hs a b hsep k hk) y
    · simpa only [f, ite_eq_right hk] using (memLp_const (0 : ℝ) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ)
  have hg : ∀ k, MemLp (g k) 2 μ := by
    intro k
    by_cases hk : B k
    · simpa only [g, ite_eq_left hk] using OrderedWienerCrossGrid.memLp_fin_cells N t ht
        (fun i ↦ (k i).val) (OrderedWienerCrossGrid.strictMono_of_contained hs c d hsep' k hk) z
    · simpa only [g, ite_eq_right hk] using (memLp_const (0 : ℝ) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ)
  have hpair : ∀ k l : Fin n → Fin m,
      (∫ ω, f k ω * g l ω ∂μ) = if A k ∧ B l then
        if k = l then ∏ i : Fin n,
          ((t ((k i).val + 1) : ℝ) - t (k i)) * N.covariance (y i) (z i) else 0
      else 0 := by
    intro k l
    by_cases hk : A k <;> by_cases hl : B l
    · have hp := OrderedWienerCrossGrid.integral_fin_cells_mul N t ht
        (fun i ↦ (k i).val) (fun i ↦ (l i).val)
        (OrderedWienerCrossGrid.strictMono_of_contained hs a b hsep k hk)
        (OrderedWienerCrossGrid.strictMono_of_contained hs c d hsep' l hl) y z
      have heq : (fun i ↦ (k i).val) = (fun i ↦ (l i).val) ↔ k = l := by
        constructor
        · intro h
          funext i
          exact Fin.ext (congrFun h i)
        · intro h
          rw [h]
      by_cases hkl : k = l
      · simpa only [f, g, ite_eq_left hk, ite_eq_left hl, hk, hl, and_self,
          ↓reduceIte, ite_eq_left hkl, ite_eq_left (heq.mpr hkl)] using hp
      · simpa only [f, g, ite_eq_left hk, ite_eq_left hl, hk, hl, and_self,
          ↓reduceIte, ite_eq_right hkl, ite_eq_right (fun h ↦ hkl (heq.mp h))] using hp
    · simp [f, g, hk, hl]
    · simp [f, g, hk, hl]
    · simp [f, g, hk, hl]
  calc
    _ = ∫ ω, (∑ k, f k ω) * (∑ l, g l ω) ∂μ := by
      congr 1
      funext ω
      rw [OrderedWienerCrossGrid.word_eq_sum_grid N hs a b y ha hb hab ω,
        OrderedWienerCrossGrid.word_eq_sum_grid N hs c d z hc hd hcd ω]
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
    _ = _ := by
      simp_rw [hpair]
      convert OrderedWienerFiniteSum.sum_admissible_diagonal
        (fun (i : Fin n) (j : Fin m) ↦ a i ≤ t j ∧ t (j.val + 1) ≤ b i)
        (fun (i : Fin n) (j : Fin m) ↦ c i ≤ t j ∧ t (j.val + 1) ≤ d i)
        (fun (i : Fin n) (j : Fin m) ↦ ((t (j.val + 1) : ℝ) - t j) * N.covariance (y i) (z i))
        using 1
      · apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [A, B]
        split_ifs <;> rfl
      · apply Finset.prod_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> rfl

/-- The exact signed covariance formula for arbitrary equal-order ordered
rectangles, with no common-grid hypothesis remaining. -/
theorem integral_word_mul (a b c d : ℕ → ℝ≥0) (y z : ℕ → V) (n : ℕ)
    (hab : ∀ i < n, a i ≤ b i) (hcd : ∀ i < n, c i ≤ d i)
    (hsep : ∀ i j, i < j → j < n → b i ≤ a j)
    (hsep' : ∀ i j, i < j → j < n → d i ≤ c j) :
    (∫ ω, OrderedWienerRectangles.word N a b y n ω *
      OrderedWienerRectangles.word N c d z n ω ∂μ) =
      ∏ i : Fin n,
        HilbertStepEnergy.timeMeasure.real (Ioc (a i) (b i) ∩ Ioc (c i) (d i)) *
          N.covariance (y i) (z i) := by
  obtain ⟨m, t, hs, ha, hb, hc, hd⟩ :=
    OrderedWienerRefinement.exists_common_grid a b c d n n
  let T := fun k ↦ t (min k m)
  have hT : Monotone T := OrderedWienerRefinement.monotone_gridExtension hs
  have hsT : StrictMonoOn T (Iic m) := by
    intro i hi j hj hij
    simpa only [T, min_eq_left (show i ≤ m from hi), min_eq_left (show j ≤ m from hj)] using hs hi hj hij
  have haT : ∀ i < n, ∃ p ≤ m, T p = a i := by
    intro i hi
    obtain ⟨p, hp, he⟩ := ha i hi
    exact ⟨p, hp, by simpa only [T, min_eq_left hp] using he⟩
  have hbT : ∀ i < n, ∃ p ≤ m, T p = b i := by
    intro i hi
    obtain ⟨p, hp, he⟩ := hb i hi
    exact ⟨p, hp, by simpa only [T, min_eq_left hp] using he⟩
  have hcT : ∀ i < n, ∃ p ≤ m, T p = c i := by
    intro i hi
    obtain ⟨p, hp, he⟩ := hc i hi
    exact ⟨p, hp, by simpa only [T, min_eq_left hp] using he⟩
  have hdT : ∀ i < n, ∃ p ≤ m, T p = d i := by
    intro i hi
    obtain ⟨p, hp, he⟩ := hd i hi
    exact ⟨p, hp, by simpa only [T, min_eq_left hp] using he⟩
  rw [integral_word_mul_commonGrid N T hT hsT a b c d y z
    haT hbT hcT hdT hab hcd hsep hsep']
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = (∑ j : Fin m,
        if (a i ≤ T j ∧ T (j.val + 1) ≤ b i) ∧ (c i ≤ T j ∧ T (j.val + 1) ≤ d i) then
          ((T (j.val + 1) : ℝ) - T j) else 0) * N.covariance (y i) (z i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by
      rw [OrderedWienerTimeOverlap.sum_cells_overlap hsT (a i) (b i) (c i) (d i)
        (haT i i.isLt) (hbT i i.isLt) (hcT i i.isLt) (hdT i i.isLt)]

end PAM.OrderedWienerRectanglePairing
