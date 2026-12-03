module

public import PAM.SpatialNoiseFiltration

/-!
# Finite refinement of elementary stochastic sums

Time increments telescope under every finite subdivision. For ordered subdivision
points the associated left-endpoint step processes agree pointwise as well, and
left-endpoint measurable L² coefficients remain admissible at each refined time.
Repeated spatial sites can be grouped by adding their coefficients. These are
exact identities for supplied presentations, not a construction of the completed
predictable integral or a proof of density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal BigOperators

namespace PAM.StochasticRefinement

variable {Ω V ι : Type*}

/-- Splitting one common time interval leaves its finite spatial increment sum
unchanged, pointwise. This algebraic identity does not need a stochastic law. -/
theorem sumIntegral_split (W : ℝ≥0 → V → Ω → ℝ) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (a b c : ℝ≥0) :
    SimpleStochasticIntegral.sumIntegral F H (fun i ω ↦ W c (y i) ω - W a (y i) ω) =
      fun ω ↦ SimpleStochasticIntegral.sumIntegral F H
          (fun i ω ↦ W b (y i) ω - W a (y i) ω) ω +
        SimpleStochasticIntegral.sumIntegral F H
          (fun i ω ↦ W c (y i) ω - W b (y i) ω) ω := by
  funext ω
  simp only [SimpleStochasticIntegral.sumIntegral, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Every finite chain of time increments telescopes exactly, including the
empty chain. No ordering hypothesis is needed for the algebraic identity. -/
theorem sumIntegral_refine (W : ℝ≥0 → V → Ω → ℝ) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    (fun ω ↦ ∑ k ∈ Finset.range n, SimpleStochasticIntegral.sumIntegral F H
      (fun i ω ↦ W (t (k + 1)) (y i) ω - W (t k) (y i) ω) ω) =
      SimpleStochasticIntegral.sumIntegral F H
        (fun i ω ↦ W (t n) (y i) ω - W (t 0) (y i) ω) := by
  funext ω
  simp only [SimpleStochasticIntegral.sumIntegral]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ W (t k) (y i) ω) n]

/-- Splitting `(a,c]` into `(a,b]` and `(b,c]` preserves its actual elementary
process, including the values at both interval boundaries. -/
theorem step_split (a b c : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c) (H : Ω → ℝ) :
    PredictableStep.step a c H =
      fun t ω ↦ PredictableStep.step a b H t ω + PredictableStep.step b c H t ω := by
  funext t ω
  simp only [PredictableStep.step]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le (le_refl b))]

/-- A finite ordered subdivision preserves the entire elementary time process
pointwise, so the compatibility concerns both processes and increment sums. -/
theorem step_refine (t : ℕ → ℝ≥0) (n : ℕ) (ht : MonotoneOn t (Iic n)) (H : Ω → ℝ) :
    PredictableStep.step (t 0) (t n) H =
      fun s ω ↦ ∑ k ∈ Finset.range n, PredictableStep.step (t k) (t (k + 1)) H s ω := by
  induction n with
  | zero =>
      funext s ω
      simp [PredictableStep.step]
  | succ n ih =>
      have htn : MonotoneOn t (Iic n) := ht.mono (Iic_subset_Iic.mpr (Nat.le_succ n))
      rw [step_split (t 0) (t n) (t (n + 1))
        (ht (by simp) (by simp) (Nat.zero_le n))
        (ht (by simp) (by simp) (Nat.le_succ n)), ih htn]
      funext s ω
      simp only [Finset.sum_range_succ]

/-- Repeated spatial sites in a common time interval may be merged by summing
all coefficients at that site. This is an exact pointwise presentation identity. -/
theorem sumIntegral_group_sites (W : ℝ≥0 → V → Ω → ℝ) (F : Finset ι)
    (y : ι → V) (H : ι → Ω → ℝ) (a b : ℝ≥0) :
    SimpleStochasticIntegral.sumIntegral F H
        (fun i ω ↦ W b (y i) ω - W a (y i) ω) =
      SimpleStochasticIntegral.sumIntegral (F.image y)
        (fun x ω ↦ ∑ i ∈ F.filter (fun i ↦ y i = x), H i ω)
        (fun x ω ↦ W b x ω - W a x ω) := by
  classical
  funext ω
  simp only [SimpleStochasticIntegral.sumIntegral, Finset.sum_mul]
  symm
  calc
    _ = ∑ x ∈ F.image y, ∑ i ∈ F.filter (fun i ↦ y i = x),
        H i ω * (W b (y i) ω - W a (y i) ω) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ hi ↦ Finset.mem_image_of_mem y hi) _

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Refinement preserves coefficient admissibility for any filtration. The
coefficient stays L² and each refined step is strongly predictable. There is no
right-continuity or completeness premise in this purely filtered fact. -/
theorem refined_coefficients (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (t : ℕ → ℝ≥0) (n : ℕ) (ht : MonotoneOn t (Iic n)) (H : Ω → ℝ)
    (hHm : Measurable[𝓕 (t 0)] H) (hH : MemLp H 2 μ) :
    ∀ k ∈ Finset.range n, Measurable[𝓕 (t k)] H ∧ MemLp H 2 μ ∧
      IsStronglyPredictable 𝓕 (PredictableStep.step (t k) (t (k + 1)) H) := by
  intro k hk
  have htk : t 0 ≤ t k := ht (by simp) (by simpa using (Finset.mem_range.mp hk).le)
    (Nat.zero_le k)
  have hm : Measurable[𝓕 (t k)] H := hHm.mono (𝓕.mono htk) le_rfl
  exact ⟨hm, hH, PredictableStep.stronglyPredictable_step 𝓕 _ _ _ hm⟩

/-- The grouped coefficient at every site stays measurable in the same past
sigma algebra and square integrable. No independence or boundedness is required. -/
theorem grouped_coefficients (m : MeasurableSpace Ω) (F : Finset ι) (y : ι → V)
    (H : ι → Ω → ℝ) (hHm : ∀ i ∈ F, Measurable[m] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ) (x : V) :
    Measurable[m] (fun ω ↦ ∑ i ∈ F.filter (fun i ↦ y i = x), H i ω) ∧
      MemLp (fun ω ↦ ∑ i ∈ F.filter (fun i ↦ y i = x), H i ω) 2 μ := by
  classical
  exact ⟨Finset.measurable_sum _
      (fun i hi ↦ hHm i (Finset.mem_of_mem_filter i hi)),
    memLp_finsetSum _ (fun i hi ↦ hH i (Finset.mem_of_mem_filter i hi))⟩

end PAM.StochasticRefinement
