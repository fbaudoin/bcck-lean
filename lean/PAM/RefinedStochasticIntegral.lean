module

public import PAM.PartitionItoIdentification
public import PAM.CommonTimeRefinement

/-!
# Regrouping arbitrary finite interval/site presentations

An interval presentation may overlap in time and repeat spatial sites. On a
common endpoint grid, its coefficients are added at each site of each cell.
All coefficients remain arbitrary L² random variables measurable in the past
at their original left endpoints. Physical masses are absorbed in them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators Classical

namespace PAM.RefinedStochasticIntegral

variable {Ω V ι : Type*}

/-- The actual spatial step field represented by finite interval/site data. -/
noncomputable def field (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V)
    (H : ι → Ω → ℝ) (s : ℝ≥0) (x : V) (ω : Ω) : ℝ :=
  ∑ i ∈ F, if y i = x then PredictableStep.step (a i) (b i) (H i) s ω else 0

/-- The coefficient on one cell at one site, after all active rows are added. -/
noncomputable def coefficient (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V)
    (H : ι → Ω → ℝ) (t : ℕ → ℝ≥0) (k : ℕ) (x : V) (ω : Ω) : ℝ :=
  ∑ i ∈ F, if y i = x then
    if a i ≤ t k ∧ t (k + 1) ≤ b i then H i ω else 0 else 0

/-- Finite site regrouping on a cell, including repeated sites and extra sites
with zero coefficients. This identity is purely algebraic. -/
theorem sum_coefficient_mul (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V)
    (H : ι → Ω → ℝ) (t : ℕ → ℝ≥0) (k : ℕ) (S : Finset V)
    (hy : ∀ i ∈ F, y i ∈ S) (D : V → ℝ) (ω : Ω) :
    (∑ x ∈ S, coefficient F a b y H t k x ω * D x) =
      ∑ i ∈ F, if a i ≤ t k ∧ t (k + 1) ≤ b i then H i ω * D (y i) else 0 := by
  simp only [coefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (y i)]
  · by_cases h : a i ≤ t k ∧ t (k + 1) ≤ b i <;> simp [h]
  · intro x hx hxy
    simp [Ne.symm hxy]
  · exact fun h ↦ False.elim (h (hy i hi))

/-- A cell coefficient is the represented field at its right endpoint when
no original left endpoint lies strictly inside that cell. -/
theorem coefficient_eq_field (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V)
    (H : ι → Ω → ℝ) (t : ℕ → ℝ≥0) (k : ℕ)
    (hcell : ∀ i ∈ F, a i < t (k + 1) ↔ a i ≤ t k) :
    coefficient F a b y H t k = field F a b y H (t (k + 1)) := by
  funext x ω
  apply Finset.sum_congr rfl
  intro i hi
  simp only [PredictableStep.step, indicator_apply, mem_Ioc]
  simp only [hcell i hi]

/-- Any exact subdivision of each original increment gives the common-grid
integral after site regrouping. No probability assumption is needed. -/
theorem integral_eq_refined (W : ℝ≥0 → V → Ω → ℝ) (F : Finset ι)
    (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) (hy : ∀ i ∈ F, y i ∈ S)
    (hdelta : ∀ i ∈ F, ∀ ω, W (b i) (y i) ω - W (a i) (y i) ω =
      ∑ k ∈ Finset.range n, if a i ≤ t k ∧ t (k + 1) ≤ b i then
        W (t (k + 1)) (y i) ω - W (t k) (y i) ω else 0) :
    SimpleStochasticIntegral.sumIntegral F H
        (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω) =
      PartitionItoIsometry.partitionIntegral W (Finset.range n) (fun _ ↦ S)
        t (fun k ↦ t (k + 1)) (fun _ x ↦ x) (coefficient F a b y H t) := by
  funext ω
  simp only [PartitionItoIsometry.partitionIntegral, SimpleStochasticIntegral.sumIntegral]
  simp_rw [sum_coefficient_mul F a b y H t _ S hy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hdelta i hi ω, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp

/-- Exact refinement on any ordered grid containing all original endpoints. -/
theorem integral_eq_refined_of_grid (W : ℝ≥0 → V → Ω → ℝ) (F : Finset ι)
    (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) (hy : ∀ i ∈ F, y i ∈ S)
    (ht : StrictMonoOn t (Iic n))
    (ha : ∀ i ∈ F, ∃ p ≤ n, t p = a i) (hb : ∀ i ∈ F, ∃ p ≤ n, t p = b i)
    (hab : ∀ i ∈ F, a i ≤ b i) :
    SimpleStochasticIntegral.sumIntegral F H
        (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω) =
      PartitionItoIsometry.partitionIntegral W (Finset.range n) (fun _ ↦ S)
        t (fun k ↦ t (k + 1)) (fun _ x ↦ x) (coefficient F a b y H t) := by
  apply integral_eq_refined W F a b y H n t S hy
  intro i hi ω
  simpa only [Finset.sum_filter] using
    CommonTimeRefinement.increment_eq_sum_cells ht (ha i hi) (hb i hi) (hab i hi)
      (fun s ↦ W s (y i) ω)

/-- On a grid containing the left endpoints, the cell coefficients equal the
actual field at the right endpoint, with duplicate sites already grouped. -/
theorem coefficient_eq_field_of_grid (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V)
    (H : ι → Ω → ℝ) {n : ℕ} {t : ℕ → ℝ≥0} (ht : StrictMonoOn t (Iic n))
    (ha : ∀ i ∈ F, ∃ p ≤ n, t p = a i) {k : ℕ} (hk : k < n) :
    coefficient F a b y H t k = field F a b y H (t (k + 1)) := by
  apply coefficient_eq_field
  intro i hi
  simpa only [le_refl, and_true] using
    CommonTimeRefinement.active_iff_contains_cell ht hk (ha i hi) (b := t (k + 1))

/-- Arbitrary finite presentations of the same actual step field give exactly
identical increment sums. Intervals may overlap and sites may repeat. A common
endpoint/site refinement is constructed in the proof; no stochastic law,
measurability, or integrability is assumed for this algebraic identity. -/
theorem integral_eq_of_field_eq {κ : Type*} (W : ℝ≥0 → V → Ω → ℝ)
    (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (G : Finset κ) (c d : κ → ℝ≥0) (z : κ → V) (K : κ → Ω → ℝ)
    (hab : ∀ i ∈ F, a i ≤ b i) (hcd : ∀ j ∈ G, c j ≤ d j)
    (hfield : field F a b y H = field G c d z K) :
    SimpleStochasticIntegral.sumIntegral F H
        (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω) =
      SimpleStochasticIntegral.sumIntegral G K
        (fun j ω ↦ W (d j) (z j) ω - W (c j) (z j) ω) := by
  let E := (F.image a ∪ F.image b) ∪ (G.image c ∪ G.image d)
  obtain ⟨n, t, ht, hgrid⟩ := CommonTimeRefinement.exists_grid E
  have ha i (hi : i ∈ F) := hgrid (a i) (by simp [E, Finset.mem_image_of_mem a hi])
  have hb i (hi : i ∈ F) := hgrid (b i) (by simp [E, Finset.mem_image_of_mem b hi])
  have hc j (hj : j ∈ G) := hgrid (c j) (by simp [E, Finset.mem_image_of_mem c hj])
  have hd j (hj : j ∈ G) := hgrid (d j) (by simp [E, Finset.mem_image_of_mem d hj])
  let S := F.image y ∪ G.image z
  rw [integral_eq_refined_of_grid W F a b y H n t S
    (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem y hi)) ht ha hb hab,
    integral_eq_refined_of_grid W G c d z K n t S
    (fun j hj ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem z hj)) ht hc hd hcd]
  funext ω
  apply Finset.sum_congr rfl
  intro k hk
  have hcoeff : coefficient F a b y H t k = coefficient G c d z K t k := by
    rw [coefficient_eq_field_of_grid F a b y H ht ha (Finset.mem_range.mp hk),
      coefficient_eq_field_of_grid G c d z K ht hc (Finset.mem_range.mp hk), hfield]
  simp only [SimpleStochasticIntegral.sumIntegral, hcoeff]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every spatial coordinate of the represented field is actually strongly
predictable. Overlapping intervals and repeated sites require no restriction. -/
theorem stronglyPredictable_field (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (hHm : ∀ i ∈ F, Measurable[𝓕 (a i)] (H i)) (x : V) :
    IsStronglyPredictable 𝓕 (fun s ω ↦ field F a b y H s x ω) := by
  simpa only [field, Finset.sum_filter] using
    PredictableStep.stronglyPredictable_finset_sum 𝓕 (F.filter (fun i ↦ y i = x))
      a b H (fun i hi ↦ hHm i (Finset.mem_of_mem_filter i hi))

/-- Regrouped coefficients are measurable at the cell's left endpoint and
remain L². Refinement uses filtration monotonicity, without right continuity. -/
theorem coefficient_admissible (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (hHm : ∀ i ∈ F, Measurable[𝓕 (a i)] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ) (t : ℕ → ℝ≥0) (k : ℕ) (x : V) :
    Measurable[𝓕 (t k)] (coefficient F a b y H t k x) ∧
      MemLp (coefficient F a b y H t k x) 2 μ := by
  constructor
  · apply Finset.measurable_sum
    intro i hi
    by_cases hy : y i = x
    · by_cases h : a i ≤ t k ∧ t (k + 1) ≤ b i
      · simpa [hy, h] using (hHm i hi).mono (𝓕.mono h.1) le_rfl
      · simp only [hy, h, ite_true, ite_false]
        exact measurable_const
    · simp only [hy, ite_false]
      exact measurable_const
  · apply memLp_finsetSum
    intro i hi
    by_cases hy : y i = x
    · by_cases h : a i ≤ t k ∧ t (k + 1) ≤ b i
      · simpa [hy, h] using hH i hi
      · simp only [hy, h, ite_true, ite_false]
        exact MemLp.zero
    · simp only [hy, ite_false]
      exact MemLp.zero

/-- The explicit expected covariance energy on a common endpoint/site grid. -/
noncomputable def energy (Λ : V → V → ℝ) (F : Finset ι)
    (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) : ℝ :=
  PartitionItoIdentification.energy (μ := μ) Λ (Finset.range n) (fun _ ↦ S)
    t (fun k ↦ t (k + 1)) (fun _ x ↦ x) (coefficient F a b y H t)

variable [μ.IsComplete]

/-- Arbitrary overlapping finite interval/site sums satisfy the common-grid
Itô identity after active coefficients at each site have been added. This
proves L² membership and zero mean as well as the explicit covariance energy. -/
theorem memLp_mean_energy (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (hab : ∀ i ∈ F, a i ≤ b i)
    (hHm : ∀ i ∈ F,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ)
    (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) (hy : ∀ i ∈ F, y i ∈ S)
    (ht : StrictMonoOn t (Iic n))
    (ha : ∀ i ∈ F, ∃ p ≤ n, t p = a i) (hb : ∀ i ∈ F, ∃ p ≤ n, t p = b i) :
    MemLp (SimpleStochasticIntegral.sumIntegral F H
      (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω)) 2 μ ∧
    (∫ ω, SimpleStochasticIntegral.sumIntegral F H
      (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω) ω ∂μ) = 0 ∧
    (∫ ω, (SimpleStochasticIntegral.sumIntegral F H
      (fun i ω ↦ W (b i) (y i) ω - W (a i) (y i) ω) ω)^2 ∂μ) =
      energy (μ := μ) Λ F a b y H n t S := by
  rw [integral_eq_refined_of_grid W F a b y H n t S hy ht ha hb hab]
  apply PartitionItoIsometry.partition_memLp_mean_isometry W Λ hWm hG hcenter hmoment
  · intro k hk
    exact ht.monotoneOn (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega)
      (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega) (by omega)
  · intro k hk l hl hkl
    exact ht.monotoneOn
      (by simp only [mem_Iic]; have := Finset.mem_range.mp hk; omega)
      (by simp only [mem_Iic]; have := Finset.mem_range.mp hl; omega) (by omega)
  · intro k hk x hx
    exact (coefficient_admissible _ F a b y H hHm hH t k x).1
  · intro k hk x hx
    exact (coefficient_admissible _ F a b y H hHm hH t k x).2

/-- Changing either the time refinement or the finite site superset leaves
its expected covariance energy unchanged. Both refinements are constructed
from the same arbitrary admissible interval presentation. -/
theorem energy_eq_of_grids (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    (F : Finset ι) (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (hab : ∀ i ∈ F, a i ≤ b i)
    (hHm : ∀ i ∈ F,
      Measurable[SpatialNoiseFiltration.completedNatural W hWm μ (a i)] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ)
    (n m : ℕ) (t u : ℕ → ℝ≥0) (S T : Finset V)
    (hyS : ∀ i ∈ F, y i ∈ S) (hyT : ∀ i ∈ F, y i ∈ T)
    (ht : StrictMonoOn t (Iic n)) (hu : StrictMonoOn u (Iic m))
    (ha : ∀ i ∈ F, ∃ p ≤ n, t p = a i) (hb : ∀ i ∈ F, ∃ p ≤ n, t p = b i)
    (hc : ∀ i ∈ F, ∃ p ≤ m, u p = a i) (hd : ∀ i ∈ F, ∃ p ≤ m, u p = b i) :
    energy (μ := μ) Λ F a b y H n t S = energy (μ := μ) Λ F a b y H m u T :=
  (memLp_mean_energy W Λ hWm hG hcenter hmoment F a b y H hab hHm hH
    n t S hyS ht ha hb).2.2.symm.trans
      (memLp_mean_energy W Λ hWm hG hcenter hmoment F a b y H hab hHm hH
        m u T hyT hu hc hd).2.2

end PAM.RefinedStochasticIntegral
