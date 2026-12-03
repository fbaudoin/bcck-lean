module

public import BCCK.HeatCylinderMarkov
public import Mathlib.Data.Finset.Sort

/-! # Genuine original Markov transport on arbitrary finite positive time grids

Sorting an actual finite grid constructs strictly positive successive increments.
The resulting original cylinder is proved equal to the literal grid product;
original-law transport therefore applies without supplied finite-dimensional laws.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.FiniteGridHeatMarkov
variable {X Ω : Type*} [MetricSpace X]

/-- Actual positive increments of sorted observation times; invalid backwards times are skipped. -/
def steps (f : ℝ≥0 → (X →ᵇ ℝ)) (cursor : ℝ≥0) : List ℝ≥0 → List (HeatCylinderMarkov.Step X)
  | [] => []
  | u :: L => if h : cursor < u then
      (⟨u - cursor, tsub_pos_iff_lt.mpr h⟩, f u) :: steps f u L else steps f cursor L

/-- On increasing future times the constructed cylinder is EXACTLY the original grid product. -/
theorem sample_steps (B : ℝ≥0 → Ω → X) (f : ℝ≥0 → (X →ᵇ ℝ))
    (L : List ℝ≥0) (hL : L.Pairwise (· < ·)) (cursor : ℝ≥0)
    (hcursor : ∀ u ∈ L, cursor < u) (T : ℝ≥0) (ω : Ω) :
    HeatCylinderMarkov.sample B (steps f cursor L) (T + cursor) ω =
      (L.map (fun u ↦ f u (B (T + u) ω))).prod := by
  induction L generalizing cursor with
  | nil => rfl
  | cons u L ih =>
    have hcu := hcursor u List.mem_cons_self
    have hpair := List.pairwise_cons.mp hL
    have htime : (T + cursor) + (u - cursor) = T + u := by
      rw [add_assoc, add_tsub_cancel_of_le hcu.le]
    simp only [steps, dite_eq_left hcu, HeatCylinderMarkov.sample, htime,
      List.map_cons, List.prod_cons]
    rw [ih hpair.2 u hpair.1]

/-- Sorting an ACTUAL positive finite grid gives its exact finite-product representation. -/
theorem sample_grid (B : ℝ≥0 → Ω → X) (f : ℝ≥0 → (X →ᵇ ℝ)) (S : Finset ℝ≥0)
    (hS : ∀ u ∈ S, 0 < u) (T : ℝ≥0) (ω : Ω) :
    HeatCylinderMarkov.sample B (steps f 0 S.sort) T ω = ∏ u ∈ S, f u (B (T + u) ω) := by
  have hh := sample_steps B f S.sort S.sortedLT_sort.pairwise 0
    (fun u hu ↦ hS u ((Finset.mem_sort _).mp hu)) T ω
  rw [add_zero] at hh
  rw [hh]
  exact ((Finset.sort_perm_toList S (· ≤ ·)).map _).prod_eq.trans (S.prod_map_toList _)

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- Literal finite grid products are integrable under every genuine finite original law. -/
theorem integrable_grid (Q : Measure Ω) [IsFiniteMeasure Q]
    (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
    (f : ℝ≥0 → (X →ᵇ ℝ)) (S : Finset ℝ≥0) (hS : ∀ u ∈ S, 0 < u) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∏ u ∈ S, f u (B (T + u) ω)) Q := by
  exact (HeatCylinderMarkov.integrable_sample Q B hB (steps f 0 S.sort) T).congr
    (Eventually.of_forall (sample_grid B f S hS T))

variable [SecondCountableTopology X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)

include hB hp hn hlaw hadapt hsmp in
/-- The original process transports EVERY actual finite positive-grid product through P_(B_T). -/
theorem integral_product (f : ℝ≥0 → (X →ᵇ ℝ)) (S : Finset ℝ≥0)
    (hS : ∀ u ∈ S, 0 < u) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    (∫ ω, w ω * (∏ u ∈ S, f u (B (T + u) ω)) ∂P x) =
      ∫ ω, w ω * (∫ η, (∏ u ∈ S, f u (B u η)) ∂P (B T ω)) ∂P x := by
  have hh := HeatCylinderMarkov.original_integral_product μ p P B hB hp hn hlaw ℱ hadapt hsmp
    (steps f 0 S.sort) x T w hw D hD hbw
  simpa only [sample_grid B f S hS, zero_add] using hh

end BCCK.FiniteGridHeatMarkov
