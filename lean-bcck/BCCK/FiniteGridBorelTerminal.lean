module

public import BCCK.HeatBorelTerminal
public import BCCK.FiniteGridHeatMarkov

/-! # Finite positive-time grids with bounded Borel terminal values

Removing the endpoint leaves a strictly positive terminal increment. Exact elapsed-time
identities derive actual original-law continuous averages and integrable finite-product
transport.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.FiniteGridBorelTerminal
variable {X Ω : Type*} [MetricSpace X]

def elapsed : List (HeatCylinderMarkov.Step X) → ℝ≥0
  | [] => 0
  | (s, _) :: L => s + elapsed L

theorem sample_split (B : ℝ≥0 → Ω → X) (u : ℝ≥0) (f : X → ℝ)
    (L : List (HeatCylinderMarkov.Step X)) (T : ℝ≥0) (ω : Ω) :
    HeatBorelTerminal.sample B u f L T ω =
      HeatCylinderMarkov.sample B L T ω * f (B (T + elapsed L + u) ω) := by
  induction L generalizing T with
  | nil => simp [HeatBorelTerminal.sample, HeatCylinderMarkov.sample, elapsed]
  | cons e L ih =>
    rcases e with ⟨s, g⟩
    simp only [HeatBorelTerminal.sample, HeatCylinderMarkov.sample, elapsed, ih]
    simp only [add_assoc, mul_assoc]

theorem elapsed_steps_lt (g : ℝ≥0 → (X →ᵇ ℝ)) (L : List ℝ≥0)
    (hL : L.Pairwise (· < ·)) (cursor h : ℝ≥0) (hc : cursor < h)
    (hcursor : ∀ u ∈ L, cursor < u) (hupper : ∀ u ∈ L, u < h) :
    cursor + elapsed (FiniteGridHeatMarkov.steps g cursor L) < h := by
  induction L generalizing cursor with
  | nil => simpa only [FiniteGridHeatMarkov.steps, elapsed, add_zero] using hc
  | cons u L ih =>
    have hcu := hcursor u List.mem_cons_self
    have hpair := List.pairwise_cons.mp hL
    simp only [FiniteGridHeatMarkov.steps, dite_eq_left hcu, elapsed]
    rw [← add_assoc, add_tsub_cancel_of_le hcu.le]
    exact ih hpair.2 u (hupper u List.mem_cons_self) hpair.1
      (fun v hv ↦ hupper v (List.mem_cons_of_mem _ hv))

theorem grid_elapsed_lt (g : ℝ≥0 → (X →ᵇ ℝ)) (S : Finset ℝ≥0)
    (h : ℝ≥0) (hh : 0 < h) (hS : ∀ u ∈ S, 0 < u ∧ u ≤ h) :
    elapsed (FiniteGridHeatMarkov.steps g 0 (S.erase h).sort) < h := by
  have he := elapsed_steps_lt g (S.erase h).sort
    (S.erase h).sortedLT_sort.pairwise 0 h hh
    (fun u hu ↦ (hS u (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp hu))).1)
    (fun u hu ↦ by
      have hm := Finset.mem_erase.mp ((Finset.mem_sort _).mp hu)
      exact lt_of_le_of_ne (hS u hm.2).2 hm.1)
  simpa only [zero_add] using he

theorem sample_grid (B : ℝ≥0 → Ω → X) (g : ℝ≥0 → (X →ᵇ ℝ))
    (f : X → ℝ) (S : Finset ℝ≥0) (h : ℝ≥0) (hh : 0 < h)
    (hS : ∀ u ∈ S, 0 < u ∧ u ≤ h) (hmem : h ∈ S) (T : ℝ≥0) (ω : Ω) :
    HeatBorelTerminal.sample B
        (h - elapsed (FiniteGridHeatMarkov.steps g 0 (S.erase h).sort))
        (fun y ↦ g h y * f y) (FiniteGridHeatMarkov.steps g 0 (S.erase h).sort) T ω =
      (∏ u ∈ S, g u (B (T + u) ω)) * f (B (T + h) ω) := by
  rw [sample_split, FiniteGridHeatMarkov.sample_grid B g (S.erase h)
    (fun u hu ↦ (hS u (Finset.mem_of_mem_erase hu)).1)]
  have he := (grid_elapsed_lt g S h hh hS).le
  rw [add_assoc, add_tsub_cancel_of_le he]
  rw [← mul_assoc, Finset.prod_erase_mul _ _ hmem]

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  [SecondCountableTopology X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)

include hB hp hn hlaw hadapt hsmp in
theorem continuous_grid_average (g : ℝ≥0 → (X →ᵇ ℝ))
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (S : Finset ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (hS : ∀ u ∈ S, 0 < u ∧ u ≤ h)
    (hmem : h ∈ S) :
    Continuous (fun x ↦ ∫ ω, (∏ u ∈ S, g u (B u ω)) * f (B h ω) ∂P x) := by
  let L := FiniteGridHeatMarkov.steps g 0 (S.erase h).sort
  let u : {u : ℝ≥0 // 0 < u} := ⟨h - elapsed L,
    tsub_pos_iff_lt.mpr (grid_elapsed_lt g S h hh hS)⟩
  have hbF : ∀ y, ‖g h y * f y‖ ≤ ‖g h‖ * C := by
    intro y
    rw [norm_mul]
    exact mul_le_mul ((g h).norm_coe_le_norm y) (hb y) (norm_nonneg _) (norm_nonneg _)
  have hc := HeatBorelTerminal.continuous_average μ p P B hB hp hn hlaw u
    (fun y ↦ g h y * f y) ((g h).continuous.measurable.mul hf) (‖g h‖ * C) hbF
    ℱ hadapt hsmp (mul_nonneg (norm_nonneg _) hC) L
  simpa only [L, u, sample_grid B g f S h hh hS hmem, zero_add] using hc

include hB hp hn hlaw hadapt hsmp in
theorem integral_grid_product (g : ℝ≥0 → (X →ᵇ ℝ))
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (S : Finset ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (hS : ∀ u ∈ S, 0 < u ∧ u ≤ h)
    (hmem : h ∈ S) (x : X) (T : ℝ≥0) (w : Ω → ℝ)
    (hw : Measurable[ℱ T] w) (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    Integrable (fun ω ↦ w ω * ((∏ u ∈ S, g u (B (T + u) ω)) * f (B (T + h) ω))) (P x) ∧
    Integrable (fun ω ↦ w ω * (∫ η, (∏ u ∈ S, g u (B u η)) * f (B h η) ∂P (B T ω))) (P x) ∧
    (∫ ω, w ω * ((∏ u ∈ S, g u (B (T + u) ω)) * f (B (T + h) ω)) ∂P x) =
      ∫ ω, w ω * (∫ η, (∏ u ∈ S, g u (B u η)) * f (B h η) ∂P (B T ω)) ∂P x := by
  let L := FiniteGridHeatMarkov.steps g 0 (S.erase h).sort
  let u : {u : ℝ≥0 // 0 < u} := ⟨h - elapsed L,
    tsub_pos_iff_lt.mpr (grid_elapsed_lt g S h hh hS)⟩
  have hbF : ∀ y, ‖g h y * f y‖ ≤ ‖g h‖ * C := by
    intro y
    rw [norm_mul]
    exact mul_le_mul ((g h).norm_coe_le_norm y) (hb y) (norm_nonneg _) (norm_nonneg _)
  have he := HeatBorelTerminal.original_integral_product μ p P B hB hp hn hlaw u
    (fun y ↦ g h y * f y) ((g h).continuous.measurable.mul hf) (‖g h‖ * C) hbF
    ℱ hadapt hsmp (mul_nonneg (norm_nonneg _) hC) L x T w hw D hD hbw
  simpa only [L, u, sample_grid B g f S h hh hS hmem, zero_add] using he

end BCCK.FiniteGridBorelTerminal
