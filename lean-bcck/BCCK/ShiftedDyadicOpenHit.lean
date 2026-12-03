module

public import BCCK.DyadicCollarGrid
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Open path hits on a finite interval are increasing unions of dyadic observations -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
noncomputable section

namespace BCCK.ShiftedDyadicOpenHit

/-- The observation at index k of the shifted dyadic grid. -/
def observation (δ L : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  δ + (k : ℝ≥0)*DyadicCollarGrid.step L n

/-- All dyadic observations, including both endpoints. -/
def grid (δ L : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range (2^n+1)).image (observation δ L n)

theorem mem_grid (δ L : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    t ∈ grid δ L n ↔ ∃ k : ℕ, k ≤ 2^n ∧ observation δ L n k = t := by
  simp only [grid,Finset.mem_image,Finset.mem_range,Nat.lt_succ_iff]

theorem start_mem (δ L : ℝ≥0) (n : ℕ) : δ ∈ grid δ L n := by
  exact (mem_grid δ L n δ).mpr ⟨0, Nat.zero_le _, by simp [observation]⟩

theorem grid_mem_interval (δ L : ℝ≥0) (n : ℕ) (t : ℝ≥0) (ht : t ∈ grid δ L n) :
    t ∈ Icc δ (δ+L) := by
  obtain ⟨k,hk,rfl⟩ := (mem_grid δ L n t).mp ht
  refine ⟨le_self_add,add_le_add_right ?_ δ⟩
  have hcast : (k:ℝ≥0) ≤ (2:ℝ≥0)^n := by exact_mod_cast hk
  calc
    _ ≤ (2:ℝ≥0)^n*DyadicCollarGrid.step L n :=
      mul_le_mul_of_nonneg_right hcast (zero_le : 0 ≤ DyadicCollarGrid.step L n)
    _ = L := by rw [DyadicCollarGrid.step,mul_div_cancel₀ _ (by positivity)]

theorem monotone_grid (δ L : ℝ≥0) : Monotone (grid δ L) := by
  apply monotone_nat_of_le_succ
  intro n t ht
  obtain ⟨k,hk,rfl⟩ := (mem_grid δ L n t).mp ht
  apply (mem_grid δ L (n+1) _).mpr
  refine ⟨2*k,?_ ,?_⟩
  · simpa only [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 2 hk
  · dsimp only [observation]
    push_cast
    rw [mul_comm (2 : ℝ≥0) (k : ℝ≥0),mul_assoc,DyadicCollarGrid.step_succ]

/-- The inclusive shifted grid meets every neighborhood of every time in the interval. -/
theorem grid_hits_open (δ L : ℝ≥0) (t : ℝ≥0) (ht : t ∈ Icc δ (δ+L))
    (V : Set ℝ≥0) (hV : IsOpen V) (htV : t ∈ V) : ∃ n, ∃ s ∈ grid δ L n, s ∈ V := by
  by_cases hL : L = 0
  · have he : t = δ := le_antisymm (by simpa only [hL,add_zero] using ht.2) ht.1
    subst t
    exact ⟨0,δ,start_mem δ L 0,htV⟩
  let u := t-δ
  have hu : δ+u = t := by dsimp [u]; exact add_tsub_cancel_of_le ht.1
  have huL : u ≤ L := tsub_le_iff_right.mpr (by simpa only [add_comm] using ht.2)
  let W : Set ℝ≥0 := (fun s ↦ δ+s) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.add continuous_id)
  have huW : u ∈ W := by change δ+u ∈ V; rwa [hu]
  obtain ⟨n,s,hs,hsV⟩ := DyadicCollarGrid.hits_open L (pos_iff_ne_zero.mpr hL) u huL W hW huW
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨n,_,(mem_grid δ L n _).mpr ⟨k,(Finset.mem_Icc.mp hk).2,rfl⟩,hsV⟩

variable {Ω X : Type*} [TopologicalSpace X]

/-- The original event of a hit of the given set in the whole shifted interval. -/
def pathHit (Y : ℝ≥0 → Ω → X) (U : Set X) (δ L : ℝ≥0) : Set Ω :=
  {ω | ∃ t ∈ Icc δ (δ+L), Y t ω ∈ U}

/-- The event that at least one observation at the dyadic level has hit. -/
def gridHit (Y : ℝ≥0 → Ω → X) (U : Set X) (δ L : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∃ t ∈ grid δ L n, Y t ω ∈ U}

omit [TopologicalSpace X] in
theorem monotone_hit (Y : ℝ≥0 → Ω → X) (U : Set X) (δ L : ℝ≥0) :
    Monotone (gridHit Y U δ L) := by
  intro n m hnm ω hω
  obtain ⟨t,ht,htU⟩ := hω
  exact ⟨t,monotone_grid δ L hnm ht,htU⟩

theorem pathHit_eq_iUnion (Y : ℝ≥0 → Ω → X) (hc : ∀ ω, Continuous (fun t ↦ Y t ω))
    (U : Set X) (hU : IsOpen U) (δ L : ℝ≥0) :
    pathHit Y U δ L = ⋃ n, gridHit Y U δ L n := by
  ext ω
  constructor
  · rintro ⟨t,ht,htU⟩
    have hopen : IsOpen ((fun r ↦ Y r ω) ⁻¹' U) := hU.preimage (hc ω)
    obtain ⟨n,s,hs,hsU⟩ := grid_hits_open δ L t ht _ hopen htU
    exact mem_iUnion.mpr ⟨n,s,hs,hsU⟩
  · intro hω
    obtain ⟨n,t,ht,htU⟩ := mem_iUnion.mp hω
    exact ⟨t,grid_mem_interval δ L n t ht,htU⟩

variable [MeasurableSpace Ω]

omit [TopologicalSpace X] in
theorem measurable_gridHit [MeasurableSpace X] (Y : ℝ≥0 → Ω → X) (hm : ∀ t, Measurable (Y t))
    (U : Set X) (hU : MeasurableSet U) (δ L : ℝ≥0) (n : ℕ) :
    MeasurableSet (gridHit Y U δ L n) := by
  have he : gridHit Y U δ L n = ⋃ t ∈ grid δ L n, Y t ⁻¹' U := by
    ext ω
    simp only [gridHit,mem_ofPred_eq,mem_iUnion,mem_preimage]
    exact ⟨fun ⟨t,ht,hu⟩ ↦ ⟨t,ht,hu⟩, fun ⟨t,ht,hu⟩ ↦ ⟨t,ht,hu⟩⟩
  rw [he]
  exact Finset.measurableSet_biUnion _ fun t _ ↦ hU.preimage (hm t)

theorem measurable_pathHit [MeasurableSpace X] (Y : ℝ≥0 → Ω → X) (hm : ∀ t, Measurable (Y t))
    (hc : ∀ ω, Continuous (fun t ↦ Y t ω))
    (U : Set X) (hU : IsOpen U) (hUm : MeasurableSet U) (δ L : ℝ≥0) :
    MeasurableSet (pathHit Y U δ L) := by
  rw [pathHit_eq_iUnion Y hc U hU δ L]
  exact MeasurableSet.iUnion (measurable_gridHit Y hm U hUm δ L)

/-- The measure of the true open hit on this interval is the supremum over the exact finite grids. -/
theorem measure_pathHit (P : Measure Ω) (Y : ℝ≥0 → Ω → X)
    (hc : ∀ ω, Continuous (fun t ↦ Y t ω)) (U : Set X) (hU : IsOpen U) (δ L : ℝ≥0) :
    P (pathHit Y U δ L) = ⨆ n, P (gridHit Y U δ L n) := by
  rw [pathHit_eq_iUnion Y hc U hU δ L, (monotone_hit Y U δ L).measure_iUnion]

/-- A uniform finite-grid estimate passes to genuine continuous-path hitting. -/
theorem measure_pathHit_le (P : Measure Ω) (Y : ℝ≥0 → Ω → X)
    (hc : ∀ ω, Continuous (fun t ↦ Y t ω)) (U : Set X) (hU : IsOpen U)
    (δ L : ℝ≥0) (C : ℝ≥0∞) (h : ∀ n, P (gridHit Y U δ L n) ≤ C) :
    P (pathHit Y U δ L) ≤ C := by
  rw [measure_pathHit P Y hc U hU δ L]
  exact iSup_le h

end BCCK.ShiftedDyadicOpenHit
