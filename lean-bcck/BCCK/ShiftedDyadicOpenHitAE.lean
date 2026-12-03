module

public import BCCK.ShiftedDyadicOpenHit
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Open interval hits under a law with almost surely continuous paths -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section

namespace BCCK.ShiftedDyadicOpenHitAE
open ShiftedDyadicOpenHit

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]

/-- The genuine continuous-time hit agrees almost surely with the countable grid union. -/
theorem pathHit_ae_eq_iUnion (P : Measure Ω) (Y : ℝ≥0 → Ω → X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (U : Set X) (hU : IsOpen U) (δ L : ℝ≥0) :
    pathHit Y U δ L =ᵐ[P] ⋃ n, gridHit Y U δ L n := by
  filter_upwards [hc] with ω hω
  apply propext
  constructor
  · rintro ⟨t,ht,htU⟩
    have hopen : IsOpen ((fun r ↦ Y r ω) ⁻¹' U) := hU.preimage hω
    obtain ⟨n,s,hs,hsU⟩ := grid_hits_open δ L t ht _ hopen htU
    exact mem_iUnion.mpr ⟨n,s,hs,hsU⟩
  · intro h
    obtain ⟨n,t,ht,htU⟩ := mem_iUnion.mp h
    exact ⟨t,grid_mem_interval δ L n t ht,htU⟩

/-- The genuine path event is measurable after completion under the chosen law. -/
theorem nullMeasurable_pathHit [MeasurableSpace X] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → X) (hm : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (U : Set X) (hU : IsOpen U) (hUm : MeasurableSet U) (δ L : ℝ≥0) :
    NullMeasurableSet (pathHit Y U δ L) P :=
  ((MeasurableSet.iUnion (measurable_gridHit Y hm U hUm δ L)).nullMeasurableSet).congr
    (pathHit_ae_eq_iUnion P Y hc U hU δ L).symm

/-- The genuine open hit has the supremum of its finite-grid probabilities. -/
theorem measure_pathHit (P : Measure Ω) (Y : ℝ≥0 → Ω → X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) (U : Set X) (hU : IsOpen U) (δ L : ℝ≥0) :
    P (pathHit Y U δ L) = ⨆ n, P (gridHit Y U δ L n) := by
  rw [measure_congr (pathHit_ae_eq_iUnion P Y hc U hU δ L),
    (monotone_hit Y U δ L).measure_iUnion]

/-- Any uniform estimate on the finite grids applies to the genuine open hit. -/
theorem measure_pathHit_le (P : Measure Ω) (Y : ℝ≥0 → Ω → X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) (U : Set X) (hU : IsOpen U)
    (δ L : ℝ≥0) (C : ℝ≥0∞) (h : ∀ n, P (gridHit Y U δ L n) ≤ C) :
    P (pathHit Y U δ L) ≤ C := by
  rw [measure_pathHit P Y hc U hU δ L]
  exact iSup_le h

end BCCK.ShiftedDyadicOpenHitAE
