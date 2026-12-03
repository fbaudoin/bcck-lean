module
public import BCCK.GasketCellNeighborhood

/-! # The finite cell count bounds any correctly coded gasket measure -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellMassBound
open GasketDilationSpace GasketSpatialCovers GasketCellNeighborhood

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (sample : Ω → Space) (hSample : Measurable sample)
  (trunc : (n : ℕ) → Ω → Words n)
  (hCell : ∀ n ω, sample ω ∈ cell n (trunc n ω))
  (hMass : ∀ (n : ℕ) (w : Words n), P {ω | trunc n ω = w} = (3:ℝ≥0∞)⁻¹^n)

include hSample hCell hMass in
/-- The actual digit cylinders bound the mass of every Borel set of one cell-scale diameter. -/
theorem measure_le (n : ℕ) (s : Set Space) (hs : MeasurableSet s)
    (hDiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (1/2:ℝ)^n) :
    (P.map sample) s ≤ 49*(3:ℝ≥0∞)⁻¹^n := by
  rw [Measure.map_apply hSample hs]
  by_cases hEmpty : sample ⁻¹' s = ∅
  · rw [hEmpty,measure_empty]
    exact bot_le
  obtain ⟨ω₀,hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  let v := trunc n ω₀
  have hω₀' : sample ω₀ ∈ s := hω₀
  have hSub : sample ⁻¹' s ⊆ ⋃ w : ↥(nearby n v), {ω | trunc n ω = w.val} := by
    intro ω hω
    have hω' : sample ω ∈ s := hω
    let w := trunc n ω
    have hw : w ∈ nearby n v := of_distance n v w (hCell n ω₀) (hCell n ω)
      (hDiam _ hω₀' _ hω')
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,rfl⟩
  calc
    _ ≤ P (⋃ w : ↥(nearby n v), {ω | trunc n ω = w.val}) := measure_mono hSub
    _ ≤ ∑' w : ↥(nearby n v), P {ω | trunc n ω = w.val} := measure_iUnion_le _
    _ = ((nearby n v).card : ℝ≥0∞)*(3:ℝ≥0∞)⁻¹^n := by
      simp only [hMass,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast card_nearby n v

include hSample hCell hMass in
/-- The discrete cell-scale bound holds on arbitrary subsets measured by outer mass. -/
theorem measure_le_of_pair_dist (n : ℕ) (s : Set Space)
    (hDiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (1/2:ℝ)^(n+1)) :
    (P.map sample) s ≤ 49*(3:ℝ≥0∞)⁻¹^n := by
  by_cases hEmpty : s = ∅
  · rw [hEmpty,measure_empty]
    exact bot_le
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  let U := Metric.closedBall x ((1/2:ℝ)^(n+1))
  have hU : s ⊆ U := fun y hy ↦ hDiam _ hy _ hx
  refine (measure_mono hU).trans (measure_le P sample hSample trunc hCell hMass n U
    Metric.isClosed_closedBall.measurableSet ?_)
  intro a ha b hb
  have ha' : dist a x ≤ (1/2:ℝ)^(n+1) := ha
  have hb' : dist b x ≤ (1/2:ℝ)^(n+1) := hb
  calc
    _ ≤ dist a x + dist x b := dist_triangle a x b
    _ ≤ (1/2:ℝ)^(n+1) + (1/2:ℝ)^(n+1) := add_le_add ha' ((dist_comm x b).trans_le hb')
    _ = _ := by rw [pow_succ]; ring

end BCCK.GasketCellMassBound
