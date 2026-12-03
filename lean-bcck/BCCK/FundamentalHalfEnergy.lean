module
public import BCCK.FundamentalTimeReversal

/-! # The two genuinely overlapping simplex contributions -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.FundamentalHalfEnergy
open FundamentalTimeReversal
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The box is a literal restriction of the original positive-time tuple measure. -/
theorem box_eq_restrict (T : ℝ) (n : ℕ) :
    box μ T n = (WhiteHeatChainMeasure.tuple μ n).restrict
      (univ.pi (fun _ ↦ Ioo (0:ℝ) T ×ˢ (univ : Set X))) := by
  unfold box WhiteHeatChainMeasure.tuple FiniteProductL2Tensor.tupleMeasure
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [WhiteHeatChainMeasure.base,← Measure.restrict_prod_eq_prod_univ,
    TemporalNoise.timeMeasure,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]

/-- Reversal carries integrals over the two actual half regions into one another. -/
theorem half_bound (T : ℝ) (n : ℕ) (F G : (Fin (n+1) → ℝ × X) → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (hsupp : ∀ w, ¬HeatChaosKernel.chronological (fun i ↦ (w i).1) T → F w = 0)
    (hrev : ∀ w, G (reverse T w) = F w) :
    (∫⁻ w, F w ∂WhiteHeatChainMeasure.tuple μ (n+1)) ≤
      (∫⁻ w in {w | T/2 ≤ (w (Fin.last n)).1}, F w ∂WhiteHeatChainMeasure.tuple μ (n+1)) +
      (∫⁻ w in {w | T/2 ≤ (w (Fin.last n)).1}, G w ∂WhiteHeatChainMeasure.tuple μ (n+1)) := by
  let B : Set (Fin (n+1) → ℝ × X) := univ.pi (fun _ ↦ Ioo (0:ℝ) T ×ˢ (univ : Set X))
  have hB : MeasurableSet B := MeasurableSet.univ_pi
    (fun _ ↦ measurableSet_Ioo.prod MeasurableSet.univ)
  let L : Set (Fin (n+1) → ℝ × X) := {w | T/2 ≤ (w (Fin.last n)).1}
  let E : Set (Fin (n+1) → ℝ × X) := {w | (w 0).1 ≤ T/2}
  have hL : MeasurableSet L := measurableSet_le measurable_const ((measurable_pi_apply _).fst)
  have hE : MeasurableSet E := measurableSet_le ((measurable_pi_apply _).fst) measurable_const
  have hFB : B.indicator F = F := by
    funext w
    by_cases hw : w ∈ B
    · exact indicator_of_mem hw _
    · rw [indicator_of_notMem hw]
      exact (hsupp w (fun h ↦ hw (mem_univ_pi.mpr (fun i ↦ ⟨h.2 i,mem_univ _⟩)))).symm
  have hc : ∀ w, F w ≤ (L.indicator F) w+(E.indicator F) w := by
    intro w
    by_cases hw : HeatChaosKernel.chronological (fun i ↦ (w i).1) T
    · rcases half_cover T n w hw with h|h
      · rw [indicator_of_mem (show w ∈ L from h)]
        exact le_self_add
      · rw [indicator_of_mem (show w ∈ E from h)]
        exact le_add_self
    · rw [hsupp w hw]
      exact zero_le
  have h1 : (∫⁻ w, F w ∂WhiteHeatChainMeasure.tuple μ (n+1)) =
      ∫⁻ w, F w ∂box μ T (n+1) := by
    rw [box_eq_restrict,← lintegral_indicator hB,hFB]
  have h2 : (fun w ↦ (L.indicator G) (reverse T w)) = E.indicator F := by
    funext w
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw,indicator_of_mem (show reverse T w ∈ L from (late_reverse_iff T n w).mpr hw),hrev]
    · rw [indicator_of_notMem hw,indicator_of_notMem
        (show reverse T w ∉ L from fun h ↦ hw ((late_reverse_iff T n w).mp h))]
  have ht : (∫⁻ w, (E.indicator F) w ∂box μ T (n+1)) =
      ∫⁻ w, (L.indicator G) w ∂box μ T (n+1) := by
    rw [← h2]
    exact (box_measurePreserving μ T (n+1)).lintegral_comp (hG.indicator hL)
  rw [h1]
  refine (lintegral_mono hc).trans ?_
  rw [lintegral_add_left (hF.indicator hL),ht,← lintegral_indicator hL,← lintegral_indicator hL]
  have hbox : box μ T (n+1) ≤ WhiteHeatChainMeasure.tuple μ (n+1) := by
    rw [box_eq_restrict]
    exact Measure.restrict_le_self
  exact add_le_add (lintegral_mono' hbox le_rfl) (lintegral_mono' hbox le_rfl)

end BCCK.FundamentalHalfEnergy
