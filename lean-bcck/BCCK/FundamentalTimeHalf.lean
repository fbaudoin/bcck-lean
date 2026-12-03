module
public import BCCK.FundamentalHalfEnergy
public import BCCK.ColoredHeatChainMeasure

/-! # The two-half bound on the original finite product of positive times -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalTimeHalf

local notation "M" => ColoredHeatChainMeasure.timeMeasure
local notation "ν" => (Measure.dirac Unit.unit : Measure Unit)

def timeCoordinates (n : ℕ) (w : Fin n → ℝ × Unit) : Fin n → ℝ := fun i ↦ (w i).1

theorem projection (n : ℕ) :
    MeasurePreserving (timeCoordinates n) (WhiteHeatChainMeasure.tuple ν n) (M n) :=
  measurePreserving_pi (fun _ : Fin n ↦ TemporalNoise.timeMeasure.prod ν)
    (fun _ : Fin n ↦ TemporalNoise.timeMeasure)
    (fun _ ↦ measurePreserving_fst)

theorem half_bound (T : ℝ) (n : ℕ) (F G : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (hsupp : ∀ s, ¬HeatChaosKernel.chronological s T → F s = 0)
    (hrev : ∀ s, G (fun i ↦ T-s i.rev) = F s) :
    (∫⁻ s, F s ∂M (n+1)) ≤
      (∫⁻ s in {s | T/2 ≤ s (Fin.last n)}, F s ∂M (n+1)) +
      ∫⁻ s in {s | T/2 ≤ s (Fin.last n)}, G s ∂M (n+1) := by
  let φ := timeCoordinates (n+1)
  have hp := projection (n+1)
  let L : Set (Fin (n+1) → ℝ) := {s | T/2 ≤ s (Fin.last n)}
  have hL : MeasurableSet L := measurableSet_le measurable_const (measurable_pi_apply _)
  have hL' : MeasurableSet (φ ⁻¹' L) := hp.measurable hL
  have cut (H : (Fin (n+1) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ w in φ ⁻¹' L, H (φ w) ∂WhiteHeatChainMeasure.tuple ν (n+1)) =
        ∫⁻ s in L, H s ∂M (n+1) := by
    rw [← lintegral_indicator hL', ← lintegral_indicator hL]
    have he : (φ ⁻¹' L).indicator (fun w ↦ H (φ w)) = fun w ↦ L.indicator H (φ w) := by
      funext w
      by_cases hw : φ w ∈ L
      · rw [indicator_of_mem (show w ∈ φ ⁻¹' L from hw),indicator_of_mem hw]
      · rw [indicator_of_notMem (show w ∉ φ ⁻¹' L from hw),indicator_of_notMem hw]
    rw [he]
    exact hp.lintegral_comp (hH.indicator hL)
  have h := FundamentalHalfEnergy.half_bound ν T n (fun w ↦ F (φ w)) (fun w ↦ G (φ w))
    (hF.comp hp.measurable) (hG.comp hp.measurable)
    (fun w hw ↦ hsupp (φ w) hw) (fun w ↦ hrev (φ w))
  change (∫⁻ w, F (φ w) ∂WhiteHeatChainMeasure.tuple ν (n+1)) ≤
    (∫⁻ w in φ ⁻¹' L, F (φ w) ∂WhiteHeatChainMeasure.tuple ν (n+1)) +
    ∫⁻ w in φ ⁻¹' L, G (φ w) ∂WhiteHeatChainMeasure.tuple ν (n+1) at h
  rw [hp.lintegral_comp hF,cut _ hF,cut _ hG] at h
  exact h

end BCCK.FundamentalTimeHalf
