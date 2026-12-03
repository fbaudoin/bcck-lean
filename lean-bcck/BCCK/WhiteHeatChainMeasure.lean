module

public import BCCK.FiniteProductL2Tensor
public import BCCK.TemporalNoise

/-! # Original last-slot measure transport for physical white heat chains

Earlier coordinates have the actual sigma-finite time-space product measure.
They are not assumed to form a probability space. The zero-fold product is
handled separately by its true probability normalization.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteHeatChainMeasure
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The original scalar positive-time/spatial measure. -/
def base : Measure (ℝ × X) := TemporalNoise.timeMeasure.prod μ

instance base_sigmaFinite : SigmaFinite (base μ) := by
  unfold base TemporalNoise.timeMeasure
  infer_instance

/-- The actual original finite tuple measure for previous deterministic slots. -/
def tuple (k : ℕ) : Measure (Fin k → ℝ × X) := FiniteProductL2Tensor.tupleMeasure (base μ) k

instance tuple_sigmaFinite (k : ℕ) : SigmaFinite (tuple μ k) := by
  unfold tuple
  infer_instance

instance tuple_zero_probability : IsProbabilityMeasure (tuple μ 0) := by
  unfold tuple
  infer_instance

/-- Reassociate the latest original slot and earlier tuple into the actual heat-energy variables. -/
def reshape (k : ℕ) : (Fin (k + 1) → ℝ × X) ≃ᵐ (ℝ × (Fin k → ℝ × X)) × X :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ × X) (Fin.last k)).trans
    ((MeasurableEquiv.prodAssoc (α := ℝ) (β := X) (γ := Fin k → ℝ × X)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm (α := X) (β := Fin k → ℝ × X))).trans
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k → ℝ × X) (γ := X)).symm))

/-- No coordinate or original measure changes in the literal last-slot reshuffle. -/
theorem reshape_apply (k : ℕ) (w : Fin (k + 1) → ℝ × X) :
    reshape (X := X) k w = (((w (Fin.last k)).1, fun i ↦ w i.castSucc), (w (Fin.last k)).2) := by
  change (((w (Fin.last k)).1, fun i ↦ w ((Fin.last k).succAbove i)),
    (w (Fin.last k)).2) = _
  simp only [Fin.succAbove_last]

/-- Genuine preservation of the full original last-slot product measure. -/
theorem measurePreserving_reshape (k : ℕ) :
    MeasurePreserving (reshape (X := X) k) (tuple μ (k + 1))
      ((TemporalNoise.timeMeasure.prod (tuple μ k)).prod μ) := by
  have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ base μ) (Fin.last k)
  have ha := measurePreserving_prodAssoc TemporalNoise.timeMeasure μ (tuple μ k)
  have hb := (MeasurePreserving.id TemporalNoise.timeMeasure).prod
    (Measure.measurePreserving_swap (μ := μ) (ν := tuple μ k))
  have hc := (measurePreserving_prodAssoc TemporalNoise.timeMeasure (tuple μ k) μ).symm
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k → ℝ × X) (γ := X))
  exact hc.comp (hb.comp (ha.comp hsplit))

/-- Exact original nonnegative integral transport, before any integrability assertion. -/
theorem lintegral_reshape (k : ℕ)
    (f : ((ℝ × (Fin k → ℝ × X)) × X) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (reshape (X := X) k w) ∂tuple μ (k + 1)) =
      ∫⁻ q, f q ∂(TemporalNoise.timeMeasure.prod (tuple μ k)).prod μ :=
  (measurePreserving_reshape μ k).lintegral_comp hf

end BCCK.WhiteHeatChainMeasure
