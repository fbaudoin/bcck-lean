module

public import PAM.TensorCompletion
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Tensor isometry transport of literal deterministic indicator rows -/

@[expose] public section
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace PAM.TensorCompletion

variable {X E F : Type*} [MeasurableSpace X] (ν : Measure X)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise isometry commutes with each actual finite-measure indicator row. -/
theorem mapLp_indicator (J : E →ₗᵢ[ℝ] F) {s : Set X}
    (hs : MeasurableSet s) (hfin : ν s ≠ ∞) (v : E) :
    mapLp ν J (indicatorConstLp 2 hs hfin v) = indicatorConstLp 2 hs hfin (J v) := by
  apply Lp.ext
  filter_upwards [mapLp_ae_eq ν J (indicatorConstLp 2 hs hfin v),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := v),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := J v)]
    with x hx hv hJ
  rw [hx, hv, hJ]
  by_cases h : x ∈ s <;> simp [h]

end PAM.TensorCompletion
