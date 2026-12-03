module

public import PAM.PredictableHilbertLp
public import PAM.HilbertStepLp
public import PAM.PredictableStep

/-!
# Continuous spatial tensor rows

An arbitrary scalar L² coefficient measurable at the left endpoint defines a
continuous linear map from the spatial normed space into predictable product
L². This allows spatial density to be used for each actual predictable row;
it does not by itself establish predictable density.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.PredictableTensorRow

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar product-L² class of a time row with an arbitrary L² coefficient. -/
def scalarLp (a b : ℝ≥0) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    Lp ℝ 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
  (HilbertStepLp.memLp_row a b X hX).toLp
    (fun p ↦ PredictableStep.step a b X p.1 p.2)

/-- The scalar row has its original product-a.e. representative. -/
theorem scalarLp_ae_eq (a b : ℝ≥0) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    scalarLp a b X hX =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p ↦ PredictableStep.step a b X p.1 p.2) :=
  (HilbertStepLp.memLp_row a b X hX).coeFn_toLp

/-- Tensoring one fixed scalar row with a spatial vector is continuous linear
in that vector, in the ambient product-L² space. -/
def ambient (a b : ℝ≥0) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    E →L[ℝ] Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).flip.compLpL₂ 2
    (HilbertStepEnergy.timeMeasure.prod μ)).flip (scalarLp a b X hX)

/-- The ambient tensor row agrees product-a.e. with the original scalar step
times the spatial vector. -/
theorem ambient_ae_eq (a b : ℝ≥0) (X : Ω → ℝ) (hX : MemLp X 2 μ) (v : E) :
    ambient a b X hX v =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p ↦ PredictableStep.step a b X p.1 p.2 • v) := by
  filter_upwards [((ContinuousLinearMap.lsmul ℝ ℝ).flip v).coeFn_compLp
    (scalarLp a b X hX), scalarLp_ae_eq a b X hX] with p hp hscalar
  simpa only [ambient, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_apply,
    hscalar] using hp

/-- A left-endpoint measurable scalar coefficient gives an actual predictable
tensor row, continuous linear in the unrestricted spatial vector. -/
def row (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (a b : ℝ≥0)
    (X : Ω → ℝ) (hXm : Measurable[𝓕 a] X) (hX : MemLp X 2 μ) :
    E →L[ℝ] PredictableHilbertLp.Space E 𝓕 μ :=
  (ambient a b X hX).codRestrict _ (fun v ↦
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (((PredictableStep.stronglyPredictable_step 𝓕 a b X
        hXm).smul_const v).aestronglyMeasurable.congr
        (ambient_ae_eq a b X hX v).symm))

/-- The predictable tensor row has the original strongly predictable field as
its product-a.e. representative. -/
theorem row_ae_eq (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (a b : ℝ≥0)
    (X : Ω → ℝ) (hXm : Measurable[𝓕 a] X) (hX : MemLp X 2 μ) (v : E) :
    (row 𝓕 a b X hXm hX v).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p ↦ PredictableStep.step a b X p.1 p.2 • v) :=
  ambient_ae_eq a b X hX v

/-- The tensor norm factors exactly into scalar product-L² norm and spatial
norm. Degenerate intervals and zero scalar classes are included. -/
theorem norm_row (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (a b : ℝ≥0)
    (X : Ω → ℝ) (hXm : Measurable[𝓕 a] X) (hX : MemLp X 2 μ) (v : E) :
    ‖row 𝓕 a b X hXm hX v‖ = ‖scalarLp a b X hX‖ * ‖v‖ := by
  have heq : eLpNorm (ambient a b X hX v) 2 (HilbertStepEnergy.timeMeasure.prod μ) =
      eLpNorm (‖v‖ • scalarLp a b X hX) 2 (HilbertStepEnergy.timeMeasure.prod μ) := by
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [ambient_ae_eq a b X hX v, scalarLp_ae_eq a b X hX,
      Lp.coeFn_smul ‖v‖ (scalarLp a b X hX)] with p hp hs hsmul
    simp [hp, hsmul, hs, norm_smul, mul_comm]
  change ‖ambient a b X hX v‖ = _
  rw [Lp.norm_def, heq, ← Lp.norm_def, norm_smul, norm_norm, mul_comm]

end PAM.PredictableTensorRow
