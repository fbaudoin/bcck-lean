module
public import BCCK.WhitePhysicalRowSections
public import BCCK.HilbertFieldRealization
public import BCCK.ChronologicalRectangleDensity
/-! # Actual chronological row diagrams under a spatial L² isometry

Every original Hilbert direction is read through its actual spatial isometry.
Factorwise physical readings and genuine last-slot measure transport retain
literal chronological rectangles. Their completed covariance-null density
proves the full row diagram, on the unchanged given noise and time measure.
No onto spatial realization, point-evaluation vector or target row equation is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
namespace BCCK.IsometricChronologicalRows
open PAM.OrderedWienerTensor
universe u
variable {X H : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "T" => TemporalNoise.Space H

/-- Actual positive-time/spatial scalar realization of original Hilbert fields. -/
def temporal : T →ₗᵢ[ℝ] Lp ℝ 2 (WhiteHeatChainMeasure.base μ) :=
  HilbertFieldRealization.product TemporalNoise.timeMeasure μ J

/-- Genuine factorwise scalar realization on the original finite product measure. -/
def physical (n : ℕ) : HilbertPower T n →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  (FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) n).toLinearIsometry.comp
    (HilbertTensorTransport.completedMap (temporal μ J) n)

omit [CompleteSpace H] in
/-- Pure temporal tensors retain the literal products of their realized factors. -/
theorem pure_physical (n : ℕ) (f : Fin n → T) :
    physical μ J n (pureHilbert T f) =ᵐ[P n]
      (fun w ↦ ∏ i, temporal μ J (f i) (w i)) := by
  change FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) n
    (HilbertTensorTransport.completedMap (temporal μ J) n (pureHilbert T f)) =ᵐ[P n] _
  rw [HilbertTensorTransport.completedMap_pure]
  exact FiniteProductL2Tensor.equivalence_pure_ae (WhiteHeatChainMeasure.base μ) n _

omit [SigmaFinite μ] [CompleteSpace H] in
/-- Spatial realization preserves the original interval-valued Hilbert class. -/
theorem nested_interval (a b : ℝ≥0) (v : H) :
    HilbertFieldRealization.nested TemporalNoise.timeMeasure μ J
      (ElementaryTemporalIntegral.interval a b v) =
        ElementaryTemporalIntegral.interval a b (J v) := by
  apply Lp.ext
  filter_upwards [HilbertFieldRealization.nestedLinear_ae TemporalNoise.timeMeasure μ J
      (ElementaryTemporalIntegral.interval a b v),
    ElementaryTemporalIntegral.interval_ae a b v,
    ElementaryTemporalIntegral.interval_ae a b (J v)] with t ht hv hJ
  change HilbertFieldRealization.nested TemporalNoise.timeMeasure μ J _ t = _ at ht
  rw [ht, hv, hJ]
  by_cases h : t ∈ Ioc (a : ℝ) b
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h]
    exact map_zero J

omit [CompleteSpace H] in
/-- Original interval representatives keep their actual spatial J-factor. -/
theorem interval_physical (a b : ℝ≥0) (v : H) :
    temporal μ J (ElementaryTemporalIntegral.interval a b v) =ᵐ[WhiteHeatChainMeasure.base μ]
      (fun q ↦ (Ioc (a : ℝ) b).indicator (fun _ ↦ J v q.2) q.1) := by
  change NestedL2Embedding.embedding TemporalNoise.timeMeasure μ
    (HilbertFieldRealization.nested TemporalNoise.timeMeasure μ J
      (ElementaryTemporalIntegral.interval a b v)) =ᵐ[_] _
  rw [nested_interval]
  exact NestedL2Rectangles.embedding_indicator_ae TemporalNoise.timeMeasure μ measurableSet_Ioc
    (ElementaryTemporalIntegral.timeMeasure_Ioc_ne_top a b) (J v)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data H Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "K" => GivenChronologicalCreation.Kernel D basis

/-- The original chronological kernel keeps its genuine factorwise scalar reading. -/
def prior (n : ℕ) : K n →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  (physical μ J n).comp (K n).subtypeₗᵢ

/-- Actual completed last-spatial/prior value realization, with both original factors. -/
def value (n : ℕ) : GivenChronologicalRows.Value D basis n →ₗᵢ[ℝ]
    Lp ℝ 2 (μ.prod (P n)) :=
  (ProductL2Tensor.equivalence μ (P n)).toLinearIsometry.comp
    (PAM.CompletedTensorMap.map J (prior μ J D basis n))

/-- The literal last spatial vector and original prior kernel retain their product. -/
theorem value_tmul (n : ℕ) (v : H) (h : K n) :
    value μ J D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : GivenChronologicalRows.Value D basis n) =
      PAM.L2Fubini.row μ (P n) (prior μ J D basis n h) (J v) := by
  unfold value
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [PAM.CompletedTensorMap.map_tmul]
  exact ProductL2Tensor.equivalence_tmul μ (P n) (J v) _

/-- Every actual pure pair has the literal original product representative. -/
theorem value_tmul_ae (n : ℕ) (v : H) (h : K n) :
    value μ J D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : GivenChronologicalRows.Value D basis n) =ᵐ[
      μ.prod (P n)] (fun q ↦ J v q.1 * physical μ J n h.val q.2) := by
  rw [value_tmul]
  exact PAM.L2Fubini.row_ae_eq μ (P n) (prior μ J D basis n h) (J v)

/-- The value of a genuine chronological rectangle retains both original factors. -/
theorem valueRectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    value μ J D basis n (GivenRowRectangles.rectangleValue D basis n r) =ᵐ[μ.prod (P n)]
      (fun z ↦ J (r.site n) z.1 * physical μ J n
        (GivenChronologicalCreation.kernelRectangle D basis n r).val z.2) :=
  value_tmul_ae μ J D basis n (r.site n)
    (GivenChronologicalCreation.kernelRectangle D basis n r)

/-- Last-slot original measure transport gives the actual full rectangle tensor. -/
theorem scalar_rectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    (fun w : Fin (n + 1) → ℝ × X ↦
      (Ioc (r.left n : ℝ) (r.right n : ℝ)).indicator
        (fun _ ↦ value μ J D basis n (GivenRowRectangles.rectangleValue D basis n r)
          ((WhiteTemporalRows.lastSplit (X := X) n w).2))
        (WhiteTemporalRows.lastSplit (X := X) n w).1) =ᵐ[P (n + 1)]
      physical μ J (n + 1) (GivenChronologicalCreation.rectangle (n + 1) r) := by
  have hv := (WhitePhysicalTensorRows.lastPairQMP μ n).ae_eq_comp
    (valueRectangle_ae μ J D basis n r)
  have hp : physical μ J n (GivenChronologicalCreation.kernelRectangle D basis n r).val
      =ᵐ[P n] (fun w ↦ ∏ i : Fin n,
        temporal μ J (ElementaryTemporalIntegral.interval
          (r.left i) (r.right i) (r.site i)) (w i)) := by
    rw [GivenChronologicalCreation.kernelRectangle_val D basis n r]
    exact pure_physical μ J n _
  have hprefix := (WhitePhysicalTensorRows.prefixQMP μ n).ae_eq_comp hp
  have hfull := pure_physical μ J (n + 1)
    (fun i ↦ ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i))
  have hlast := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin (n + 1) ↦ WhiteHeatChainMeasure.base μ) (Fin.last n)).ae_eq_comp
      (interval_physical μ J (r.left n) (r.right n) (r.site n))
  filter_upwards [hv, hprefix, hfull, hlast] with w hv hp hf hl
  simp only [Function.comp_def] at hv hp hl
  simp only [WhiteTemporalRows.lastSplit_apply]
  change physical μ J (n + 1) (GivenChronologicalCreation.rectangle (n + 1) r) w = _ at hf
  rw [hf, hv, hp, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [hl]
  by_cases ht : (w (Fin.last n)).1 ∈ Ioc (r.left n : ℝ) (r.right n : ℝ)
  · simp only [indicator_of_mem ht]
    ring
  · simp only [indicator_of_notMem ht, mul_zero]

/-- The independently constructed chronological rectangle row has its full physical reading. -/
abbrev row_rectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :=
  (WhiteRectanglePhysical.read_row_ae D basis (μ.prod (P n)) (P (n + 1)) n
    (value μ J D basis n) (WhiteTemporalRows.lastSplit (X := X) n)
    (WhiteTemporalRows.measurePreserving_lastSplit μ n) r).trans
      (scalar_rectangle_ae μ J D basis n r)

/-- Equality holds in the actual original scalar product-L² class. -/
abbrev rectangle_eq (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :=
  Lp.ext (row_rectangle_ae μ J D basis n r)

/-- Proved rectangle density extends the entire actual operator diagram to completion. -/
abbrev completion_map_eq (n : ℕ) :=
  ChronologicalRectangleDensity.ext_rectangles D basis (n + 1)
    ((NormedTimeRowRealization.read (μ.prod (P n)) (value μ J D basis n)
      (P (n + 1)) (WhiteTemporalRows.lastSplit (X := X) n)
      (WhiteTemporalRows.measurePreserving_lastSplit μ n)).toContinuousLinearMap.comp
        (GivenChronologicalRows.row D basis n).toContinuousLinearMap)
    ((physical μ J (n + 1)).toContinuousLinearMap.comp
      (K (n + 1)).subtypeₗᵢ.toContinuousLinearMap)
    (fun r ↦ (rectangle_eq μ J D basis n r).trans
      (congrArg (physical μ J (n + 1))
        (GivenChronologicalCreation.kernelRectangle_val D basis (n + 1) r).symm))

/-- Original positive-time sections recover the actual realized completed row a.e. -/
abbrev sections (n : ℕ) (h : K (n + 1)) :=
  WhitePhysicalRowSections.sections_of_read_comp (GivenChronologicalRows.row D basis n)
    (μ.prod (P n)) (value μ J D basis n) (P (n + 1))
    (WhiteTemporalRows.lastSplit (X := X) n) (WhiteTemporalRows.measurePreserving_lastSplit μ n)
    ((physical μ J (n + 1)).toContinuousLinearMap.comp
      (K (n + 1)).subtypeₗᵢ.toContinuousLinearMap) (completion_map_eq μ J D basis n) h

end BCCK.IsometricChronologicalRows
