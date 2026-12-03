module
public import BCCK.WhiteRectanglePhysical
public import BCCK.ChronologicalRectangleDensity
/-! # Complete original white chronological physical row diagram

The last spatial vector and actual prior kernel retain their literal scalar
product. Original coordinate measure transports prove the rectangle diagram.
The actual covariance-null rectangle completion then gives equality of the
whole continuous row-reading operator and the original white tensor reader.
No physical row identity or density is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhitePhysicalTensorRows
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- The original final spatial coordinate and earlier tuple retain their product null sets. -/
theorem lastPairQMP (n : ℕ) :
    QuasiMeasurePreserving
      (fun w : Fin (n + 1) → ℝ × X ↦ ((w (Fin.last n)).2, fun i ↦ w i.castSucc))
      (P (n + 1)) (μ.prod (P n)) := by
  have h := (Measure.quasiMeasurePreserving_snd
    (μ := TemporalNoise.timeMeasure) (ν := μ.prod (P n))).comp
      (WhiteTemporalRows.measurePreserving_lastSplit μ n).quasiMeasurePreserving
  simpa only [Function.comp_def, WhiteTemporalRows.lastSplit_apply] using h

/-- Removing the final coordinate preserves the original prior null sets. -/
theorem prefixQMP (n : ℕ) :
    QuasiMeasurePreserving (fun w : Fin (n + 1) → ℝ × X ↦ fun i ↦ w i.castSucc)
      (P (n + 1)) (P n) :=
  (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P n)).comp (lastPairQMP μ n)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- Original value tensors retain both literal rectangle factors. -/
theorem valueRectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle (Lp ℝ 2 μ)) :
    WhiteChronologicalRows.value μ D basis n (GivenRowRectangles.rectangleValue D basis n r) =ᵐ[
      μ.prod (P n)] (fun z ↦ r.site n z.1 *
        WhiteHeatTensor.equivalence μ n
          (GivenChronologicalCreation.kernelRectangle D basis n r).val z.2) := by
  have h := WhiteChronologicalRows.value_tmul_ae μ D basis n (r.site n)
    (GivenChronologicalCreation.kernelRectangle D basis n r)
  exact h

/-- The scalar last-slot rectangle formula is the actual original full tensor. -/
theorem scalar_rectangle_ae (n : ℕ)
    (r : PAM.OrderedWienerCompletion.Rectangle (Lp ℝ 2 μ)) :
    (fun w : Fin (n + 1) → ℝ × X ↦
      (Ioc (r.left n : ℝ) (r.right n : ℝ)).indicator
        (fun _ ↦ WhiteChronologicalRows.value μ D basis n
          (GivenRowRectangles.rectangleValue D basis n r)
          ((WhiteTemporalRows.lastSplit (X := X) n w).2))
        (WhiteTemporalRows.lastSplit (X := X) n w).1) =ᵐ[P (n + 1)]
      WhiteHeatTensor.equivalence μ (n + 1) (GivenChronologicalCreation.rectangle (n + 1) r) := by
  have hv := (lastPairQMP μ n).ae_eq_comp (valueRectangle_ae μ D basis n r)
  have hp : WhiteHeatTensor.equivalence μ n
      (GivenChronologicalCreation.kernelRectangle D basis n r).val =ᵐ[P n]
      (fun w ↦ ∏ i : Fin n, WhiteProductNoise.equivalence μ
        (ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i)) (w i)) := by
    rw [GivenChronologicalCreation.kernelRectangle_val D basis n r]
    exact WhiteChronologicalRange.pure_physical μ n _
  have hprefix := (prefixQMP μ n).ae_eq_comp hp
  have hfull := WhiteChronologicalRange.pure_physical μ (n + 1)
    (fun i ↦ ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i))
  have hlast := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin (n + 1) ↦ WhiteHeatChainMeasure.base μ) (Fin.last n)).ae_eq_comp
      (WhiteChronologicalRange.interval_physical μ (r.left n) (r.right n) (r.site n))
  filter_upwards [hv, hprefix, hfull, hlast] with w hv hp hf hl
  simp only [Function.comp_def] at hv hp hl
  simp only [WhiteTemporalRows.lastSplit_apply]
  change WhiteHeatTensor.equivalence μ (n + 1)
    (GivenChronologicalCreation.rectangle (n + 1) r) w = _ at hf
  rw [hf]
  rw [hv, hp, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [hl]
  by_cases ht : (w (Fin.last n)).1 ∈ Ioc (r.left n : ℝ) (r.right n : ℝ)
  · simp only [indicator_of_mem ht]
    ring
  · simp only [indicator_of_notMem ht, mul_zero]

/-- Actual physical representative of an original chronological rectangle row. -/
abbrev row_rectangle_ae (n : ℕ)
    (r : PAM.OrderedWienerCompletion.Rectangle (Lp ℝ 2 μ)) :=
  (WhiteRectanglePhysical.physical_row_ae μ D basis n r).trans
    (scalar_rectangle_ae μ D basis n r)

/-- Actual last-slot reading agrees with the original full rectangle tensor class. -/
abbrev rectangle_eq (n : ℕ)
    (r : PAM.OrderedWienerCompletion.Rectangle (Lp ℝ 2 μ)) :=
  Lp.ext (row_rectangle_ae μ D basis n r)


/-- Equality of the two genuine continuous operators on the entire original kernel. -/
abbrev completion_map_eq (n : ℕ) :=
  ChronologicalRectangleDensity.ext_rectangles D basis (n + 1)
    ((NormedTimeRowRealization.read
      (μ.prod (P n)) (WhiteChronologicalRows.value μ D basis n)
      (P (n + 1)) (WhiteTemporalRows.lastSplit (X := X) n)
      (WhiteTemporalRows.measurePreserving_lastSplit μ n)).toContinuousLinearMap.comp
        (GivenChronologicalRows.row D basis n).toContinuousLinearMap)
    ((WhiteHeatTensor.equivalence μ (n + 1)).toLinearIsometry.toContinuousLinearMap.comp
      (GivenChronologicalCreation.Kernel D basis (n + 1)).subtypeₗᵢ.toContinuousLinearMap)
    (fun r ↦ (rectangle_eq μ D basis n r).trans
      (congrArg (WhiteHeatTensor.equivalence μ (n + 1))
        (GivenChronologicalCreation.kernelRectangle_val D basis (n + 1) r).symm))

/-- Every completed original chronological kernel has its actual full physical row. -/
abbrev read_row (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :=
  congrArg (fun L ↦ L h) (completion_map_eq μ D basis n)
end BCCK.WhitePhysicalTensorRows
