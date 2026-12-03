module
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Exact scaled changes of variables in finite measured products -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.ScaledProductMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
  (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) (a b : ℝ≥0∞)

omit [SigmaFinite μ] in
/-- Product measure retains both actual coordinate scaling factors. -/
theorem prod (hS : μ.map S.symm = a • μ) (hT : ν.map T.symm = b • ν) :
    (μ.prod ν).map (S.prodCongr T).symm = (a*b) • μ.prod ν := by
  change (μ.prod ν).map (Prod.map S.symm T.symm) = _
  rw [← Measure.map_prod_map μ ν S.symm.measurable T.symm.measurable, hS, hT,
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul, mul_comm a b]

omit [MeasurableSpace Y] in
/-- The true finite product measure raises the scale to its tuple degree. -/
theorem tuple (hS : μ.map S.symm = a • μ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ μ)).map (MeasurableEquiv.piCongrRight
      (fun _ : Fin n ↦ S)).symm = a^n • Measure.pi (fun _ : Fin n ↦ μ) := by
  let : SigmaFinite (μ.map S.symm) := S.symm.sigmaFinite_map
  let hFinite : ∀ _ : Fin n, SigmaFinite (μ.map S.symm) := fun _ ↦ inferInstance
  change (Measure.pi (fun _ : Fin n ↦ μ)).map (fun x i ↦ S.symm (x i)) = _
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ ↦ S.symm)
    (hμ := hFinite) (fun _ ↦ S.symm.measurable.aemeasurable)
  refine hmap.trans (Measure.pi_eq (μ := fun _ : Fin n ↦ μ.map S.symm) (fun K _ ↦ ?_))
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, hS,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end BCCK.ScaledProductMeasure
