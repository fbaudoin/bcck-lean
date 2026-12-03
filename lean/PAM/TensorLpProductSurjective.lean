module

public import PAM.TensorLpProduct
public import PAM.L2FubiniSigmaFinite

/-!
# Onto time/sample Hilbert tensor realization

The closed product-tensor image contains arbitrary scalar-time/vector-sample
rows. Finite tensor indicators and ordinary L² induction prove that assertion;
the constructed sigma-finite Fubini realization then proves onto-ness. No
spatial separability or higher stochastic-integral premise is used.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.L2Fubini

variable {Ω E : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SigmaFinite μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fixing the scalar time factor gives an actual continuous linear product row. -/
def rowMap (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    Lp E 2 μ →L[ℝ] Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
  (realize (E := E) HilbertStepEnergy.timeMeasure μ).toContinuousLinearMap.comp
    (TensorLp.vector (S := Lp E 2 μ) h)

/-- The bounded row map is exactly the original product L² class. -/
theorem rowMap_apply (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) (r : Lp E 2 μ) :
    rowMap μ h r = row HilbertStepEnergy.timeMeasure μ r h := by
  exact realize_tmul _ _ r h

end PAM.L2Fubini

namespace PAM.TensorLpProduct

variable {Ω S A : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
variable [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

omit [SigmaFinite μ] in
/-- Literal tensor indicators are product rows with the original scalar time
factor assigned to the first spatial component. -/
theorem scalar_row_indicator_tmul (B : Set Ω) (hB : MeasurableSet B) (hfin : μ B ≠ ∞)
    (v : S) (a : A) (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    L2Fubini.row HilbertStepEnergy.timeMeasure μ
      (indicatorConstLp 2 hB hfin (((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A)) : Completion (S ⊗[ℝ] A))) h =
      row HilbertStepEnergy.timeMeasure μ (ScalarTensorLp.row HilbertStepEnergy.timeMeasure v h)
        (indicatorConstLp 2 hB hfin a) := by
  apply Lp.ext
  have hf := Measure.quasiMeasurePreserving_fst (μ := HilbertStepEnergy.timeMeasure) (ν := μ)
  have hs := Measure.quasiMeasurePreserving_snd (μ := HilbertStepEnergy.timeMeasure) (ν := μ)
  filter_upwards [L2Fubini.row_ae_eq HilbertStepEnergy.timeMeasure μ
      (indicatorConstLp 2 hB hfin (((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A)) : Completion (S ⊗[ℝ] A))) h,
    row_ae_eq HilbertStepEnergy.timeMeasure μ (ScalarTensorLp.row HilbertStepEnergy.timeMeasure v h)
      (indicatorConstLp 2 hB hfin a),
    hf.ae_eq_comp (ScalarTensorLp.row_ae_eq HilbertStepEnergy.timeMeasure v h),
    hs.ae_eq_comp (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hB) (hμs := hfin) (c := a)),
    hs.ae_eq_comp (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hB) (hμs := hfin)
      (c := (((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A)) : Completion (S ⊗[ℝ] A))))]
      with p hl hr hv ha hva
  simp only [Function.comp_apply] at hv ha hva
  rw [hl, hr, hv, ha, hva]
  by_cases hp : p.2 ∈ B
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
      ← TensorProduct.smul_tmul', Completion.coe_smul]
  · simp only [Set.indicator_of_notMem hp, smul_zero, TensorProduct.tmul_zero,
      Completion.coe_zero]

/-- The actual product-tensor realization has closed range. -/
theorem isClosed_range_realize :
    IsClosed (Set.range (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ)) :=
  (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ).isometry.isUniformInducing.isComplete_range.isClosed

/-- Every scalar-time/sample-vector row belongs to the actual product-tensor image. -/
theorem scalar_row_mem_range (r : Lp (Completion (S ⊗[ℝ] A)) 2 μ)
    (h : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    L2Fubini.row HilbertStepEnergy.timeMeasure μ r h ∈
      LinearMap.range (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ).toLinearMap := by
  let R := LinearMap.range (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ).toLinearMap
  have hR : IsClosed (R : Set (Lp (Completion (S ⊗[ℝ] A)) 2
      (HilbertStepEnergy.timeMeasure.prod μ))) := isClosed_range_realize μ
  let L := L2Fubini.rowMap (E := Completion (S ⊗[ℝ] A)) μ h
  have hind (B : Set Ω) (hB : MeasurableSet B) (hfin : μ B ≠ ∞)
      (c : Completion (S ⊗[ℝ] A)) : L (indicatorConstLp 2 hB hfin c) ∈ R := by
    refine Completion.induction_on c
      (hR.preimage (L.continuous.comp (TensorLp.indicator μ hB hfin).continuous)) ?_
    intro c
    induction c using TensorProduct.inductionOn with
    | tmul v a =>
      refine ⟨((ScalarTensorLp.row HilbertStepEnergy.timeMeasure v h ⊗ₜ[ℝ]
        indicatorConstLp 2 hB hfin a : Lp S 2 HilbertStepEnergy.timeMeasure ⊗[ℝ] Lp A 2 μ) :
          Completion (Lp S 2 HilbertStepEnergy.timeMeasure ⊗[ℝ] Lp A 2 μ)), ?_⟩
      rw [LinearIsometry.coe_toLinearMap, realize_tmul]
      change _ = L2Fubini.rowMap μ h (indicatorConstLp 2 hB hfin
        (((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A)) : Completion (S ⊗[ℝ] A)))
      rw [L2Fubini.rowMap_apply]
      exact (scalar_row_indicator_tmul μ B hB hfin v a h).symm
    | add c d hc hd =>
      rw [Completion.coe_add, ← indicatorConstLp_add, map_add]
      exact R.add_mem hc hd
  have hm : L r ∈ R := by
    refine Lp.induction (by norm_num) (fun r ↦ L r ∈ R) ?_
      (fun _ _ _ _ _ hr hs ↦ by rw [map_add]; exact R.add_mem hr hs)
      (hR.preimage L.continuous) r
    intro c B hB hfin
    simpa only [Lp.simpleFunc.coe_indicatorConst] using hind B hB hfin.ne c
  simpa only [L, L2Fubini.rowMap_apply] using hm

/-- The actual time/sample tensor realization is onto product L² for every
sigma-finite sample measure, with no spatial completeness or separability premise. -/
theorem surjective_realize_time :
    Function.Surjective (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ) := by
  let R := LinearMap.range (realize (S := S) (A := A) HilbertStepEnergy.timeMeasure μ).toLinearMap
  have hR : IsClosed (R : Set (Lp (Completion (S ⊗[ℝ] A)) 2
      (HilbertStepEnergy.timeMeasure.prod μ))) := isClosed_range_realize μ
  intro f
  obtain ⟨z, hz⟩ := L2Fubini.surjective_realize_time_sigmaFinite μ f
  rw [← hz]
  change L2Fubini.realize HilbertStepEnergy.timeMeasure μ z ∈ R
  refine Completion.induction_on z
    (hR.preimage (L2Fubini.realize HilbertStepEnergy.timeMeasure μ).continuous) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r h =>
    rw [L2Fubini.realize_tmul]
    exact scalar_row_mem_range μ r h
  | add z w hz hw =>
    rw [Completion.coe_add, map_add]
    exact R.add_mem hz hw

/-- The actual time/sample Hilbert tensor–product-L² equivalence. -/
def equivalenceTime : Completion (Lp S 2 HilbertStepEnergy.timeMeasure ⊗[ℝ] Lp A 2 μ) ≃ₗᵢ[ℝ]
    Lp (Completion (S ⊗[ℝ] A)) 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
  LinearIsometryEquiv.ofSurjective (realize HilbertStepEnergy.timeMeasure μ)
    (surjective_realize_time μ)

end PAM.TensorLpProduct
