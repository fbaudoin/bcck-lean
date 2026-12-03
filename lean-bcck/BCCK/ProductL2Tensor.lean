module

public import BCCK.NestedL2Equivalence
public import BCCK.GivenChronologicalRows
public import PAM.L2Fubini

/-! # Original scalar product-L² as a completed Hilbert tensor

All original sigma-finite measures are retained. Onto-ness uses the proved
original rectangle-density equivalence, and every pure tensor is identified
with its literal scalar product representative.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped TensorProduct ENNReal
noncomputable section
namespace BCCK.ProductL2Tensor
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (ν : Measure X) (μ : Measure Y) [SigmaFinite ν] [SigmaFinite μ]

/-- The independently constructed product realizations agree on original finite indicator rows. -/
theorem uncurry_indicator {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞)
    (v : Lp ℝ 2 μ) :
    PAM.L2Fubini.uncurry ν μ (indicatorConstLp 2 hs hfin v) =
      NestedL2Embedding.embedding ν μ (indicatorConstLp 2 hs hfin v) := by
  rw [← PAM.ScalarTensorLp.row_indicator ν hs hfin v, PAM.L2Fubini.uncurry_row,
    PAM.ScalarTensorLp.row_indicator]
  apply Lp.ext
  filter_upwards [PAM.L2Fubini.row_ae_eq ν μ v (indicatorConstLp 2 hs hfin (1 : ℝ)),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfin) (c := (1 : ℝ))),
    NestedL2Rectangles.embedding_indicator_ae ν μ hs hfin v] with q hq hi he
  simp only [Function.comp_apply] at hi
  rw [hq, he, hi]
  by_cases hx : q.1 ∈ s <;> simp [hx]

/-- Full actual uncurrying agrees with the canonical onto original-measure embedding. -/
theorem uncurry_eq_embedding (f : Lp (Lp ℝ 2 μ) 2 ν) :
    PAM.L2Fubini.uncurry ν μ f = NestedL2Embedding.embedding ν μ f := by
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun f ↦ PAM.L2Fubini.uncurry ν μ f = NestedL2Embedding.embedding ν μ f) _ _
    (isClosed_eq (PAM.L2Fubini.uncurry ν μ).continuous
      (NestedL2Embedding.embedding ν μ).continuous) f
  · intro c s hs hfin
    simpa only [Lp.simpleFunc.coe_indicatorConst] using uncurry_indicator ν μ hs hfin.ne c
  · intro f g _ _ _ hf hg
    simpa only [map_add] using congrArg₂ (· + ·) hf hg

/-- A genuine onto scalar tensor/product equivalence, with the original factor ordering. -/
def equivalence : Completion (Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  ((GivenChronologicalRows.completionEquivalence
    (TensorProduct.commIsometry ℝ (Lp ℝ 2 ν) (Lp ℝ 2 μ))).trans
      (PAM.ScalarTensorLp.equivalence (S := Lp ℝ 2 μ) ν)).trans
        (NestedL2Equivalence.equivalence ν μ)

/-- Every original pure tensor maps to the actual product of its two original L² factors. -/
theorem equivalence_tmul (f : Lp ℝ 2 ν) (g : Lp ℝ 2 μ) :
    equivalence ν μ ((f ⊗ₜ[ℝ] g : Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ) :
      Completion (Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ)) = PAM.L2Fubini.row ν μ g f := by
  change NestedL2Embedding.embedding ν μ
    (PAM.ScalarTensorLp.realize ν (GivenChronologicalRows.completionEquivalence
      (TensorProduct.commIsometry ℝ (Lp ℝ 2 ν) (Lp ℝ 2 μ))
      ((f ⊗ₜ[ℝ] g : Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ) : _))) = _
  rw [GivenChronologicalRows.completionEquivalence_coe]
  change NestedL2Embedding.embedding ν μ (PAM.ScalarTensorLp.realize ν
    ((g ⊗ₜ[ℝ] f : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 ν) : _)) = _
  rw [PAM.ScalarTensorLp.realize_tmul, ← uncurry_eq_embedding]
  exact PAM.L2Fubini.uncurry_row ν μ g f

/-- Literal original scalar product representative, on the unchanged product measure. -/
theorem equivalence_tmul_ae (f : Lp ℝ 2 ν) (g : Lp ℝ 2 μ) :
    equivalence ν μ ((f ⊗ₜ[ℝ] g : Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ) :
      Completion (Lp ℝ 2 ν ⊗[ℝ] Lp ℝ 2 μ)) =ᵐ[ν.prod μ] (fun q ↦ f q.1 * g q.2) := by
  rw [equivalence_tmul]
  exact PAM.L2Fubini.row_ae_eq ν μ g f
end BCCK.ProductL2Tensor
