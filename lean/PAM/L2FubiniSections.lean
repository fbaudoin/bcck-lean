module

public import PAM.L2FubiniSigmaFinite

/-!
# Uncurrying from actual almost-everywhere sections

The constructed Fubini map is characterized by its literal sections. Testing
against the already dense scalar-time/sample-vector rows proves this fact
without a separability assumption on the Hilbert space.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.L2Fubini

variable {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Scalar-time/sample-vector rows determine every genuine product L² class. -/
theorem eq_of_inner_rows {f g : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)}
    (h : ∀ (r : Lp E 2 μ) (k : Lp ℝ 2 HilbertStepEnergy.timeMeasure),
      inner ℝ f (row HilbertStepEnergy.timeMeasure μ r k) =
        inner ℝ g (row HilbertStepEnergy.timeMeasure μ r k)) : f = g := by
  apply ext_inner_right ℝ
  intro u
  obtain ⟨z, rfl⟩ := surjective_realize_time_sigmaFinite (E := E) μ u
  refine Completion.induction_on z
    (isClosed_eq (continuous_const.inner (realize HilbertStepEnergy.timeMeasure μ).continuous)
      (continuous_const.inner (realize HilbertStepEnergy.timeMeasure μ).continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r k => simpa only [realize_tmul] using h r k
  | add z w hz hw => simp only [Completion.coe_add, map_add, inner_add_right, hz, hw]

omit [CompleteSpace E] in
/-- Supplied actual sections give the product pairing against every literal
scalar-time/sample-vector row. -/
theorem inner_row_of_sections
    (h : Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (hsection : ∀ᵐ t ∂HilbertStepEnergy.timeMeasure,
      (h t : Ω → E) =ᵐ[μ] (fun ω ↦ f (t, ω)))
    (r : Lp E 2 μ) (k : Lp ℝ 2 HilbertStepEnergy.timeMeasure) :
    inner ℝ f (row HilbertStepEnergy.timeMeasure μ r k) =
      inner ℝ h (ScalarTensorLp.row HilbertStepEnergy.timeMeasure r k) := by
  have hi : Integrable (fun p : ℝ≥0 × Ω ↦ k p.1 * inner ℝ (f p) (r p.2))
      (HilbertStepEnergy.timeMeasure.prod μ) := by
    apply (L2.integrable_inner f (row HilbertStepEnergy.timeMeasure μ r k)).congr
    filter_upwards [row_ae_eq HilbertStepEnergy.timeMeasure μ r k] with p hp
    rw [hp, real_inner_smul_right]
  calc
    _ = ∫ p : ℝ≥0 × Ω, k p.1 * inner ℝ (f p) (r p.2)
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [row_ae_eq HilbertStepEnergy.timeMeasure μ r k] with p hp
      rw [hp, real_inner_smul_right]
    _ = ∫ t, ∫ ω, k t * inner ℝ (f (t, ω)) (r ω) ∂μ
        ∂HilbertStepEnergy.timeMeasure := integral_prod _ hi
    _ = ∫ t, k t * inner ℝ (h t) r ∂HilbertStepEnergy.timeMeasure := by
      apply integral_congr_ae
      filter_upwards [hsection] with t ht
      rw [integral_const_mul, L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [ht] with ω hω
      rw [hω]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ScalarTensorLp.row_ae_eq HilbertStepEnergy.timeMeasure r k] with t ht
      rw [ht, real_inner_smul_right]

/-- The constructed actual Fubini map equals a product L² class whenever
its iterated class has the supplied literal almost-everywhere sections. -/
theorem uncurry_eq_of_sections
    (h : Lp (Lp E 2 μ) 2 HilbertStepEnergy.timeMeasure)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (hsection : ∀ᵐ t ∂HilbertStepEnergy.timeMeasure,
      (h t : Ω → E) =ᵐ[μ] (fun ω ↦ f (t, ω))) :
    uncurry HilbertStepEnergy.timeMeasure μ h = f := by
  apply eq_of_inner_rows μ
  intro r k
  calc
    _ = inner ℝ h (ScalarTensorLp.row HilbertStepEnergy.timeMeasure r k) := by
      rw [← uncurry_row HilbertStepEnergy.timeMeasure μ r k]
      exact (uncurry (E := E) HilbertStepEnergy.timeMeasure μ).inner_map_map _ _
    _ = _ := (inner_row_of_sections μ h f hsection r k).symm

end PAM.L2Fubini
