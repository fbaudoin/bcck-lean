module
public import BCCK.PositiveIntegralMoment

/-! The literal monotone extension of bounded-profile moment estimates. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.SourceOperatorMonotoneApproximation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω)
  (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K) (x : X) (q : ℝ) (hq : 0 ≤ q)

local notation "U" => NonnegativeKernelOperator.apply μ K

include hK hq in
/-- Truncations of an arbitrary profile increase to its exact full positive-kernel moment. -/
theorem moment_iSup (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, U f (x,ω)^q ∂P) =
      ⨆ n : ℕ, ∫⁻ ω, U (fun y ↦ min (f y) n) (x,ω)^q ∂P := by
  let fₙ (n : ℕ) (y : X) := min (f y) (n:ℝ≥0∞)
  have hfₙ (n : ℕ) : Measurable (fₙ n) := hf.min measurable_const
  have hUp : Monotone fₙ := fun a b hab y ↦ min_le_min le_rfl (Nat.cast_le.mpr hab)
  have hrow (ω : Ω) : U f (x,ω) = ⨆ n : ℕ, U (fₙ n) (x,ω) := by
    have hm : Measurable (fun y ↦ K ((x,y),ω)) :=
      hK.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have he (y : X) : (⨆ n : ℕ, fₙ n y) = f y := by
      change (⨆ n : ℕ, f y ⊓ (n:ℝ≥0∞)) = f y
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    change (∫⁻ y, K ((x,y),ω) * f y ∂μ) = _
    simp_rw [← he, ENNReal.mul_iSup]
    exact lintegral_iSup (fun n ↦ hm.mul (hfₙ n)) (fun a b hab y ↦
      mul_le_mul' le_rfl (hUp hab y))
  simp_rw [hrow, ENNReal.iSup_rpow_of_nonneg hq]
  refine lintegral_iSup (fun n ↦ ?_) (fun a b hab ω ↦ ?_)
  · exact ((NonnegativeKernelOperator.measurable_apply μ K hK _ (hfₙ n)).comp
      (measurable_const.prodMk measurable_id)).pow_const _
  · exact ENNReal.rpow_le_rpow (lintegral_mono (fun y ↦ mul_le_mul' le_rfl (hUp hab y))) hq

include hK hq in
/-- A uniform bounded-profile smoothing estimate extends to all nonnegative profiles, even at infinity. -/
theorem extend (H : X → ℝ≥0∞) (A : ℝ≥0∞)
    (h : ∀ f : X → ℝ≥0∞, Measurable f → (∃ n : ℕ, ∀ y, f y ≤ n) →
      (∫⁻ ω, U f (x,ω)^q ∂P) ≤ (A * ∫⁻ y, H y*f y ∂μ)^q)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, U f (x,ω)^q ∂P) ≤ (A * ∫⁻ y, H y*f y ∂μ)^q := by
  rw [moment_iSup μ P K hK x q hq f hf]
  apply iSup_le
  intro n
  refine (h _ (hf.min measurable_const) ⟨n,fun _ ↦ min_le_right _ _⟩).trans ?_
  exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
    (lintegral_mono (fun _ ↦ mul_le_mul' le_rfl (min_le_left _ _)))) hq

end BCCK.SourceOperatorMonotoneApproximation
