module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Coarser strong measurability from actual scalar dual projections

The original integrable field has essentially separable range. Conditional
expectation and the proved countable-separable dual separation theorem recover
coarser measurability, without global separability of the Banach space.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace BCCK.CoarserStrongMeasurability
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Dual scalar coarser measurability of an original integrable field gives actual vector coarser measurability. -/
theorem of_dual (f : Ω → E) (hf : Integrable f μ)
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (hc : ∀ c : E →L[ℝ] ℝ, AEStronglyMeasurable[σ] (fun ω ↦ c (f ω)) μ) :
    AEStronglyMeasurable[σ] f μ := by
  let : MeasurableSpace Ω := mΩ
  let g : Ω → E := fun ω ↦ f ω - μ[f | σ] ω
  have hg : AEStronglyMeasurable g μ := hf.aestronglyMeasurable.sub integrable_condExp.aestronglyMeasurable
  obtain ⟨S, hS, hgS⟩ := hg.isSeparable_ae_range
  have hz : g =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℝ hS _ hgS
    intro c
    have hcomm := c.comp_condExp_comm (m := σ) hf
    have hself := condExp_of_aestronglyMeasurable' hσ (hc c) (c.integrable_comp hf)
    filter_upwards [hcomm, hself] with ω hω hω'
    simp only [g, map_sub, Pi.zero_apply]
    change c (μ[f | σ] ω) = μ[(fun ω ↦ c (f ω)) | σ] ω at hω
    rw [hω, hω', sub_self]
  have he : f =ᵐ[μ] μ[f | σ] := by
    filter_upwards [hz] with ω hω
    exact sub_eq_zero.mp hω
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr he.symm

end BCCK.CoarserStrongMeasurability
