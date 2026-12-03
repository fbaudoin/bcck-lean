module

public import BCCK.AdaptedScalarTimeIntegral
public import BCCK.CoarserStrongMeasurability

/-! # Past measurability of genuine Banach-valued time integrals

Actual original-product square integrability and past measurable sections are
sufficient. Scalarization, original Fubini and actual conditional expectation
recover coarser strong measurability without global target separability.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace BCCK.AdaptedTimeIntegral
variable {T Ω E : Type*} [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (ν : Measure T) (μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]

/-- Original Banach-valued time integration preserves actual coarser sample measurability. -/
theorem aestronglyMeasurable (f : T × Ω → E) (hf : MemLp f 2 (ν.prod μ))
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ t ∂ν, AEStronglyMeasurable[σ] (fun ω ↦ f (t, ω)) μ) :
    AEStronglyMeasurable[σ] (fun ω ↦ ∫ t, f (t, ω) ∂ν) μ := by
  let : MeasurableSpace Ω := mΩ
  have hi : Integrable f (ν.prod μ) := hf.integrable (by norm_num)
  apply CoarserStrongMeasurability.of_dual _ hi.integral_prod_right σ hσ
  intro c
  have hfc : MemLp (fun p ↦ c (f p)) 2 (ν.prod μ) := hf.continuousLinearMap_comp c
  have hac : ∀ᵐ t ∂ν, AEStronglyMeasurable[σ] (fun ω ↦ c (f (t, ω))) μ := by
    filter_upwards [ha] with t ht
    exact c.cont.comp_aestronglyMeasurable ht
  have hm := AdaptedScalarTimeIntegral.raw_integral_aestronglyMeasurable ν μ
    (fun p ↦ c (f p)) hfc σ hσ hac
  apply hm.congr
  filter_upwards [hi.prod_left_ae] with ω hω
  exact c.integral_comp_comm hω

end BCCK.AdaptedTimeIntegral
