module
public import BCCK.ScalarL2BochnerFubini
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! # Actual scalar representatives of original L² Bochner integrals

For a finite retained measure, genuine Bochner L¹(L²) integrability and joint
scalar representatives derive the pointwise integral representative a.e.
The parameter measure may be infinite. In applications the retained measure
is the original probability law, not the original spatial measure.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.FiniteL2IntegralRepresentative
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (ν : Measure A) (μ : Measure B) [SFinite ν] [IsFiniteMeasure μ]

/-- The actual Bochner L² integral retains its pointwise scalar integral a.e.;
product integrability and section integrability are derived, not assumed. -/
theorem integral_ae (F : A → Lp ℝ 2 μ) (f : A × B → ℝ)
    (hF : Integrable F ν) (hf : Measurable f)
    (hrep : ∀ᵐ a ∂ν, F a =ᵐ[μ] (fun b ↦ f (a,b))) :
    (∫ a, F a ∂ν : Lp ℝ 2 μ) =ᵐ[μ] (fun b ↦ ∫ a, f (a,b) ∂ν) := by
  let Z : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hZ : Z =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp _
  have hp := ScalarL2BochnerFubini.integrable_pairing ν μ F f hF hf hrep Z
  have hZprod := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae_eq_comp hZ
  have hfi : Integrable f (ν.prod μ) := by
    apply hp.congr
    filter_upwards [hZprod] with q hq
    change Z q.2 = 1 at hq
    rw [hq, one_mul]
  let g : Lp ℝ 2 μ := ∫ a, F a ∂ν
  have hg : Integrable (g : B → ℝ) μ := MemLp.integrable (by norm_num) (Lp.memLp g)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg hfi.integral_prod_right
  intro S hS hμS
  let W : Lp ℝ 2 μ := indicatorConstLp 2 hS hμS.ne 1
  have hiS : Integrable f (ν.prod (μ.restrict S)) :=
    hfi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    (∫ b in S, g b ∂μ) = inner ℝ W g :=
      (L2.inner_indicatorConstLp_one hS hμS.ne g).symm
    _ = ∫ a, inner ℝ W (F a) ∂ν := (integral_inner hF W).symm
    _ = ∫ a, ∫ b in S, f (a,b) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with a ha
      rw [L2.inner_indicatorConstLp_one hS hμS.ne]
      exact integral_congr_ae (ae_restrict_of_ae ha)
    _ = ∫ b in S, ∫ a, f (a,b) ∂ν ∂μ := integral_integral_swap hiS

end BCCK.FiniteL2IntegralRepresentative
