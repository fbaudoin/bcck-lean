module

public import BCCK.NestedL2Sections
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Original scalar time integrals and coarser sample measurability

The actual nested/product equivalence gives an L²-valued time primitive.
Fubini and testing against actual event indicators identify its representative
with the original scalar time integral. No measurable point evaluation on L²
is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.AdaptedScalarTimeIntegral
variable {T Ω : Type*} [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
  (ν : Measure T) (μ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure μ]

/-- The actual nested inverse of an originally supplied product-L² field. -/
def nested (f : T × Ω → ℝ) (hf : MemLp f 2 (ν.prod μ)) : Lp (Lp ℝ 2 μ) 2 ν :=
  (NestedL2Equivalence.equivalence ν μ).symm (hf.toLp f)

/-- Genuine original-section recovery for this very nested inverse. -/
theorem nested_sections (f : T × Ω → ℝ) (hf : MemLp f 2 (ν.prod μ)) :
    ∀ᵐ t ∂ν, (fun ω ↦ f (t, ω)) =ᵐ[μ] (nested ν μ f hf t : Ω → ℝ) :=
  NestedL2Sections.raw_inverse_sections ν μ f hf

/-- The actual L²-valued Bochner time integral. -/
def integralClass (f : T × Ω → ℝ) (hf : MemLp f 2 (ν.prod μ)) : Lp ℝ 2 μ :=
  ∫ t, nested ν μ f hf t ∂ν

/-- The original scalar time integral agrees a.e. with this actual L²-valued primitive. -/
theorem integralClass_ae (f : T × Ω → ℝ) (hf : MemLp f 2 (ν.prod μ)) :
    (fun ω ↦ ∫ t, f (t, ω) ∂ν) =ᵐ[μ] (integralClass ν μ f hf : Ω → ℝ) := by
  have hfi : Integrable f (ν.prod μ) := hf.integrable (by norm_num)
  have hni : Integrable (nested ν μ f hf : T → Lp ℝ 2 μ) ν :=
    (Lp.memLp _).integrable (by norm_num)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hfi.integral_prod_right
    ((Lp.memLp (integralClass ν μ f hf)).integrable (by norm_num))
  intro S hS hSfin
  have hrestricted : Integrable f (ν.prod (μ.restrict S)) := by
    have hi := hfi.restrict (s := univ ×ˢ S)
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hi
  change Integrable (Function.uncurry (fun t ω ↦ f (t, ω))) (ν.prod (μ.restrict S)) at hrestricted
  rw [← integral_integral_swap hrestricted]
  rw [← L2.inner_indicatorConstLp_one hS hSfin.ne]
  change (∫ t, ∫ ω in S, f (t, ω) ∂μ ∂ν) =
    inner ℝ (indicatorConstLp 2 hS hSfin.ne (1 : ℝ)) (∫ t, nested ν μ f hf t ∂ν)
  rw [← integral_inner hni]
  apply integral_congr_ae
  filter_upwards [nested_sections ν μ f hf] with t ht
  rw [L2.inner_indicatorConstLp_one hS hSfin.ne]
  exact integral_congr_ae (ae_restrict_of_ae ht)

omit [IsFiniteMeasure ν] [IsFiniteMeasure μ] in
/-- Coarser measurable-L² classes are closed under actual Bochner integration in time. -/
theorem integral_aestronglyMeasurable (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (F : T → Lp (m := mΩ) ℝ 2 μ) (hF : Integrable F ν)
    (ha : ∀ᵐ t ∂ν, AEStronglyMeasurable[σ] (F t : Ω → ℝ) μ) :
    AEStronglyMeasurable[σ] ((∫ t, F t ∂ν : Lp (m := mΩ) ℝ 2 μ) : Ω → ℝ) μ := by
  let : MeasurableSpace Ω := mΩ
  let C := lpMeas ℝ ℝ σ 2 μ
  let P : Lp (m := mΩ) ℝ 2 μ →L[ℝ] Lp (m := mΩ) ℝ 2 μ :=
    (Submodule.subtypeL C).comp (condExpL2 (μ := μ) ℝ ℝ hσ)
  have hself : ∀ᵐ t ∂ν, P (F t) = F t := by
    filter_upwards [ha] with t ht
    let : Fact (σ ≤ mΩ) := ⟨hσ⟩
    have he := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := lpMeas ℝ ℝ σ 2 μ) ⟨F t, ht⟩
    exact congrArg Subtype.val he
  have he : P (∫ t, F t ∂ν) = ∫ t, F t ∂ν := by
    rw [← P.integral_comp_comm hF]
    exact integral_congr_ae hself
  have hm := aestronglyMeasurable_condExpL2 (μ := μ) (E := ℝ) (𝕜 := ℝ) hσ (∫ t, F t ∂ν)
  change AEStronglyMeasurable[σ] (P (∫ t, F t ∂ν) : Ω → ℝ) μ at hm
  rwa [he] at hm

/-- The original scalar time integral is a.e. measurable in the original coarser past. -/
theorem raw_integral_aestronglyMeasurable (f : T × Ω → ℝ) (hf : MemLp f 2 (ν.prod μ))
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ t ∂ν, AEStronglyMeasurable[σ] (fun ω ↦ f (t, ω)) μ) :
    AEStronglyMeasurable[σ] (fun ω ↦ ∫ t, f (t, ω) ∂ν) μ := by
  let : MeasurableSpace Ω := mΩ
  let F : T → Lp ℝ 2 μ := nested ν μ f hf
  have hFa : ∀ᵐ t ∂ν, AEStronglyMeasurable[σ] (F t : Ω → ℝ) μ := by
    filter_upwards [nested_sections ν μ f hf, ha] with t ht ha
    exact ha.congr ht
  have hm := integral_aestronglyMeasurable ν μ σ hσ F
    ((Lp.memLp (nested ν μ f hf)).integrable (by norm_num)) hFa
  exact hm.congr (integralClass_ae ν μ f hf).symm

end BCCK.AdaptedScalarTimeIntegral
