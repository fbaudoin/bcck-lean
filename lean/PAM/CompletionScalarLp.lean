module

public import PAM.ProbabilityCompletion
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Real scalar L² across ambient measure completion

The identity on underlying points induces a surjective linear isometry.
Completion-measurable scalar functions descend only up to original almost
everywhere equality; no pointwise original measurability is asserted.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace PAM.CompletionScalarLp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A real completion observable has an original a.e. strongly measurable version. -/
theorem raw_aestronglyMeasurable (f : Ω → ℝ)
    (hf : AEStronglyMeasurable (fun ω : NullMeasurableSpace Ω μ ↦ f ω) μ.completion) :
    AEStronglyMeasurable f μ := by
  have hg : NullMeasurable (hf.mk f) μ := hf.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  exact (hg.aemeasurable.congr he.symm).aestronglyMeasurable

/-- Real a.e. strong measurability is exactly preserved, without ambient completeness. -/
theorem aestronglyMeasurable_iff (f : Ω → ℝ) :
    AEStronglyMeasurable (fun ω : NullMeasurableSpace Ω μ ↦ f ω) μ.completion ↔
      AEStronglyMeasurable f μ := by
  constructor
  · exact raw_aestronglyMeasurable μ f
  · intro hf
    exact hf.comp_measurePreserving (ProbabilityCompletion.measurePreserving_forget μ)

/-- Every real Lp membership condition descends from the completed measure. -/
theorem memLp_iff (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω : NullMeasurableSpace Ω μ ↦ f ω) p μ.completion ↔ MemLp f p μ := by
  constructor
  · intro hf
    have hr := raw_aestronglyMeasurable μ f hf.aestronglyMeasurable
    change eLpNorm f p μ < ⊤
    rw [← eLpNorm_comp_measurePreserving hr (ProbabilityCompletion.measurePreserving_forget μ)]
    exact hf
  · intro hf
    exact hf.comp_measurePreserving (ProbabilityCompletion.measurePreserving_forget μ)

/-- Original real observables keep their exact extended Lp seminorm. -/
theorem eLpNorm_eq (f : Ω → ℝ) (p : ℝ≥0∞) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun ω : NullMeasurableSpace Ω μ ↦ f ω) p μ.completion = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (ProbabilityCompletion.measurePreserving_forget μ)

/-- Integrability also descends from a real completion observable. -/
theorem integrable_iff (f : Ω → ℝ)
    (hf : AEStronglyMeasurable (fun ω : NullMeasurableSpace Ω μ ↦ f ω) μ.completion) :
    Integrable (fun ω : NullMeasurableSpace Ω μ ↦ f ω) μ.completion ↔ Integrable f μ :=
  ProbabilityCompletion.integrable_iff μ (raw_aestronglyMeasurable μ f hf)

/-- The actual real L² pullback along identity on underlying points. -/
def complete : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ.completion :=
  Lp.compMeasurePreservingₗᵢ ℝ (ProbabilityCompletion.forget μ)
    (ProbabilityCompletion.measurePreserving_forget μ)

/-- Actual representatives agree almost everywhere at the original underlying points. -/
theorem complete_ae (u : Lp ℝ 2 μ) :
    (complete μ u : NullMeasurableSpace Ω μ → ℝ) =ᵐ[μ.completion]
      fun ω ↦ u (ProbabilityCompletion.forget μ ω) :=
  Lp.coeFn_compMeasurePreserving u (ProbabilityCompletion.measurePreserving_forget μ)

/-- The identity pullback preserves the actual L² norm. -/
theorem norm_complete (u : Lp ℝ 2 μ) : ‖complete μ u‖ = ‖u‖ :=
  (complete μ).norm_map u

/-- Every completed real L² class comes from an original real L² class. -/
theorem complete_surjective : Function.Surjective (complete μ) := by
  intro v
  let f : Ω → ℝ := fun ω ↦ v ω
  have hf : MemLp f 2 μ := (memLp_iff μ f 2).mp (Lp.memLp v)
  refine ⟨hf.toLp f, ?_⟩
  apply Lp.ext
  exact (complete_ae μ (hf.toLp f)).trans hf.coeFn_toLp

/-- The canonical real L² equivalence, with the original space as its source. -/
def equiv : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ.completion :=
  LinearIsometryEquiv.ofSurjective (complete μ) (complete_surjective μ)

/-- The equivalence's forward map is the actual identity pullback. -/
@[simp] theorem equiv_apply (u : Lp ℝ 2 μ) : equiv μ u = complete μ u := rfl

/-- Descent is the inverse of the actual original-to-completed equivalence. -/
def descend : Lp ℝ 2 μ.completion →ₗᵢ[ℝ] Lp ℝ 2 μ := (equiv μ).symm.toLinearIsometry

/-- Completion followed by descent is exactly identity on the original L² class. -/
@[simp] theorem descend_complete (u : Lp ℝ 2 μ) : descend μ (complete μ u) = u :=
  (equiv μ).symm_apply_apply u

/-- Descent followed by completion is exactly identity on the completed L² class. -/
@[simp] theorem complete_descend (v : Lp ℝ 2 μ.completion) : complete μ (descend μ v) = v :=
  (equiv μ).apply_symm_apply v

/-- Descent preserves the actual real L² norm. -/
theorem norm_descend (v : Lp ℝ 2 μ.completion) : ‖descend μ v‖ = ‖v‖ :=
  (descend μ).norm_map v

/-- The descended representative equals the completed representative a.e. for the raw measure. -/
theorem descend_ae (v : Lp ℝ 2 μ.completion) :
    (descend μ v : Ω → ℝ) =ᵐ[μ] fun ω ↦ v ω := by
  have h := complete_ae μ (descend μ v)
  rw [complete_descend] at h
  exact h.symm

/-- Original scalar integrals are unchanged by actual completion of an L² class. -/
theorem integral_complete (u : Lp ℝ 2 μ) :
    (∫ ω, complete μ u ω ∂μ.completion) = ∫ ω, u ω ∂μ := by
  rw [integral_congr_ae (complete_ae μ u)]
  exact ProbabilityCompletion.integral_eq μ (Lp.aestronglyMeasurable u)

/-- Completed scalar integrals are unchanged by actual descent of an L² class. -/
theorem integral_descend (v : Lp ℝ 2 μ.completion) :
    (∫ ω, descend μ v ω ∂μ) = ∫ ω, v ω ∂μ.completion := by
  have h := integral_complete μ (descend μ v)
  rw [complete_descend] at h
  exact h.symm

/-- The original HasSum net over all finite subsets is transported by the actual continuous map. -/
theorem hasSum_complete {ι : Type*} {f : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (h : HasSum f u) : HasSum (fun i ↦ complete μ (f i)) (complete μ u) :=
  (complete μ).toContinuousLinearMap.hasSum h

/-- The inverse transports the same unconditional finite-subset sum back to the raw space. -/
theorem hasSum_descend {ι : Type*} {f : ι → Lp ℝ 2 μ.completion}
    {v : Lp ℝ 2 μ.completion} (h : HasSum f v) :
    HasSum (fun i ↦ descend μ (f i)) (descend μ v) :=
  (descend μ).toContinuousLinearMap.hasSum h

/-- Completion is an exact equivalence of unconditional L² sum assertions. -/
theorem hasSum_complete_iff {ι : Type*} (f : ι → Lp ℝ 2 μ) (u : Lp ℝ 2 μ) :
    HasSum (fun i ↦ complete μ (f i)) (complete μ u) ↔ HasSum f u := by
  constructor
  · intro h
    simpa only [descend_complete] using hasSum_descend μ h
  · exact hasSum_complete μ

end PAM.CompletionScalarLp
