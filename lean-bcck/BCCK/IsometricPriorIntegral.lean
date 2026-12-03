module
public import BCCK.IsometricSpatialPriorRows
public import BCCK.ScalarL2BochnerFubini

/-!
# Recovering Bochner integrals through an isometric scalar realization

The scalar section hypotheses remain explicit. A source application must derive
both its almost-everywhere pointwise integral and its scalar representatives.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section

namespace BCCK.IsometricPriorIntegral
variable {A B K : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (ν : Measure A) (μ : Measure B) [SFinite ν] [SFinite μ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (L : K →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- Injectivity of the original isometry recovers a Bochner integral from genuine
scalar representatives and an almost-everywhere scalar integral identity. -/
theorem eq_integral_of_representatives (v : K) (F : A → K) (f : A × B → ℝ)
    (hF : Integrable F ν) (hf : Measurable f)
    (hrep : ∀ᵐ a ∂ν, (L (F a) : B → ℝ) =ᵐ[μ] (fun b ↦ f (a,b)))
    (hsec : ∀ᵐ b ∂μ, Integrable (fun a ↦ f (a,b)) ν)
    (hv : (L v : B → ℝ) =ᵐ[μ] (fun b ↦ ∫ a, f (a,b) ∂ν)) :
    v = ∫ a, F a ∂ν := by
  have hI := ScalarL2BochnerFubini.integral_eq_of_ae_representatives ν μ
    (fun a ↦ L (F a)) f (L v) (L.toContinuousLinearMap.integrable_comp hF)
    hf hrep hsec hv
  apply L.injective
  exact hI.symm.trans (L.integral_comp_comm (μ := ν) F)

omit [SFinite ν] [SFinite μ] [CompleteSpace K] in
/-- Weighted scalar representatives follow from the actual linear isometry. -/
theorem smul_representative (F : A → K) (f : A → B → ℝ) (w : A → ℝ)
    (hf : ∀ᵐ a ∂ν, (L (F a) : B → ℝ) =ᵐ[μ] f a) :
    ∀ᵐ a ∂ν, (L (w a • F a) : B → ℝ) =ᵐ[μ] (fun b ↦ w a * f a b) := by
  filter_upwards [hf] with a ha
  have hl := L.map_smul (w a) (F a)
  filter_upwards [ha, Lp.coeFn_smul (w a) (L (F a))] with b hb hc
  change (w a • L (F a)) b = w a * L (F a) b at hc
  exact (congrArg (fun g : Lp ℝ 2 μ ↦ g b) hl).trans (hc.trans (congrArg (w a * ·) hb))

/-- The weighted form keeps the original measure and all section obligations. -/
theorem eq_weighted_integral (v : K) (F : A → K) (c : A → ℝ) (f : A × B → ℝ)
    (hF : Integrable (fun a ↦ c a • F a) ν) (hf : Measurable f)
    (hrep : ∀ᵐ a ∂ν, (L (c a • F a) : B → ℝ) =ᵐ[μ] (fun b ↦ f (a,b)))
    (hsec : ∀ᵐ b ∂μ, Integrable (fun a ↦ f (a,b)) ν)
    (hv : (L v : B → ℝ) =ᵐ[μ] (fun b ↦ ∫ a, f (a,b) ∂ν)) :
    v = ∫ a, c a • F a ∂ν :=
  eq_integral_of_representatives ν μ L v (fun a ↦ c a • F a) f hF hf hrep hsec hv

/-- A derived scalar full-product identity recovers the spatial Hilbert-valued
section integral. Neither isometry is assumed onto. -/
theorem sections_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SigmaFinite ν] [SigmaFinite μ] (J : E →ₗᵢ[ℝ] Lp ℝ 2 ν)
    (R : UniformSpace.Completion (TensorProduct ℝ E K))
    (F : A → K) (c : A → A → ℝ) (f : A → A × B → ℝ)
    (hF : ∀ᵐ z ∂ν, Integrable (fun y ↦ c z y • F y) ν)
    (hf : ∀ᵐ z ∂ν, Measurable (f z))
    (hrep : ∀ᵐ z ∂ν, ∀ᵐ y ∂ν, (L (c z y • F y) : B → ℝ) =ᵐ[μ]
      (fun b ↦ f z (y,b)))
    (hsec : ∀ᵐ z ∂ν, ∀ᵐ b ∂μ, Integrable (fun y ↦ f z (y,b)) ν)
    (hg : ∀ᵐ z ∂ν, (fun b ↦ ProductL2Tensor.equivalence ν μ
      (PAM.CompletedTensorMap.map J L R) (z,b)) =ᵐ[μ] (fun b ↦ ∫ y, f z (y,b) ∂ν)) :
    ∀ᵐ z ∂ν, IsometricSpatialPriorRows.sections ν J R z = ∫ y, c z y • F y ∂ν := by
  have hr := IsometricSpatialPriorRows.factor_sections ν J μ L R
  filter_upwards [hF, hf, hrep, hsec, hg, hr] with z hF hf hrep hsec hg hr
  exact eq_weighted_integral ν μ L (IsometricSpatialPriorRows.sections ν J R z)
    F (c z) (f z) hF hf hrep hsec (hr.symm.trans hg)

end BCCK.IsometricPriorIntegral
