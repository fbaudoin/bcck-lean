module

public import BCCK.HeatKernelPointwise
public import BCCK.HeatTransitionExpectation
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Weak transition composition determines the actual convolution density

Only nonnegative integrable first rows and unit second rows are needed for
global product integrability. The weak composition premise is equality on all
measurable sets, as obtained by testing a conditional Markov identity against
indicators. No symmetry or pointwise CK is used in the density argument.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.HeatKernelCompositionLaw

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (L : X → X → ℝ) (hL : Measurable (Function.uncurry L))
  (hn : ∀ z y, 0 ≤ L z y) (hmass : ∀ z, (∫ y, L z y ∂μ) = 1)
  (f : X → ℝ) (hf : Integrable f μ) (hfn : ∀ z, 0 ≤ f z)

include hL hn hmass hf hfn
/-- Two genuine probability rows have an integrable actual joint density. -/
theorem integrable_product :
    Integrable (fun q : X × X ↦ f q.1 * L q.1 q.2) (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun q : X × X ↦ f q.1 * L q.1 q.2) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_fst).mul hL.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards with z
    exact (HeatL2Operator.integrable_kernel_row μ L hmass z).const_mul (f z)
  · have he : (fun z ↦ ∫ y, ‖f z * L z y‖ ∂μ) = f := by
      funext z
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfn z) (hn z _))]
      rw [integral_const_mul, hmass z, mul_one]
    rwa [he]

/-- Integrating the actual joint density in the first coordinate gives an integrable function. -/
theorem integrable_density : Integrable (fun y ↦ ∫ z, f z * L z y ∂μ) μ :=
  (integrable_product μ L hL hn hmass f hf hfn).integral_prod_right

/-- A literal restricted Fubini identity, including every measurable target set. -/
theorem density_setIntegral (A : Set X) :
    (∫ y in A, (∫ z, f z * L z y ∂μ) ∂μ) =
      ∫ z, f z * (∫ y in A, L z y ∂μ) ∂μ := by
  have hp := integrable_product μ L hL hn hmass f hf hfn
  have hpr : Integrable (fun q : X × X ↦ f q.1 * L q.1 q.2)
      (μ.prod (μ.restrict A)) :=
    hp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap hpr]
  apply integral_congr_ae
  filter_upwards with z
  exact integral_const_mul (f z) _

/-- Weak composition on measurable sets uniquely identifies the actual convolution a.e. -/
theorem ae_density (g : X → ℝ) (hg : Integrable g μ)
    (hweak : ∀ A : Set X, MeasurableSet A →
      (∫ y in A, g y ∂μ) = ∫ z, f z * (∫ y in A, L z y ∂μ) ∂μ) :
    (fun y ↦ ∫ z, f z * L z y ∂μ) =ᵐ[μ] g := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_density μ L hL hn hmass f hf hfn) hg
  intro A hA _
  exact (density_setIntegral μ L hL hn hmass f hf hfn A).trans (hweak A hA).symm

end BCCK.HeatKernelCompositionLaw

namespace BCCK.HeatKernelCompositionLaw

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The conditional Markov identity on indicators gives the weak composition set formula. -/
theorem weak_of_conditional (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    [SigmaFinite (P.trim hm)]
    (U V : Ω → X) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (K L M : X → X → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hL : Measurable (Function.uncurry L))
    (hM : Measurable (Function.uncurry M))
    (hKn : ∀ x y, 0 ≤ K x y) (hMn : ∀ x y, 0 ≤ M x y) (x : X)
    (hUlaw : ∀ A : Set X, MeasurableSet A → P.real (U ⁻¹' A) = ∫ y in A, K x y ∂μ)
    (hVlaw : ∀ A : Set X, MeasurableSet A → P.real (V ⁻¹' A) = ∫ y in A, M x y ∂μ)
    (hMarkov : ∀ A : Set X, MeasurableSet A →
      (P[(fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (V ω)) | m]) =ᵐ[P]
        (fun ω ↦ ∫ y in A, L (U ω) y ∂μ)) :
    ∀ A : Set X, MeasurableSet A →
      (∫ y in A, M x y ∂μ) = ∫ z, K x z * (∫ y in A, L z y ∂μ) ∂μ := by
  let : MeasurableSpace Ω := mΩ
  intro A hA
  have hi : Measurable (A.indicator (fun _ : X ↦ (1 : ℝ))) :=
    measurable_const.indicator hA
  have hmeas : Measurable (fun z ↦ ∫ y, L z y * A.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) :=
    (hL.mul (hi.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have he (z : X) : (∫ y, L z y * A.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) =
      ∫ y in A, L z y ∂μ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ A <;> simp [hy]
  have hc : (P[(fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (V ω)) | m]) =ᵐ[P]
      (fun ω ↦ ∫ y, L (U ω) y * A.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) := by
    simpa only [he] using hMarkov A hA
  have hw := HeatTransitionExpectation.weak_composition μ P m hm U V hU hV
    K L M hK hM hKn hMn x hUlaw hVlaw _ hi hmeas hc
  simp only [he] at hw
  rw [← integral_indicator hA]
  convert hw using 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ A <;> simp [hy]

end BCCK.HeatKernelCompositionLaw
