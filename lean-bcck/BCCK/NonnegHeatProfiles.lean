module
public import BCCK.HeatInitialProfile
public import BCCK.HeatStrongFeller
public import BCCK.SourceHeatKernelProperties

/-! # Original heat semigroup on literal nonnegative spatial profiles -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace BCCK.NonnegHeatProfiles

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)

/-- The literal extended nonnegative heat average, on the original measure. -/
def value (t : ℝ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (p t x y)*f y ∂μ

local notation "H" => value μ p

include heat

theorem measurable_value (t : ℝ) (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (H t f) := by
  have hm : Measurable (Function.uncurry (fun x y ↦ ENNReal.ofReal (p t x y)*f y)) :=
    (heat.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul (hf.comp measurable_snd)
  exact hm.lintegral_prod_right'

omit [SigmaFinite μ] in
theorem measurable_row (t : ℝ) (x : X) :
    Measurable (fun y ↦ ENNReal.ofReal (p t x y)) :=
  (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal

omit [SigmaFinite μ] in
theorem mass (t : ℝ) (ht : 0 < t) (x : X) :
    ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht) x)
    (ae_of_all μ (heat.nonneg t ht x)),heat.mass t ht x,ENNReal.ofReal_one]

theorem compose (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) : H t (H s f) x = H (t+s) f x := by
  have h1 := measurable_row μ p heat t x
  have h2 : Measurable (fun q : X × X ↦ ENNReal.ofReal (p s q.1 q.2)) :=
    (heat.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  let F (q : X × X) := ENNReal.ofReal (p t x q.1)*ENNReal.ofReal (p s q.1 q.2)*f q.2
  have hF : Measurable F := ((h1.comp measurable_fst).mul h2).mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ z, ∫⁻ y, F (z,y) ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      simp only [F,value,mul_assoc]
      have hm : Measurable (fun y ↦ ENNReal.ofReal (p s z y)*f y) :=
        (measurable_row μ p heat s z).mul hf
      exact (lintegral_const_mul _ hm).symm
    _ = ∫⁻ y, ∫⁻ z, F (z,y) ∂μ ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      change (∫⁻ z, ENNReal.ofReal (p t x z)*ENNReal.ofReal (p s z y)*f y ∂μ) = _
      have hm : Measurable (fun z ↦ ENNReal.ofReal (p t x z)*ENNReal.ofReal (p s z y)) :=
        h1.mul (h2.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const _ hm]
      simp_rw [← ENNReal.ofReal_mul (heat.nonneg t ht x _)]
      obtain ⟨hi,he⟩ := heat.chapman t ht s hs x y
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all μ (fun z ↦ mul_nonneg (heat.nonneg t ht x z) (heat.nonneg s hs z y))), he]

omit [SigmaFinite μ] in
/-- For an essentially bounded nonnegative real profile, the actual heat average has the
usual real representative. -/
theorem ofReal_eq (t : ℝ) (ht : 0 < t) (f : X → ℝ) (hb : MemLp f ⊤ μ)
    (hn : 0 ≤ᵐ[μ] f) (x : X) :
    H t (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (HeatInitialProfile.value μ p f t x) := by
  have hi := HeatInitialProfile.integrable μ p heat.mass f hb t ht x
  rw [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average,
    ofReal_integral_eq_lintegral_ofReal hi
      (hn.mono (fun y hy ↦ mul_nonneg (heat.nonneg t ht x y) hy))]
  apply lintegral_congr
  intro y
  exact (ENNReal.ofReal_mul (heat.nonneg t ht x y)).symm
end BCCK.NonnegHeatProfiles
