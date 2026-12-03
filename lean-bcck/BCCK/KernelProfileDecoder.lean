module
public import BCCK.KernelProfileLaw
public import BCCK.JointLpVersion
/-! # Actual joint decoding of spatial profile codes and their weighted integrals

A genuine jointly measurable L² representative of the identity code family is constructed by
JointLpVersion. Taking its tangent recovers every original profile modulo ORIGINAL spatial
null sets. Weighted original-measure nonnegative integrals are Borel code functionals, including
infinite values. No measurability of pointwise Lp evaluation is postulated.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.KernelProfileDecoder
variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  (μ : Measure X) [SFinite μ]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
/-- The existing actual arctangent profile code, with its genuine Borel structure. -/
abbrev Code := Lp ℝ 2 (KernelProfileLaw.finiteMeasure μ)
local instance : MeasurableSpace (Code μ) := borel _
local instance : BorelSpace (Code μ) := ⟨rfl⟩

/-- Actual nonnegative decoding through the proved joint version of identity L² classes. -/
def decode (q : X × Code μ) : ℝ≥0∞ := ENNReal.ofReal (Real.tan
  (JointLpVersion.version (KernelProfileLaw.finiteMeasure μ) id
    (show StronglyMeasurable (id : Code μ → Code μ) from stronglyMeasurable_id) (q.2,q.1)))

theorem measurable_decode : Measurable (decode μ) := by
  have ht : Measurable Real.tan := by
    change Measurable (fun x : ℝ ↦ Real.tan x)
    simp_rw [Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (ht.comp ((JointLpVersion.measurable_version (KernelProfileLaw.finiteMeasure μ) id
    stronglyMeasurable_id).comp measurable_swap)).ennreal_ofReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each actual profile decodes its original nonnegative part modulo ORIGINAL spatial null sets. -/
theorem decode_profile_ae (f : X × Ω → ℝ) (hf : Measurable f) (ω : Ω) :
    (fun x ↦ decode μ (x,KernelProfileLaw.profile μ f hf ω)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f (x,ω)) := by
  have hφ := JointLpVersion.version_ae (KernelProfileLaw.finiteMeasure μ) id
    (show StronglyMeasurable (id : Code μ → Code μ) from stronglyMeasurable_id)
    (KernelProfileLaw.profile μ f hf ω)
  have hc := (KernelProfileLaw.memLp_arctan μ f hf ω).coeFn_toLp
  change (KernelProfileLaw.profile μ f hf ω : X → ℝ) =ᵐ[KernelProfileLaw.finiteMeasure μ]
    (fun x ↦ Real.arctan (f (x,ω))) at hc
  rw [KernelProfileLaw.ae_finiteMeasure μ] at hφ hc
  filter_upwards [hφ,hc] with x hx he
  dsimp only [decode]
  rw [hx]
  change ENNReal.ofReal (Real.tan ((KernelProfileLaw.profile μ f hf ω) x)) = _
  rw [he,Real.tan_arctan]

/-- The actual original-measure nonnegative weighted integral is a Borel code functional. -/
def average (w : X → ℝ≥0∞) (u : Code μ) : ℝ≥0∞ := ∫⁻ x, decode μ (x,u)*w x ∂μ

theorem measurable_average (w : X → ℝ≥0∞) (hw : Measurable w) :
    Measurable (average μ w) := by
  have hm : Measurable (fun q : Code μ × X ↦ decode μ (q.2,q.1)*w q.2) :=
    ((measurable_decode μ).comp measurable_swap).mul (hw.comp measurable_snd)
  exact hm.lintegral_prod_right'

/-- Every original sample's weighted integral agrees exactly, including infinite values. -/
theorem average_profile_eq (w : X → ℝ≥0∞) (f : X × Ω → ℝ) (hf : Measurable f) (ω : Ω) :
    average μ w (KernelProfileLaw.profile μ f hf ω) =
      ∫⁻ x, ENNReal.ofReal (f (x,ω))*w x ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [decode_profile_ae μ f hf ω] with x hx
  exact congrArg (· * w x) hx

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Actual coded profile law implies the law of ANY original nonnegative weighted integral. -/
theorem identDistrib_average (w : X → ℝ≥0∞) (hw : Measurable w)
    (f : X × Ω → ℝ) (hf : Measurable f) (g : X × Ξ → ℝ) (hg : Measurable g)
    (P : Measure Ω) (Q : Measure Ξ)
    (h : @ProbabilityTheory.IdentDistrib Ω Ξ (Code μ) _ _ (borel _)
      (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P Q) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ ∫⁻ x, ENNReal.ofReal (f (x,ω))*w x ∂μ)
      (fun ξ ↦ ∫⁻ x, ENNReal.ofReal (g (x,ξ))*w x ∂μ) P Q := by
  have hh := h.comp (measurable_average μ w hw)
  simpa only [Function.comp_def,average_profile_eq] using hh
end BCCK.KernelProfileDecoder
