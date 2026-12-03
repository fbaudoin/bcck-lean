module
public import BCCK.KernelProfileLaw

/-! # The positive part acts continuously on genuine original spatial profiles -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.KernelProfilePositivePart

variable {X Ω Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (μ : Measure X) [SFinite μ]
  (f : X × Ω → ℝ) (hf : Measurable f)
  (g : X × Ξ → ℝ) (hg : Measurable g)

/-- Applying the exact scalar positive part to the arctangent coding preserves the profile. -/
theorem profile (ω : Ω) :
    KernelProfileLaw.profile μ (fun u ↦ max 0 (f u)) (measurable_const.max hf) ω =
      Lp.posPart (KernelProfileLaw.profile μ f hf ω) := by
  let clip : X × Ω → ℝ := fun u ↦ max 0 (f u)
  have hclip : Measurable clip := measurable_const.max hf
  let v := KernelProfileLaw.profile μ f hf ω
  let w := KernelProfileLaw.profile μ clip hclip ω
  change w = Lp.posPart v
  apply Lp.ext
  have h₁ : ∀ᵐ y ∂KernelProfileLaw.finiteMeasure μ, w y = Real.arctan (clip (y,ω)) :=
    (KernelProfileLaw.memLp_arctan μ clip hclip ω).coeFn_toLp
  have h₂ : ∀ᵐ y ∂KernelProfileLaw.finiteMeasure μ, v y = Real.arctan (f (y,ω)) :=
    (KernelProfileLaw.memLp_arctan μ f hf ω).coeFn_toLp
  filter_upwards [h₁,h₂,Lp.coeFn_posPart v] with y ha hb hc
  change w y = (Lp.posPart v) y
  rw [hc,ha,hb]
  change Real.arctan (max 0 (f (y,ω))) = _
  rw [max_comm 0,Real.arctan_mono.map_max,Real.arctan_zero]

/-- Whole-profile laws modulo the original spatial null sets survive positive part. -/
theorem identDistrib (P : Measure Ω) (Q : Measure Ξ)
    (h : @IdentDistrib Ω Ξ (Lp ℝ 2 (KernelProfileLaw.finiteMeasure μ)) _ _ (borel _)
      (KernelProfileLaw.profile μ f hf) (KernelProfileLaw.profile μ g hg) P Q) :
    @IdentDistrib Ω Ξ (Lp ℝ 2 (KernelProfileLaw.finiteMeasure μ)) _ _ (borel _)
      (KernelProfileLaw.profile μ (fun u ↦ max 0 (f u)) (measurable_const.max hf))
      (KernelProfileLaw.profile μ (fun u ↦ max 0 (g u)) (measurable_const.max hg)) P Q := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  borelize (↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure μ)))
  have hp : Measurable (fun a : Lp ℝ 2 (KernelProfileLaw.finiteMeasure μ) ↦ Lp.posPart a) :=
    Lp.continuous_posPart.measurable
  convert h.comp hp using 1 <;> exact funext (profile μ _ _)
end BCCK.KernelProfilePositivePart
