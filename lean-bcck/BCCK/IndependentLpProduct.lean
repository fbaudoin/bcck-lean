module
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Exact square-integrable products of independent original random variables -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace BCCK.IndependentLpProduct

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
  (hi : IndepFun f g P)

include hf hg hi in
/-- Independence gives the exact product of the two original extended L² norms. -/
theorem eLpNorm_mul : eLpNorm (fun ω ↦ f ω*g ω) 2 P = eLpNorm f 2 P * eLpNorm g 2 P := by
  have hp₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp₁ : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hmfg : AEStronglyMeasurable (fun ω ↦ f ω*g ω) P := hf.mul hg
  rw [eLpNorm_eq_eLpNorm' hp₀ hp₁ hmfg,
    eLpNorm_eq_eLpNorm' hp₀ hp₁ hf, eLpNorm_eq_eLpNorm' hp₀ hp₁ hg]
  have h₁ : AEMeasurable (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) P := hf.aemeasurable.enorm.pow_const _
  have h₂ : AEMeasurable (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) P := hg.aemeasurable.enorm.pow_const _
  have hh : IndepFun (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) P :=
    hi.comp (measurable_enorm.pow_const _) (measurable_enorm.pow_const _)
  have hm := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' h₁ h₂ hh
  simp only [ENNReal.toReal_ofNat, eLpNorm', enorm_mul, ENNReal.mul_rpow_of_nonneg _ _
    (by norm_num : (0 : ℝ) ≤ 2), hm]
  exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- Finite original square moments give genuine square integrability of the independent product. -/
theorem memLp_mul (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hi : IndepFun f g P) :
    MemLp (fun ω ↦ f ω*g ω) 2 P := by
  rw [memLp_iff, eLpNorm_mul P hf.aestronglyMeasurable hg.aestronglyMeasurable hi]
  exact ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top

/-- The finite actual L² norm of the pointwise independent product is exact. -/
theorem lpNorm_mul (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hi : IndepFun f g P) :
    lpNorm (fun ω ↦ f ω*g ω) 2 P = lpNorm f 2 P * lpNorm g 2 P := by
  rw [lpNorm,lpNorm,lpNorm,eLpNorm_mul P hf.aestronglyMeasurable hg.aestronglyMeasurable hi,
    ENNReal.toReal_mul]

end BCCK.IndependentLpProduct
