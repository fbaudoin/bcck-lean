module

public import PAM.GaussianMehler
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Independent-copy mixing for centered Gaussian vectors

The covariance may be degenerate and have signed cross entries. Equality of
all scalar projections proves invariance, so no diagonalization, positive
covariance entries, spatial delta vectors or Gaussian-chaos completeness is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace PAM.GaussianCopyLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

/-- Mixing a vector with an independent copy at correlation a. -/
def mix (a : ℝ) (p : E × E) : E := a • p.1 + Real.sqrt (1 - a ^ 2) • p.2

/-- Every centered Gaussian vector law is invariant under independent-copy mixing. -/
theorem measurePreserving_mix (ν : Measure E) [IsGaussian ν]
    (hcenter : ∀ L : StrongDual ℝ E, (∫ x, L x ∂ν) = 0)
    (a : ℝ) (ha : |a| ≤ 1) : MeasurePreserving (mix a) (ν.prod ν) ν := by
  have hm : Measurable (mix a : E × E → E) := by unfold mix; fun_prop
  refine ⟨hm, Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have hL : MeasurePreserving L ν (gaussianReal 0 (Var[L; ν]).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, hcenter]
  have he := ((GaussianMehler.measurePreserving_mix a ha (Var[L; ν]).toNNReal).comp
    (hL.prod hL)).map_eq
  rw [Measure.map_map (by fun_prop) hm]
  congr 1
  calc
    _ = (ν.prod ν).map
        (fun p : E × E ↦ GaussianMehler.mix a (L p.1, L p.2)) := by
      congr 1
      ext p
      simp only [Function.comp_apply, mix, GaussianMehler.mix, map_add, map_smul,
        smul_eq_mul]
    _ = _ := he.trans hL.map_eq.symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual copied mixture of a centered Gaussian random vector has its original law. -/
theorem hasLaw_mixed (X : Ω → E) (hXm : Measurable X) (hX : HasGaussianLaw X μ)
    (hcenter : (∫ ω, X ω ∂μ) = 0) (a : ℝ) (ha : |a| ≤ 1) :
    HasLaw (fun p : Ω × Ω ↦ a • X p.1 + Real.sqrt (1 - a ^ 2) • X p.2)
      (μ.map X) (μ.prod μ) := by
  have := hX.isProbabilityMeasure
  have := hX.isGaussian_map
  have hm : MeasurePreserving X μ (μ.map X) := ⟨hXm, rfl⟩
  have hc (L : StrongDual ℝ E) : (∫ x, L x ∂μ.map X) = 0 := by
    rw [integral_map hXm.aemeasurable (by fun_prop),
      L.integral_comp_comm hX.integrable, hcenter, map_zero]
  exact ((measurePreserving_mix (μ.map X) hc a ha).comp (hm.prod hm)).hasLaw

end PAM.GaussianCopyLaw
