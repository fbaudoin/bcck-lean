module

public import PAM.GaussianWickExponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finite-dimensional Gaussian mixing and its L² operator

The mixing map preserves the original product Gaussian law, also for singular
coordinate variances and correlations at the endpoints. Pullback and its adjoint
construct a genuine contraction on Gaussian L². This is the equal-exponent L²
estimate; sharp L²-to-Lp hypercontractivity is a separate obligation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace PAM.GaussianMehler

/-- Mixing with an independent copy at correlation `a`. -/
def mix (a : ℝ) (p : ℝ × ℝ) : ℝ := a * p.1 + Real.sqrt (1 - a ^ 2) * p.2

/-- Gaussian mixing preserves the centered law, including zero variance. -/
theorem measurePreserving_mix (a : ℝ) (ha : |a| ≤ 1) (v : ℝ≥0) :
    MeasurePreserving (mix a) ((gaussianReal 0 v).prod (gaussianReal 0 v))
      (gaussianReal 0 v) := by
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 v)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 v)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hv : NNReal.mk (a ^ 2) (sq_nonneg a) * v +
      NNReal.mk ((Real.sqrt (1 - a ^ 2)) ^ 2) (sq_nonneg _) * v = v := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hs]
    ring
  refine ⟨by unfold mix; fun_prop, ?_⟩
  have he := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)
      (X := fun x : ℝ ↦ a * x) (Y := fun z : ℝ ↦ Real.sqrt (1 - a ^ 2) * z)
      (by fun_prop) (by fun_prop))
    (gaussianReal_const_mul hfst a) (gaussianReal_const_mul hsnd (Real.sqrt (1 - a ^ 2)))
  change ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    (fun p : ℝ × ℝ ↦ a * p.1 + Real.sqrt (1 - a ^ 2) * p.2) = _
  simpa only [mul_zero, zero_add, hv, Pi.add_def] using he

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise finite-dimensional mixing. -/
def mixPi (a : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i ↦ mix a (p.1 i, p.2 i)

/-- The finite product Gaussian law is invariant, with no dimension-dependent constant. -/
theorem measurePreserving_mixPi (a : ℝ) (ha : |a| ≤ 1) (v : ι → ℝ≥0) :
    MeasurePreserving (mixPi a)
      ((Measure.pi (fun i ↦ gaussianReal 0 (v i))).prod
        (Measure.pi (fun i ↦ gaussianReal 0 (v i))))
      (Measure.pi (fun i ↦ gaussianReal 0 (v i))) := by
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i ↦ gaussianReal 0 (v i)) (fun i ↦ gaussianReal 0 (v i))).symm
  exact (measurePreserving_pi _ _ (fun i ↦ measurePreserving_mix a ha (v i))).comp he

variable (v : ι → ℝ≥0)

/-- Pullback along the retained coordinate is an actual L² isometry. -/
def retain : Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i))) →ₗᵢ[ℝ]
    Lp ℝ 2 ((Measure.pi (fun i ↦ gaussianReal 0 (v i))).prod
      (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

/-- Gaussian-law invariance gives an isometric pullback of every L² class. -/
def pullback (a : ℝ) (ha : |a| ≤ 1) :
    Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i))) →ₗᵢ[ℝ]
      Lp ℝ 2 ((Measure.pi (fun i ↦ gaussianReal 0 (v i))).prod
        (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :=
  Lp.compMeasurePreservingₗᵢ ℝ (mixPi a) (measurePreserving_mixPi a ha v)

/-- Mehler's L² operator is the actual adjoint of retention after Gaussian mixing. -/
def operator (a : ℝ) (ha : |a| ≤ 1) :
    Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i))) →L[ℝ]
      Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i))) :=
  (retain v).toContinuousLinearMap.adjoint.comp (pullback v a ha).toContinuousLinearMap

/-- The constructed Mehler operator contracts L² in every finite dimension. -/
theorem norm_operator_le (a : ℝ) (ha : |a| ≤ 1)
    (f : Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :
    ‖operator v a ha f‖ ≤ ‖f‖ := by
  have hb : ‖(retain v).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (retain v).norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖(retain v).toContinuousLinearMap.adjoint‖ * ‖pullback v a ha f‖ :=
      (retain v).toContinuousLinearMap.adjoint.le_opNorm _
    _ ≤ 1 * ‖f‖ := by rw [(pullback v a ha).norm_map]; gcongr
    _ = _ := one_mul _

/-- Its weak integral formula uses the literal finite-dimensional Gaussian mixture. -/
theorem inner_operator (a : ℝ) (ha : |a| ≤ 1)
    (f g : Lp ℝ 2 (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) :
    inner ℝ g (operator v a ha f) =
      ∫ p, g p.1 * f (mixPi a p)
        ∂((Measure.pi (fun i ↦ gaussianReal 0 (v i))).prod
          (Measure.pi (fun i ↦ gaussianReal 0 (v i)))) := by
  change inner ℝ g ((retain v).toContinuousLinearMap.adjoint (pullback v a ha f)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g measurePreserving_fst,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mixPi a ha v)] with p hg hf
  change ((Lp.compMeasurePreserving (mixPi a) (measurePreserving_mixPi a ha v)) f) p *
    ((Lp.compMeasurePreserving Prod.fst measurePreserving_fst) g) p = _
  rw [hf, hg]
  exact mul_comm _ _

end PAM.GaussianMehler
