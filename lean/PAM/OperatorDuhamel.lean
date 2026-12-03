module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Norm-integrable forward Duhamel for genuine bounded operator exponentials -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace PAM.OperatorDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

local instance : NormedAlgebra ℝ (E →L[ℂ] E) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

/-- The original all-real-time operator exponential. -/
def evolution (A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := NormedSpace.exp (t • A)

/-- The derivative with the generator on the left, in operator norm. -/
theorem hasDerivAt_left (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (evolution A) (A * evolution A t) t := hasDerivAt_exp_smul_const' A t

/-- The derivative with the generator on the right, in operator norm. -/
theorem hasDerivAt_right (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (evolution A) (evolution A t * A) t := hasDerivAt_exp_smul_const A t

/-- The true exponential is continuous in operator norm. -/
theorem continuous_evolution (A : E →L[ℂ] E) : Continuous (evolution A) :=
  (show Differentiable ℝ (evolution A) from
    fun t ↦ (hasDerivAt_left A t).differentiableAt).continuous

/-- The two-generator variation-of-constants integrand is norm continuous. -/
theorem continuous_integrand (A B : E →L[ℂ] E) (t : ℝ) :
    Continuous (fun s ↦ evolution (A + B) s * B * evolution A (t - s)) := by
  exact ((continuous_evolution (A + B)).mul continuous_const).mul
    ((continuous_evolution A).comp (continuous_const.sub continuous_id))

/-- Forward Duhamel holds as an equality of the actual bounded operators. -/
theorem operator_eq (A B : E →L[ℂ] E) (t : ℝ) :
    evolution (A + B) t = evolution A t +
      ∫ s in 0..t, evolution (A + B) s * B * evolution A (t - s) := by
  have hd (s : ℝ) : HasDerivAt
      (fun s ↦ evolution (A + B) s * evolution A (t - s))
      (evolution (A + B) s * B * evolution A (t - s)) s := by
    have hk := (hasDerivAt_left A (t - s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have h := (hasDerivAt_right (A + B) s).mul hk
    convert h using 1
    · rfl
    · change _ = evolution (A + B) s * (A + B) * evolution A (t - s) +
        evolution (A + B) s * ((0 - 1 : ℝ) • (A * evolution A (t - s)))
      simp only [zero_sub, neg_smul, one_smul, mul_neg]
      noncomm_ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_integrand A B t).intervalIntegrable 0 t)
  simp only [evolution, sub_self, zero_smul ℝ A, zero_smul ℝ (A + B),
    NormedSpace.exp_zero, mul_one, one_mul, sub_zero] at hi
  exact (eq_add_of_sub_eq hi.symm).trans (add_comm _ _)

/-- Duhamel remains exact after applying a vector and a continuous physical observable. -/
theorem observable_eq (A B : E →L[ℂ] E) (f : E) (L : E →L[ℂ] ℂ) (t : ℝ) :
    L (evolution (A + B) t f) = L (evolution A t f) +
      ∫ s in 0..t, L (evolution (A + B) s (B (evolution A (t - s) f))) := by
  have h := congrArg (fun T : E →L[ℂ] E ↦ L (T f)) (operator_eq A B t)
  let J := L.comp (ContinuousLinearMap.apply ℂ E f)
  have he := J.intervalIntegral_comp_comm
    ((continuous_integrand A B t).intervalIntegrable (μ := volume) 0 t)
  simp only [add_apply, map_add] at h
  exact h.trans (congrArg (fun z ↦ L (evolution A t f) + z) he.symm)

end PAM.OperatorDuhamel
