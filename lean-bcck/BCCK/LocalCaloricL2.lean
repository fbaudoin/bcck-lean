module

public import BCCK.L2ZeroExtension
public import BCCK.SourceDirichletFormContract
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Weak differentiation on the restricted spatial L² space -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.LocalCaloricL2

variable {X : Type*} [MeasurableSpace X]
variable {ν ρ : Measure X}

/-- Changing to a smaller measure gives the original continuous restriction. -/
def restrictLE (h : ν ≤ ρ) : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ν :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ∞) (by simpa using h)

theorem restrictLE_ae (h : ν ≤ ρ) (f : Lp ℝ 2 ρ) :
    (restrictLE h f : X → ℝ) =ᵐ[ν] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

theorem restrictLE_comp {μ : Measure X} (hν : ν ≤ ρ) (hρ : ρ ≤ μ) (f : Lp ℝ 2 μ) :
    restrictLE hν (restrictLE hρ f) = restrictLE (hν.trans hρ) f := by
  apply Lp.ext
  exact (restrictLE_ae hν (restrictLE hρ f)).trans
    (((restrictLE_ae hρ f).filter_mono (ae_mono hν)).trans
      (restrictLE_ae (hν.trans hρ) f).symm)

/-- Every test on the smaller measure pulls back through the actual adjoint. -/
theorem weakDerivative_restrict (h : ν ≤ ρ) (f : ℝ → Lp ℝ 2 ρ)
    (a : Lp ℝ 2 ρ) (I : Set ℝ) (t : ℝ)
    (hf : ∀ g : Lp ℝ 2 ρ, HasDerivWithinAt (fun q ↦ inner ℝ (f q) g) (inner ℝ a g) I t)
    (g : Lp ℝ 2 ν) : HasDerivWithinAt (fun q ↦ inner ℝ (restrictLE h (f q)) g)
      (inner ℝ (restrictLE h a) g) I t := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using hf ((restrictLE h).adjoint g)

/-- Restricting to a set containing the support of the second factor preserves
the literal inner product, even when the first factor is only locally L². -/
theorem inner_restrict_of_ae_zero (S : Set X) (f g : Lp ℝ 2 ρ)
    (hg : ∀ᵐ x ∂ρ, x ∉ S → g x = 0) :
    inner ℝ (restrictLE (Measure.restrict_le_self (s := S)) f)
        (restrictLE (Measure.restrict_le_self (s := S)) g) = inner ℝ f g := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ x in S, f x * g x ∂ρ := by
      apply integral_congr_ae
      filter_upwards [restrictLE_ae (Measure.restrict_le_self (s := S)) f,
        restrictLE_ae (Measure.restrict_le_self (s := S)) g] with x hf hg
      rw [hf,hg]
    _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero
      (hg.mono fun x hx hxs ↦ by rw [hx hxs,mul_zero])

end BCCK.LocalCaloricL2
