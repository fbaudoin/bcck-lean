module
public import BCCK.FiniteGaussianStein
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Linear

/-! # Ordinary Gaussian-coordinate derivatives of actual linear pullbacks

The scalar slices in finite Gaussian integration by parts are derived from
ordinary Frechet derivatives, including arbitrary singular linear maps.
-/

@[expose] public section
open MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianSliceDerivative

/-- The literal selected-coordinate insertion has its genuine vector derivative. -/
theorem hasDerivAt_insert (n : ℕ) (i : Fin (n + 1)) (z : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (i.insertNth t z : Fin (n + 1) → ℝ))
      (i.insertNth 1 (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) x := by
  apply hasDerivAt_pi.mpr
  intro j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · convert ((ContinuousLinearMap.id ℝ ℝ).hasDerivAt (x := x)) using 1
    · ext t
      simp only [Fin.insertNth_apply_same, ContinuousLinearMap.id_apply]
    · simp only [Fin.insertNth_apply_same, ContinuousLinearMap.id_apply]
  · simpa only [Fin.insertNth_apply_succAbove, Pi.zero_apply] using hasDerivAt_const x (z k)

/-- A genuine multivariable derivative gives every scalar Gaussian slice derivative
of its literal linear pullback, with no rank or independence premise on the map. -/
theorem hasDerivAt_linear_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (i : Fin (n + 1)) (A : (Fin (n + 1) → ℝ) →L[ℝ] E)
    (f : E → ℝ) (L : E → E →L[ℝ] ℝ) (hf : ∀ y, HasFDerivAt f (L y) y)
    (z : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ f (A (i.insertNth t z)))
      (L (A (i.insertNth x z)) (A (i.insertNth 1 (0 : Fin n → ℝ)))) x :=
  (hf _).comp_hasDerivAt x
    (A.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_insert n i z x))

end BCCK.GaussianSliceDerivative
