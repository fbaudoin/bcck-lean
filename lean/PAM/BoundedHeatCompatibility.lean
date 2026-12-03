module

public import PAM.BoundedHeatOperator
public import PAM.HeatKernelRepresentation

/-!
# Constants, positivity, and compatibility of the bounded heat evolution

The bounded model stores physical functions directly. Agreement with the earlier
Hilbert model is stated only when the physical values of that Hilbert vector are
bounded. Constants require no finite-mass or square-summability assumption.
-/

@[expose] public section

open scoped NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- All bounded constant physical functions are fixed by the heat evolution. -/
@[simp] theorem boundedHeatOperator_constant (t : ℝ≥0) (c : ℂ) :
    G.boundedHeatOperator t (G.boundedConstant c) = G.boundedConstant c := by
  apply lp.ext
  funext x
  rw [G.boundedHeatOperator_apply]
  simp only [G.boundedConstant_apply]
  calc
    (∑' y, (G.heatKernel t x y : ℂ) * c * (G.mass y : ℂ)) =
        (∑' y, ((G.heatKernel t x y * G.mass y : ℝ) : ℂ)) * c := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro y
      push_cast
      ring
    _ = c := by
      rw [← Complex.ofReal_tsum, G.tsum_heatKernel_mass t t.2 x]
      simp

/-- A bounded real physical function remains real under the bounded evolution. -/
theorem boundedHeatOperator_im (t : ℝ≥0) (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0) (x : V) : (G.boundedHeatOperator t f x).im = 0 := by
  rw [G.boundedHeatOperator_apply, Complex.im_tsum (G.summable_heatKernel_bounded t f x)]
  simp [Complex.mul_im, hf]

/-- The bounded extension preserves real nonnegative physical functions at every vertex. -/
theorem boundedHeatOperator_nonneg (t : ℝ≥0) (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re) (x : V) :
    (G.boundedHeatOperator t f x).im = 0 ∧ 0 ≤ (G.boundedHeatOperator t f x).re := by
  refine ⟨G.boundedHeatOperator_im t f (fun y ↦ (hf y).1) x, ?_⟩
  rw [G.boundedHeatOperator_apply, Complex.re_tsum (G.summable_heatKernel_bounded t f x)]
  apply tsum_nonneg
  intro y
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_nonneg (mul_nonneg (G.heatKernel_nonneg t t.2 x y) (hf y).2) (G.mass_pos y).le

/-- On the overlap of bounded physical functions and the weighted Hilbert space, both
evolutions agree. The hypothesis concerns `G.value`, not scaled Hilbert coordinates. -/
theorem boundedHeatOperator_eq_hilbert (t : ℝ≥0) (f : G.Bounded) (u : G.Hilbert)
    (hf : ∀ y, f y = G.value u y) (x : V) :
    G.boundedHeatOperator t f x = G.value (G.heatOperator t u) x := by
  rw [G.boundedHeatOperator_apply, G.value_heatOperator_eq_tsum t t.2 u x]
  apply tsum_congr
  intro y
  rw [hf y]

end

end PAM.LocallyFiniteGraph.WeightedGraph
