module

public import PAM.HeatKernelMass

/-!
# The physical heat operator on bounded functions

Mathlib's `lp` space with exponent infinity stores the actual bounded physical functions,
with the supremum norm. Unlike `G.Hilbert`, these coordinates are not mass-scaled.
The existing conservative physical kernel defines a complex linear contraction for every
nonnegative time. Each kernel sum is proved absolutely summable before being used.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*}

/-- Bounded complex physical functions with the supremum norm. -/
abbrev Bounded (_G : WeightedGraph V) := lp (fun _ : V ↦ ℂ) ∞

variable (G : WeightedGraph V)

/-- A constant physical function is bounded even when it is not square summable. -/
def boundedConstant (c : ℂ) : G.Bounded :=
  ⟨fun _ ↦ c, memℓp_infty (bddAbove_singleton.mono Set.range_const_subset)⟩

/-- The bounded constant has the stated physical value at every vertex. -/
@[simp] theorem boundedConstant_apply (c : ℂ) (x : V) : G.boundedConstant c x = c := rfl

private theorem norm_heatKernel_bounded_term_le (t : ℝ≥0) (f : G.Bounded) (x y : V) :
    ‖(G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ)‖ ≤
      (G.heatKernel t x y * G.mass y) * ‖f‖ := by
  have hq : ‖(G.heatKernel t x y : ℂ)‖ = G.heatKernel t x y :=
    Complex.norm_of_nonneg (G.heatKernel_nonneg t t.2 x y)
  have hm : ‖(G.mass y : ℂ)‖ = G.mass y := Complex.norm_of_nonneg (G.mass_pos y).le
  simp only [norm_mul, hq, hm]
  calc
    G.heatKernel t x y * ‖f y‖ * G.mass y ≤ G.heatKernel t x y * ‖f‖ * G.mass y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f y)
          (G.heatKernel_nonneg t t.2 x y)) (G.mass_pos y).le
    _ = _ := by ring

/-- Every physical kernel row is summable against every bounded complex function. -/
theorem summable_heatKernel_bounded (t : ℝ≥0) (f : G.Bounded) (x : V) :
    Summable (fun y ↦ (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ)) :=
  ((G.summable_heatKernel_mass t t.2 x).mul_right ‖f‖).of_norm_bounded
    (G.norm_heatKernel_bounded_term_le t f x)

/-- The physical kernel average is bounded by the input's supremum norm. -/
theorem norm_tsum_heatKernel_bounded_le (t : ℝ≥0) (f : G.Bounded) (x : V) :
    ‖∑' y, (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ)‖ ≤ ‖f‖ := by
  have hs : HasSum (fun y ↦ G.heatKernel t x y * G.mass y) 1 := by
    simpa only [G.tsum_heatKernel_mass t t.2 x] using
      (G.summable_heatKernel_mass t t.2 x).hasSum
  simpa only [one_mul] using tsum_of_norm_bounded (hs.mul_right ‖f‖)
    (G.norm_heatKernel_bounded_term_le t f x)

/-- The physical kernel average as a complex linear map on bounded functions. -/
def boundedHeatLinear (t : ℝ≥0) : G.Bounded →ₗ[ℂ] G.Bounded where
  toFun f := ⟨fun x ↦ ∑' y, (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ), by
    apply memℓp_infty
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact G.norm_tsum_heatKernel_bounded_le t f x⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change (∑' y, (G.heatKernel t x y : ℂ) * (f y + g y) * (G.mass y : ℂ)) = _
    simp only [mul_add, add_mul]
    exact (G.summable_heatKernel_bounded t f x).tsum_add
      (G.summable_heatKernel_bounded t g x)
  map_smul' c f := by
    apply lp.ext
    funext x
    change (∑' y, (G.heatKernel t x y : ℂ) * (c * f y) * (G.mass y : ℂ)) =
      c * ∑' y, (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ)
    rw [← tsum_mul_left]
    apply tsum_congr
    intro y
    ring

private theorem norm_boundedHeatLinear_le (t : ℝ≥0) (f : G.Bounded) :
    ‖G.boundedHeatLinear t f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg f)
  intro x
  exact G.norm_tsum_heatKernel_bounded_le t f x

/-- The existing physical kernel acting on all bounded functions at nonnegative time. -/
def boundedHeatOperator (t : ℝ≥0) : G.Bounded →L[ℂ] G.Bounded :=
  (boundedHeatLinear G t).mkContinuous 1 (fun f ↦ by
    simpa only [one_mul] using G.norm_boundedHeatLinear_le t f)

/-- The extension uses the original physical kernel and original vertex masses. -/
@[simp] theorem boundedHeatOperator_apply (t : ℝ≥0) (f : G.Bounded) (x : V) :
    G.boundedHeatOperator t f x =
      ∑' y, (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ) := rfl

/-- Every output physical value is bounded by the input's supremum norm. -/
theorem norm_boundedHeatOperator_apply_apply_le (t : ℝ≥0) (f : G.Bounded) (x : V) :
    ‖G.boundedHeatOperator t f x‖ ≤ ‖f‖ :=
  G.norm_tsum_heatKernel_bounded_le t f x

/-- The extension contracts every bounded physical function in the supremum norm. -/
theorem norm_boundedHeatOperator_apply_le (t : ℝ≥0) (f : G.Bounded) :
    ‖G.boundedHeatOperator t f‖ ≤ ‖f‖ :=
  G.norm_boundedHeatLinear_le t f

/-- The bounded physical heat operator has norm at most one, including empty vertex types. -/
theorem norm_boundedHeatOperator_le (t : ℝ≥0) : ‖G.boundedHeatOperator t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using G.norm_boundedHeatOperator_apply_le t f

end

end PAM.LocallyFiniteGraph.WeightedGraph
