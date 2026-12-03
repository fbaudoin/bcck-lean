module

public import PAM.BoundedHeatOperator
public import PAM.HeatKernelRepresentation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The semigroup law on bounded physical functions

The physical kernel's nonnegative rows have total mass one. This proves joint
summability of the composed kernel against every bounded physical function before
the two vertex sums are exchanged. The weighted Chapman--Kolmogorov law then
identifies composition with addition of nonnegative times.
-/

@[expose] public section

open scoped NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

private def kernelWeight (t : ℝ≥0) (x y : V) : ℝ := G.heatKernel t x y * G.mass y

private theorem kernelWeight_nonneg (t : ℝ≥0) (x y : V) :
    0 ≤ G.kernelWeight t x y :=
  mul_nonneg (G.heatKernel_nonneg t t.property x y) (G.mass_pos y).le

private theorem summable_kernelWeight (t : ℝ≥0) (x : V) :
    Summable (G.kernelWeight t x) := G.summable_heatKernel_mass t t.property x

private theorem tsum_kernelWeight (t : ℝ≥0) (x : V) :
    ∑' y, G.kernelWeight t x y = 1 := G.tsum_heatKernel_mass t t.property x

private theorem kernelWeight_add (s t : ℝ≥0) (x y : V) :
    G.kernelWeight (s + t) x y = ∑' z, G.kernelWeight s x z * G.kernelWeight t z y := by
  unfold kernelWeight
  rw [NNReal.coe_add, G.heatKernel_add s t s.property t.property, ← tsum_mul_right]
  apply tsum_congr
  intro z
  ring

private theorem boundedHeatOperator_apply_weight (t : ℝ≥0) (f : G.Bounded) (x : V) :
    G.boundedHeatOperator t f x = ∑' y, (G.kernelWeight t x y : ℂ) * f y := by
  rw [G.boundedHeatOperator_apply]
  apply tsum_congr
  intro y
  simp only [kernelWeight, Complex.ofReal_mul]
  ring

private theorem summable_composedKernelWeight (s t : ℝ≥0) (x : V) :
    Summable (fun p : V × V ↦ G.kernelWeight s x p.1 * G.kernelWeight t p.1 p.2) := by
  apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (G.kernelWeight_nonneg s x p.1) (G.kernelWeight_nonneg t p.1 p.2))).2
  constructor
  · intro z
    exact (G.summable_kernelWeight t z).mul_left (G.kernelWeight s x z)
  · simpa only [tsum_mul_left, G.tsum_kernelWeight, mul_one] using
      G.summable_kernelWeight s x

/-- The double physical kernel series against bounded data is genuinely summable. -/
theorem summable_boundedHeatKernel_comp (s t : ℝ≥0) (f : G.Bounded) (x : V) :
    Summable (fun p : V × V ↦
      ((G.heatKernel s x p.1 * G.mass p.1 : ℝ) : ℂ) *
        ((G.heatKernel t p.1 p.2 * G.mass p.2 : ℝ) : ℂ) * f p.2) := by
  change Summable (fun p : V × V ↦
    (G.kernelWeight s x p.1 : ℂ) * (G.kernelWeight t p.1 p.2 : ℂ) * f p.2)
  apply ((G.summable_composedKernelWeight s t x).mul_right ‖f‖).of_norm_bounded
  intro p
  simp only [norm_mul, Complex.norm_of_nonneg (G.kernelWeight_nonneg s x p.1),
    Complex.norm_of_nonneg (G.kernelWeight_nonneg t p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f p.2)
    (mul_nonneg (G.kernelWeight_nonneg s x p.1) (G.kernelWeight_nonneg t p.1 p.2))

/-- At zero the bounded physical heat evolution is the identity. -/
@[simp] theorem boundedHeatOperator_zero :
    G.boundedHeatOperator 0 = ContinuousLinearMap.id ℂ G.Bounded := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  rw [G.boundedHeatOperator_apply]
  simp only [NNReal.coe_zero, G.heatKernel_zero]
  rw [tsum_eq_single x]
  · have hx : (G.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.mass_pos x).ne'
    simp [hx, mul_comm]
  · intro y hy
    simp [Ne.symm hy]

/-- The physical heat evolution is a semigroup on all bounded functions. -/
theorem boundedHeatOperator_add (s t : ℝ≥0) :
    G.boundedHeatOperator (s + t) =
      (G.boundedHeatOperator s).comp (G.boundedHeatOperator t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  change G.boundedHeatOperator (s + t) f x =
    G.boundedHeatOperator s (G.boundedHeatOperator t f) x
  symm
  rw [G.boundedHeatOperator_apply_weight, G.boundedHeatOperator_apply_weight]
  simp_rw [G.boundedHeatOperator_apply_weight]
  have h : Summable (Function.uncurry (fun z y ↦
      (G.kernelWeight s x z : ℂ) * (G.kernelWeight t z y : ℂ) * f y)) := by
    apply (G.summable_boundedHeatKernel_comp s t f x).congr
    intro p
    rfl
  calc
    _ = ∑' z, ∑' y, (G.kernelWeight s x z : ℂ) *
        (G.kernelWeight t z y : ℂ) * f y := by
      apply tsum_congr
      intro z
      rw [← tsum_mul_left]
      apply tsum_congr
      intro y
      exact (mul_assoc _ _ _).symm
    _ = ∑' y, ∑' z, (G.kernelWeight s x z : ℂ) *
        (G.kernelWeight t z y : ℂ) * f y := h.tsum_comm.symm
    _ = ∑' y, (∑' z, (G.kernelWeight s x z : ℂ) *
        (G.kernelWeight t z y : ℂ)) * f y := by simp_rw [tsum_mul_right]
    _ = _ := by
      apply tsum_congr
      intro y
      have hw : (∑' z, (G.kernelWeight s x z : ℂ) *
          (G.kernelWeight t z y : ℂ)) = (G.kernelWeight (s + t) x y : ℂ) := by
        rw [G.kernelWeight_add, Complex.ofReal_tsum]
        apply tsum_congr
        intro z
        exact (Complex.ofReal_mul _ _).symm
      rw [hw]

end

end PAM.LocallyFiniteGraph.WeightedGraph
