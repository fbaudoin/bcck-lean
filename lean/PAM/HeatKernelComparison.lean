module

public import PAM.HeatKernelRepresentation
public import PAM.HeatKernelLowerBound

/-!
# Exponential time comparison for the original physical heat kernel

The weighted Chapman–Kolmogorov series is genuinely summable and nonnegative.
Retaining the intermediate vertex at the starting point and using the existing
diagonal lower bound proves the deterministic comparison in `lem:covariance-test`.
No Markov process or path-event interpretation is used.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Keeping the starting vertex in the kernel composition gives an exponential lower bound. -/
theorem exp_neg_mul_heatKernel_le (r τ : ℝ) (hr : 0 ≤ r) (hrt : r ≤ τ) (x y : V) :
    Real.exp (-(τ - r)) * G.heatKernel r x y ≤ G.heatKernel τ x y := by
  have hd : 0 ≤ τ - r := sub_nonneg.mpr hrt
  have hs := G.summable_heatKernel_comp (τ - r) r hd hr x y
  have hterm := hs.le_tsum x (fun z _ ↦ mul_nonneg
    (mul_nonneg (G.heatKernel_nonneg (τ - r) hd x z)
      (G.heatKernel_nonneg r hr z y)) (G.mass_pos z).le)
  rw [← G.heatKernel_add (τ - r) r hd hr x y, sub_add_cancel] at hterm
  calc
    Real.exp (-(τ - r)) * G.heatKernel r x y ≤
        (G.heatKernel (τ - r) x x * G.mass x) * G.heatKernel r x y :=
      mul_le_mul_of_nonneg_right
        (G.exp_neg_le_heatKernel_diagonal_mul_mass (τ - r) hd x)
        (G.heatKernel_nonneg r hr x y)
    _ = G.heatKernel (τ - r) x x * G.heatKernel r x y * G.mass x := by ring
    _ ≤ G.heatKernel τ x y := hterm

/-- The exponential time comparison used in the proof of `lem:covariance-test`. -/
theorem heatKernel_time_comparison (r τ : ℝ) (hr : 0 ≤ r) (hrt : r ≤ τ) (x y : V) :
    G.heatKernel r x y ≤ Real.exp (τ - r) * G.heatKernel τ x y := by
  calc
    G.heatKernel r x y =
        Real.exp (τ - r) * (Real.exp (-(τ - r)) * G.heatKernel r x y) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (τ - r) * G.heatKernel τ x y :=
      mul_le_mul_of_nonneg_left (G.exp_neg_mul_heatKernel_le r τ hr hrt x y)
        (Real.exp_pos _).le

end

end PAM.LocallyFiniteGraph.WeightedGraph
