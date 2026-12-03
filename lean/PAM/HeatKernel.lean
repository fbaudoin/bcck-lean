module

public import PAM.HeatPositivity
public import PAM.HeatSolution

/-!
# The physical heat kernel of the bounded heat evolution

The normalized vertex vector represents physical evaluation under the original weighted
Hilbert inner product. Its evolved physical values are the complex kernel coefficients.
Their real parts define the manuscript's real kernel; at nonnegative time positivity proves
that these real parts recover the full coefficients exactly. No vertex mass is changed.
-/

@[expose] public section

open scoped ComplexConjugate Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The Hilbert vector representing physical evaluation at one vertex. -/
def kernelVector (y : V) : G.Hilbert := by
  classical
  exact lp.single 2 y ((G.rootMass y : ℂ)⁻¹)

/-- Pairing with the normalized vertex vector gives the original physical value. -/
theorem inner_kernelVector (y : V) (u : G.Hilbert) :
    inner ℂ (G.kernelVector y) u = G.value u y := by
  classical
  rw [kernelVector, lp.inner_single_left]
  simp [value, RCLike.inner_apply, div_eq_mul_inv, mul_comm]

/-- Its physical value is the delta function divided by the original vertex mass. -/
theorem value_kernelVector (x y : V) :
    G.value (G.kernelVector y) x = if x = y then (G.mass y : ℂ)⁻¹ else 0 := by
  classical
  by_cases h : x = y
  · subst x
    simp only [kernelVector, value, lp.single_apply_self, div_eq_mul_inv]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, G.rootMass_sq]
    simp
  · simp [kernelVector, value, lp.single_apply, h]

/-- The normalized vertex vector is physically nonnegative. -/
theorem physicallyNonnegative_kernelVector (y : V) :
    G.PhysicallyNonnegative (G.kernelVector y) := by
  intro x
  rw [G.value_kernelVector]
  split_ifs
  · constructor
    · simp only [← Complex.ofReal_inv, Complex.ofReal_im]
    · rw [← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_nonneg.mpr (G.mass_pos y).le
  · simp

/-- Complex coefficients of the heat operator in the physical vertex normalization. -/
def heatKernelComplex (t : ℝ) (x y : V) : ℂ :=
  G.value (G.heatOperator t (G.kernelVector y)) x

/-- The real physical heat kernel; for nonnegative time its complex embedding is exact. -/
def heatKernel (t : ℝ) (x y : V) : ℝ := (G.heatKernelComplex t x y).re

/-- The operator coefficient is the pairing of the original normalized vertex vectors. -/
theorem heatKernelComplex_eq_inner (t : ℝ) (x y : V) :
    G.heatKernelComplex t x y =
      inner ℂ (G.kernelVector x) (G.heatOperator t (G.kernelVector y)) :=
  (G.inner_kernelVector x _).symm

/-- Self-adjointness gives Hermitian symmetry of the all-real-time complex coefficients. -/
theorem heatKernelComplex_conj_symm (t : ℝ) (x y : V) :
    G.heatKernelComplex t x y = conj (G.heatKernelComplex t y x) := by
  rw [G.heatKernelComplex_eq_inner, G.heatKernelComplex_eq_inner, inner_conj_symm]
  exact ((G.heatOperator_selfAdjoint t).isSymmetric (G.kernelVector x)
    (G.kernelVector y)).symm

/-- The real kernel is symmetric in its physical vertices. -/
theorem heatKernel_symm (t : ℝ) (x y : V) : G.heatKernel t x y = G.heatKernel t y x := by
  unfold heatKernel
  rw [G.heatKernelComplex_conj_symm]
  simp

/-- Physical positivity forces all nonnegative-time coefficients to be real. -/
theorem heatKernelComplex_im (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    (G.heatKernelComplex t x y).im = 0 :=
  (G.value_heatOperator_nonneg t ht (G.kernelVector y)
    (G.physicallyNonnegative_kernelVector y) x).1

/-- The physical heat kernel is nonnegative at nonnegative times. -/
theorem heatKernel_nonneg (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.heatKernel t x y :=
  (G.value_heatOperator_nonneg t ht (G.kernelVector y)
    (G.physicallyNonnegative_kernelVector y) x).2

/-- For nonnegative time the real kernel recovers the full complex operator coefficient. -/
theorem ofReal_heatKernel (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    (G.heatKernel t x y : ℂ) = G.heatKernelComplex t x y := by
  apply Complex.ext
  · rfl
  · exact (G.heatKernelComplex_im t ht x y).symm

/-- At zero the kernel is the physical delta divided by the original mass. -/
theorem heatKernel_zero (x y : V) :
    G.heatKernel 0 x y = if x = y then (G.mass y)⁻¹ else 0 := by
  classical
  simp only [heatKernel, heatKernelComplex, G.heatOperator_zero_apply, G.value_kernelVector]
  split_ifs <;> simp [← Complex.ofReal_inv]

/-- Each physical complex kernel coefficient is continuous at every real time. -/
theorem continuous_heatKernelComplex (x y : V) :
    Continuous (fun t : ℝ ↦ G.heatKernelComplex t x y) :=
  (G.continuous_value x).comp (G.continuous_heatOperator_apply (G.kernelVector y))

/-- Each physical real kernel coefficient is continuous at every real time. -/
theorem continuous_heatKernel (x y : V) : Continuous (fun t : ℝ ↦ G.heatKernel t x y) :=
  Complex.continuous_re.comp (G.continuous_heatKernelComplex x y)

/-- The physical complex column solves the original graph heat equation. -/
theorem heatKernelComplex_hasDerivAt (x y : V) (t : ℝ) :
    HasDerivAt (fun s ↦ G.heatKernelComplex s x y)
      (G.laplacian (G.value (G.heatOperator t (G.kernelVector y))) x) t :=
  G.value_heatOperator_hasDerivAt (G.kernelVector y) x t

end

end PAM.LocallyFiniteGraph.WeightedGraph
