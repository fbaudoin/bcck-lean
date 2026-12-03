module

public import PAM.HeatKernel

/-!
# Physical kernel representation and composition

The existing weighted Hilbert inner product gives absolute summability of each kernel
row against any Hilbert vector's physical values. Self-adjointness identifies that
pairing with the evolved value. Composition then yields the weighted kernel law.
The complex coefficients are available at all real times; statements using the real
physical kernel impose nonnegative times where positivity identifies both kernels.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Each complex kernel row against physical Hilbert values is summable. -/
theorem summable_heatKernelComplex_value (t : ℝ) (u : G.Hilbert) (x : V) :
    Summable (fun y ↦ G.heatKernelComplex t x y * G.value u y * (G.mass y : ℂ)) := by
  convert G.summable_weighted_value_inner (G.heatOperator t (G.kernelVector x)) u using 1
  funext y
  change G.heatKernelComplex t x y * G.value u y * (G.mass y : ℂ) =
    (G.mass y : ℂ) * conj (G.heatKernelComplex t y x) * G.value u y
  rw [← G.heatKernelComplex_conj_symm t x y]
  ring

/-- The all-real-time complex kernel represents the existing operator on every Hilbert vector. -/
theorem value_heatOperator_eq_tsum_complex (t : ℝ) (u : G.Hilbert) (x : V) :
    G.value (G.heatOperator t u) x =
      ∑' y, G.heatKernelComplex t x y * G.value u y * (G.mass y : ℂ) := by
  calc
    G.value (G.heatOperator t u) x =
        inner ℂ (G.kernelVector x) (G.heatOperator t u) := (G.inner_kernelVector x _).symm
    _ = inner ℂ (G.heatOperator t (G.kernelVector x)) u :=
      ((G.heatOperator_selfAdjoint t).isSymmetric (G.kernelVector x) u).symm
    _ = ∑' y, (G.mass y : ℂ) * conj (G.heatKernelComplex t y x) * G.value u y :=
      G.inner_eq_tsum_weighted _ _
    _ = _ := by
      apply tsum_congr
      intro y
      rw [← G.heatKernelComplex_conj_symm t x y]
      ring

/-- The real physical kernel row is summable against every Hilbert vector at nonnegative time. -/
theorem summable_heatKernel_value (t : ℝ) (ht : 0 ≤ t) (u : G.Hilbert) (x : V) :
    Summable (fun y ↦ (G.heatKernel t x y : ℂ) * G.value u y * (G.mass y : ℂ)) := by
  simpa only [G.ofReal_heatKernel t ht] using G.summable_heatKernelComplex_value t u x

/-- The manuscript's weighted physical kernel formula on the entire weighted Hilbert space. -/
theorem value_heatOperator_eq_tsum (t : ℝ) (ht : 0 ≤ t) (u : G.Hilbert) (x : V) :
    G.value (G.heatOperator t u) x =
      ∑' y, (G.heatKernel t x y : ℂ) * G.value u y * (G.mass y : ℂ) := by
  simpa only [G.ofReal_heatKernel t ht] using G.value_heatOperator_eq_tsum_complex t u x

/-- The weighted complex kernel composition series is genuinely summable at all real times. -/
theorem summable_heatKernelComplex_comp (s t : ℝ) (x y : V) :
    Summable (fun z ↦ G.heatKernelComplex s x z * G.heatKernelComplex t z y *
      (G.mass z : ℂ)) :=
  G.summable_heatKernelComplex_value s (G.heatOperator t (G.kernelVector y)) x

/-- Composition of the existing heat operators gives the weighted complex kernel law. -/
theorem heatKernelComplex_add (s t : ℝ) (x y : V) :
    G.heatKernelComplex (s + t) x y =
      ∑' z, G.heatKernelComplex s x z * G.heatKernelComplex t z y * (G.mass z : ℂ) := by
  change G.value (G.heatOperator (s + t) (G.kernelVector y)) x = _
  rw [G.heatOperator_add, ContinuousLinearMap.comp_apply]
  exact G.value_heatOperator_eq_tsum_complex s (G.heatOperator t (G.kernelVector y)) x

/-- The physical weighted kernel composition series is summable for nonnegative times. -/
theorem summable_heatKernel_comp (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : V) :
    Summable (fun z ↦ G.heatKernel s x z * G.heatKernel t z y * G.mass z) := by
  have h := (Complex.hasSum_re (G.summable_heatKernelComplex_comp s t x y).hasSum).summable
  simpa only [← G.ofReal_heatKernel s hs, ← G.ofReal_heatKernel t ht,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h

/-- The Chapman--Kolmogorov law in the original physical vertex measure. -/
theorem heatKernel_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : V) :
    G.heatKernel (s + t) x y =
      ∑' z, G.heatKernel s x z * G.heatKernel t z y * G.mass z := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum (fun z ↦ G.heatKernel s x z * G.heatKernel t z y * G.mass z)]
  simpa only [Complex.ofReal_mul, G.ofReal_heatKernel s hs,
    G.ofReal_heatKernel t ht, G.ofReal_heatKernel (s + t) (add_nonneg hs ht)] using
    G.heatKernelComplex_add s t x y

end

end PAM.LocallyFiniteGraph.WeightedGraph
