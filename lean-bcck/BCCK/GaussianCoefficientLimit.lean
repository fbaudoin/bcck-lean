module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Fixed-order pairing passes to a continuous tensor limit -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace BCCK.GaussianCoefficientLimit

/-- Agreement at positive smoothing parameters identifies the true limiting pairing. -/
theorem inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℝ≥0 → H) (hf : Continuous f) (z u : H) (hz : f 0 = z)
    (g : ℝ≥0 → ℝ) (c : ℝ) (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (hEq : ∀ ε : ℝ≥0, 0 < ε → inner ℝ (f ε) u = g ε) :
    inner ℝ z u = c := by
  have h₀ : Tendsto f (𝓝[>] 0) (𝓝 z) := hz ▸ (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hi : Tendsto (fun ε ↦ inner ℝ (f ε) u) (𝓝[>] 0) (𝓝 (inner ℝ z u)) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp h₀
  have he : (fun ε ↦ inner ℝ (f ε) u) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hEq ε hε
  exact tendsto_nhds_unique hi (hg.congr' he.symm)

end BCCK.GaussianCoefficientLimit
