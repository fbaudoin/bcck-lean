module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Pairings of absolutely summable Hilbert families

Absolute norm summability justifies the double signed pairing series on arbitrary
index types. No sign condition, enumeration or separability is required.
-/

@[expose] public section

open scoped BigOperators
noncomputable section

namespace PAM.HilbertSeriesPairing

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- Two norm-summable Hilbert families have an absolutely summable double pairing. -/
theorem summable_norm_inner (f : ι → E) (g : κ → E)
    (hf : Summable (fun i ↦ ‖f i‖)) (hg : Summable (fun j ↦ ‖g j‖)) :
    Summable (fun p : ι × κ ↦ ‖inner ℝ (f p.1) (g p.2)‖) := by
  have hb : Summable (fun p : ι × κ ↦ ‖f p.1‖ * ‖g p.2‖) := by
    apply (summable_prod_of_nonneg (f := fun p : ι × κ ↦ ‖f p.1‖ * ‖g p.2‖)
      (fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨?_, ?_⟩
    · intro i
      change Summable (fun j ↦ ‖f i‖ * ‖g j‖)
      exact hg.mul_left ‖f i‖
    · change Summable (fun i ↦ ∑' j, ‖f i‖ * ‖g j‖)
      simp_rw [tsum_mul_left]
      exact hf.mul_right _
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_inner_le_norm (f p.1) (g p.2)) hb

/-- Actual double pairing is obtained by continuous linear transport of each
unconditional Hilbert sum; the displayed scalar series is absolutely convergent. -/
theorem inner_tsum_tsum (f : ι → E) (g : κ → E)
    (hf : Summable (fun i ↦ ‖f i‖)) (hg : Summable (fun j ↦ ‖g j‖)) :
    inner ℝ (∑' i, f i) (∑' j, g j) =
      ∑' p : ι × κ, inner ℝ (f p.1) (g p.2) := by
  rw [(summable_norm_inner f g hf hg).of_norm.tsum_prod]
  have hright := (innerSL ℝ (∑' i, f i)).map_tsum hg.of_norm
  change inner ℝ (∑' i, f i) (∑' j, g j) =
    ∑' j, inner ℝ (∑' i, f i) (g j) at hright
  rw [hright]
  have hleft (j : κ) : inner ℝ (∑' i, f i) (g j) = ∑' i, inner ℝ (f i) (g j) := by
    exact (innerSLFlip ℝ (g j)).map_tsum hf.of_norm
  simp_rw [hleft]
  exact (summable_norm_inner f g hf hg).of_norm.tsum_comm

end PAM.HilbertSeriesPairing
