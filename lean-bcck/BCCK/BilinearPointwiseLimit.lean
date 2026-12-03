module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Pointwise real limits of bilinear forms -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section

namespace BCCK.BilinearPointwiseLimit

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {l : Filter I} [NeBot l]

/-- A pointwise limit of real bilinear forms has the same bilinear identities. -/
def build (B : I → LinearMap.BilinForm ℝ V) (b : V → V → ℝ)
    (h : ∀ u v, Tendsto (fun i ↦ B i u v) l (𝓝 (b u v))) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ b
    (fun u v w ↦ tendsto_nhds_unique (h (u+v) w) (by
      simpa only [map_add, LinearMap.add_apply] using ((h u w).add (h v w))))
    (fun a u v ↦ tendsto_nhds_unique (h (a • u) v) (by
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using ((h u v).const_mul a)))
    (fun u v w ↦ tendsto_nhds_unique (h u (v+w)) (by
      simpa only [map_add] using ((h u v).add (h u w))))
    (fun a u v ↦ tendsto_nhds_unique (h u (a • v)) (by
      simpa only [map_smul, smul_eq_mul] using ((h u v).const_mul a)))

theorem apply_eq (B : I → LinearMap.BilinForm ℝ V) (b : V → V → ℝ)
    (h : ∀ u v, Tendsto (fun i ↦ B i u v) l (𝓝 (b u v))) (u v : V) :
    build B b h u v = b u v := rfl

end BCCK.BilinearPointwiseLimit
