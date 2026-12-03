module
public import BCCK.FormCapacityQuasiZero
/-! # Quasi-continuous locality strictly outside the closed support ball

A continuous scalar multiplier preserves the exceptional covers of a genuine
quasi-continuous version. If its product represents zero a.e., that product
vanishes outside a set of actual variational capacity zero. The exterior
multiplier max(dist(x,z)-R,0) yields q.e. vanishing where dist(x,z)>R for a class
supported in the open ball. It gives no conclusion on the sphere dist(x,z)=R
and makes no canonical part-domain or process hitting assertion.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FormCapacityQuasiLocality
variable {X V : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ)

/-- A continuous multiplier annihilating a spatial class annihilates its q.c. version q.e. -/
theorem continuous_multiplier (g φ : X → ℝ) (hφ : Continuous φ)
    (hz : (fun x ↦ φ x*g x) =ᵐ[μ] 0)
    (hqc : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | φ x*g x ≠ 0} = 0 := by
  apply FormCapacityQuasiZero.capacity_nonzero_zero μ j _ hz
  intro ε hε
  obtain ⟨U,hU,hcap,hcont⟩ := hqc ε hε
  exact ⟨U,hU,hcap,hφ.continuousOn.mul hcont⟩

/-- Ball-supported classes vanish q.e. strictly outside the CLOSED ball, without a boundary rule. -/
theorem exterior_closed_ball (g : X → ℝ) (z : X) (R : ℝ)
    (hs : ∀ᵐ x ∂μ, x ∉ Metric.ball z R → g x = 0)
    (hqc : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | R < dist x z ∧ g x ≠ 0} = 0 := by
  let φ : X → ℝ := fun x ↦ max (dist x z-R) 0
  have hc : Continuous φ :=
    ((continuous_id.dist continuous_const).sub continuous_const).sup continuous_const
  have hz : (fun x ↦ φ x*g x) =ᵐ[μ] 0 := by
    filter_upwards [hs] with x hx
    by_cases hb : x ∈ Metric.ball z R
    · have hd : dist x z-R ≤ 0 := sub_nonpos.mpr (Metric.mem_ball.mp hb).le
      change max (dist x z-R) 0*g x = 0
      rw [max_eq_right hd,zero_mul]
    · rw [hx hb,mul_zero]
      rfl
  have he : {x | φ x*g x ≠ 0} = {x | R < dist x z ∧ g x ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq,φ,mul_ne_zero_iff,ne_eq,max_eq_right_iff,not_le,sub_pos]
  rw [← he]
  exact continuous_multiplier μ j g φ hc hz hqc
end BCCK.FormCapacityQuasiLocality
