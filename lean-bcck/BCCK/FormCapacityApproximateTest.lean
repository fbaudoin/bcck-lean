module
public import BCCK.FormCapacity
/-! # Actual near-minimal open tests and positive finite-union capacity bounds

Strict upper bounds on the genuine open-set capacity yield actual form tests
with the required norm bound. Nonnegative genuine tests on two open sets add to
a genuine test on their union, with the squared sum-of-norms bound.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FormCapacityApproximateTest
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ)

theorem exists_test (U : Set X) (hU : IsOpen U) (δ : ℝ) (hδ : 0 < δ)
    (hc : FormCapacity.capacity μ j U < ENNReal.ofReal (δ^2)) :
    ∃ v : V, (∀ᵐ x ∂μ.restrict U, 1 ≤ (j v : X → ℝ) x) ∧ ‖v‖ < δ := by
  rw [FormCapacity.capacity_open μ j U hU] at hc
  obtain ⟨v,hv⟩ := iInf_lt_iff.mp hc
  obtain ⟨ht,hc⟩ := iInf_lt_iff.mp hv
  refine ⟨v,ht,?_⟩
  have hs : ‖v‖^2 < δ^2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hc
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hs

variable [BorelSpace X]

theorem union_bound (U W : Set X) (hU : IsOpen U) (hW : IsOpen W) (u v : V)
    (hu : ∀ᵐ x ∂μ, 0 ≤ (j u : X → ℝ) x)
    (hv : ∀ᵐ x ∂μ, 0 ≤ (j v : X → ℝ) x)
    (htu : ∀ᵐ x ∂μ.restrict U, 1 ≤ (j u : X → ℝ) x)
    (htv : ∀ᵐ x ∂μ.restrict W, 1 ≤ (j v : X → ℝ) x) :
    FormCapacity.capacity μ j (U ∪ W) ≤ ENNReal.ofReal ((‖u‖+‖v‖)^2) := by
  have hj : (j (u+v) : X → ℝ) =ᵐ[μ] fun x ↦ (j u : X → ℝ) x+(j v : X → ℝ) x := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have ht : ∀ᵐ x ∂μ.restrict (U ∪ W), 1 ≤ (j (u+v) : X → ℝ) x := by
    rw [ae_restrict_iff' (hU.union hW).measurableSet]
    have htu' := (ae_restrict_iff' hU.measurableSet).mp htu
    have htv' := (ae_restrict_iff' hW.measurableSet).mp htv
    filter_upwards [hj,hu,hv,htu',htv'] with x hx hy hz htU htW hmem
    rw [hx]
    rcases hmem with hmem | hmem
    · linarith [htU hmem]
    · linarith [htW hmem]
  exact (FormCapacity.capacity_le μ j _ (hU.union hW) (u+v) ht).trans
    (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_add_le u v)))
end BCCK.FormCapacityApproximateTest
