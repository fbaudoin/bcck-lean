module
public import BCCK.StrongContractionLimit

/-! # Genuine semigroup and contraction identities of the strong-limit evolution -/

@[expose] public section
open Filter Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.StrongContractionLimit.Approximation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (A : Approximation H)

theorem operator_norm_apply (t : ℝ≥0) (f : H) : ‖A.operator t f‖ ≤ ‖f‖ :=
  A.limit_norm_le t f

/-- Strong convergence of both factors preserves composition because all stages contract. -/
theorem operator_add (t s : ℝ≥0) :
    (A.operator t).comp (A.operator s) = A.operator (t+s) := by
  ext f
  change A.operator t (A.operator s f) = A.operator (t+s) f
  have hstage (n : ℕ) : A.stages n (t+s) f = A.stages n t (A.stages n s f) := by
    simp only [stages,NNReal.coe_add,ContractiveOperatorExponential.evolution_add,mul_apply_eq_comp]
  have hcomp : Tendsto (fun n ↦ A.stages n t (A.stages n s f)) atTop
      (𝓝 (A.operator t (A.operator s f))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (A.tendsto_limit s f) (ε/2) (half_pos hε)
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (A.tendsto_limit t (A.operator s f)) (ε/2) (half_pos hε)
    refine ⟨max N M,fun n hn ↦ ?_⟩
    have hl := (A.stages_dist n t (A.stages n s f) (A.operator s f)).trans_lt
      (hN n ((le_max_left N M).trans hn))
    have hr := hM n ((le_max_right N M).trans hn)
    have hd := dist_triangle (A.stages n t (A.stages n s f))
      (A.stages n t (A.operator s f)) (A.operator t (A.operator s f))
    change dist (A.stages n t (A.operator s f)) (A.operator t (A.operator s f)) < ε/2 at hr
    linarith
  exact tendsto_nhds_unique hcomp (by simpa only [hstage,operator_apply] using A.tendsto_limit (t+s) f)

end BCCK.StrongContractionLimit.Approximation
