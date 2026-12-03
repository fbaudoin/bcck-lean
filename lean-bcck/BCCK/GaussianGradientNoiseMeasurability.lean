module
public import BCCK.WickDiagonalDensity
public import BCCK.WienerVectorNoise

/-! # The actual closed original gradient takes values in original vector noise

Actual diagonal components are original vector noise rows. Their proved dense
symmetric spans and the genuine closed-gradient series extend this fact to
every original closed-domain scalar, without ambient-noise completeness.
-/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped TensorProduct Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianGradientNoiseMeasurability
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

omit [P.IsComplete] in
/-- Original-noise-measurable temporal-vector L² is an actual closed ambient subspace. -/
theorem isClosed_space : IsClosed (WienerVectorNoise.Space D : Set (Lp T 2 P)) :=
  isClosed_aestronglyMeasurable (GivenNoiseSigma.sourceSigma_le D)

/-- Each actual diagonal gradient component is a genuine original vector-noise row. -/
theorem grade_diagonal_mem (n : ℕ) (h : T) :
    gradeGradient D basis n (PAM.WienerDiagonalTensor.diagonal T n h) ∈
      WienerVectorNoise.Space D := by
  cases n with
  | zero => exact (WienerVectorNoise.Space D).zero_mem
  | succ n =>
    change WienerChaosGradient.component D basis n
      (PAM.WienerDiagonalTensor.diagonal T (n + 1) h) ∈ _
    rw [WienerChaosGradient.component_diagonal, MultipleWienerIntegral.integral_symmetric]
    apply (WienerVectorNoise.Space D).smul_mem
    have hr := WienerVectorNoise.field_mem D basis n
      ((h ⊗ₜ[ℝ] PAM.WienerDiagonalTensor.diagonal T n h :
        T ⊗[ℝ] HilbertWienerTransport.Kernel H n) : WienerDivergenceRows.Rows (H := H) n)
    rw [WienerDivergenceRows.field_tmul] at hr
    exact hr

/-- Every completed original symmetric gradient grade is source-noise measurable. -/
theorem grade_mem (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    gradeGradient D basis n f ∈ WienerVectorNoise.Space D := by
  let M := (WienerVectorNoise.Space D).comap (gradeGradient D basis n).toLinearMap
  have hM : IsClosed (M : Set (HilbertWienerTransport.Kernel H n)) :=
    (isClosed_space D).preimage (gradeGradient D basis n).continuous
  have hs : Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal T n)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact grade_diagonal_mem D basis n h
  have htop : (⊤ : Submodule ℝ (HilbertWienerTransport.Kernel H n)) ≤ M := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp
      (WickDiagonalDensity.diagonal_span_dense D basis n)]
    exact Submodule.topologicalClosure_minimal _ hs hM
  exact htop (Submodule.mem_top)

/-- The actual CLOSED original gradient has no unrelated ambient-noise component. -/
theorem closedGradient_mem (F : (GaussianDivergence.closedGradient D basis).domain) :
    GaussianDivergence.closedGradient D basis F ∈ WienerVectorNoise.Space D := by
  change (derivative D basis).closure F ∈ _
  rw [GaussianGradientDomain.closure_eq_tsum]
  have hw := (GaussianGradientDomain.mem_domain_iff D basis F).mp F.property
  apply (isClosed_space D).mem_of_tendsto
    (GaussianGradientDomain.summable_gradient D basis
      (fun n ↦ GaussianChaosCoefficients.coefficient D basis n F) hw).hasSum
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro n hn
  exact grade_mem D basis n _

end BCCK.GaussianGradientNoiseMeasurability
