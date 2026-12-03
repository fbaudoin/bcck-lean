module
public import BCCK.GaussianDivergence
public import BCCK.WickPolynomialDerivative
public import PAM.WienerWickCoefficient

/-! # Literal original Wick cylinders and their actual closed gradient

The original given W polynomial is identified with its genuine diagonal
Wiener integral. The actual closed derivative then agrees with ordinary
scalar polynomial differentiation times its original Hilbert direction.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped DirectSum Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WickCylinderGradient
open FiniteWienerPolynomials PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "K" => PAM.OrderedWienerFirst.Domain HilbertNoisePresentation.unitMass D.indexedNoise
local notation "G" => (HilbertNoisePresentation.unitMass : PAM.LocallyFiniteGraph.WeightedGraph H)
local notation "E" => GivenHilbertWienerFirst.temporalEquivalence D basis
local notation "diag" => PAM.WienerDiagonalTensor.diagonal T

/-- The original normalized diagonal source tensor, including degree zero. -/
def kernel (n : ℕ) (h : T) : HilbertWienerTransport.Kernel H n :=
  (n.factorial : ℝ)⁻¹ • diag n h

/-- The actual normalized Wick class in original all-W scalar L². -/
def value (n : ℕ) (h : T) : NoiseL2 D := gradeIntegral D basis n (kernel n h)

omit [P.IsComplete] in
/-- Original temporal tensor transport retains every literal diagonal tensor. -/
theorem diagonal_transport (n : ℕ) (h : T) :
    HilbertWienerTransport.kernelEquivalence D basis n (diag n h) =
      PAM.WienerDiagonalTensor.diagonal K n ((E).symm h) := by
  have he := HilbertTensorTransport.symmetricEquivalence_sym (E).symm (fun _ : Fin n ↦ h)
  exact he

/-- The original normalized class is the actual existing Wick/exponential coefficient. -/
theorem value_eq_term (n : ℕ) (h : T) :
    (value D basis n h).val = PAM.WienerExponentialSeries.term G D.indexedNoise ((E).symm h) n := by
  change HilbertWienerTransport.integral D basis n ((n.factorial : ℝ)⁻¹ • diag n h) = _
  rw [map_smul]
  change (n.factorial : ℝ)⁻¹ • PAM.OrderedWienerFull.integral G D.indexedNoise n
    (HilbertWienerTransport.kernelEquivalence D basis n (diag n h)) = _
  rw [diagonal_transport]
  rfl

/-- EVERY actual Wick cylinder is its literal polynomial of ORIGINAL raw given W, almost surely. -/
theorem value_ae (n : ℕ) (h : T) : (value D basis n h).val =ᵐ[P]
    (fun ω ↦ PAM.WickPolynomial.coefficient (D.W h ω) (‖h‖ ^ 2) n) := by
  rw [value_eq_term]
  have he := PAM.WienerWickCoefficient.integral_ae_polynomial G D.indexedNoise ((E).symm h) n
  have hfirst := GivenHilbertWienerFirst.integral_symm_eq D basis h
  change PAM.WienerExponentialSeries.term G D.indexedNoise ((E).symm h) n =ᵐ[P]
    (fun ω ↦ PAM.WickPolynomial.coefficient
      (PAM.OrderedWienerFirst.integral G D.indexedNoise ((E).symm h) ω)
      (‖(E).symm h‖ ^ 2) n) at he
  rw [hfirst, (E).symm.norm_map] at he
  filter_upwards [he, D.noise_ae h] with ω hp hw
  change D.isometry h ω = D.W h ω at hw
  rw [hw] at hp
  exact hp

/-- Every original finite Wick cylinder genuinely belongs to the proved closed-gradient domain. -/
theorem mem_domain (n : ℕ) (h : T) :
    value D basis n h ∈ (GaussianDivergence.closedGradient D basis).domain := by
  unfold value
  rw [← integral_lof]
  exact GaussianDivergence.integral_mem_domain D basis _

/-- The literal scalar Wick constant has actual closed gradient zero. -/
theorem gradient_value_zero (h : T) :
    GaussianDivergence.closedGradient D basis ⟨value D basis 0 h, mem_domain D basis _ h⟩ = 0 := by
  let a := DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) 0 (kernel 0 h)
  have hv : integral D basis a = value D basis 0 h := integral_lof D basis _ _
  have hg : gradient D basis a = 0 := by
    rw [gradient, DirectSum.toModule_lof]
    rfl
  have hp : (integral D basis a, gradient D basis a) ∈
      (GaussianDivergence.closedGradient D basis).graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨⟨integral D basis a,
      GaussianDivergence.integral_mem_domain D basis a⟩, rfl,
        GaussianDivergence.closedGradient_integral D basis a⟩
  rw [hv, hg] at hp
  exact (GaussianDivergence.closedGradient D basis).mem_graph_snd_inj
    ((GaussianDivergence.closedGradient D basis).mem_graph
      ⟨value D basis 0 h, mem_domain D basis _ h⟩) hp rfl

/-- The positive-degree gradient is the original row of its preceding normalized Wick class. -/
theorem gradient_value (n : ℕ) (h : T) :
    GaussianDivergence.closedGradient D basis ⟨value D basis (n + 1) h, mem_domain D basis _ h⟩ =
      PAM.ScalarTensorLp.row P h (value D basis n h).val := by
  let a := DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) (n + 1)
    (kernel (n + 1) h)
  have hv : integral D basis a = value D basis (n + 1) h := integral_lof D basis _ _
  have hg : gradient D basis a = ((n + 1).factorial : ℝ)⁻¹ •
      WienerChaosGradient.component D basis n (diag (n + 1) h) := by
    rw [gradient, DirectSum.toModule_lof]
    change WienerChaosGradient.component D basis n (((n + 1).factorial : ℝ)⁻¹ • diag (n + 1) h) = _
    rw [map_smul]
  have hp : (integral D basis a, gradient D basis a) ∈
      (GaussianDivergence.closedGradient D basis).graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨⟨integral D basis a,
      GaussianDivergence.integral_mem_domain D basis a⟩, rfl,
        GaussianDivergence.closedGradient_integral D basis a⟩
  rw [hv, hg] at hp
  have he := (GaussianDivergence.closedGradient D basis).mem_graph_snd_inj
    ((GaussianDivergence.closedGradient D basis).mem_graph
      ⟨value D basis (n + 1) h, mem_domain D basis _ h⟩) hp rfl
  rw [he, WienerChaosGradient.component_diagonal, MultipleWienerIntegral.integral_symmetric]
  change ((n + 1).factorial : ℝ)⁻¹ • ((n + 1 : ℝ) • PAM.ScalarTensorLp.row P h
    (HilbertWienerTransport.integral D basis n (diag n h))) =
      PAM.ScalarTensorLp.row P h
        (HilbertWienerTransport.integral D basis n ((n.factorial : ℝ)⁻¹ • diag n h))
  rw [map_smul, map_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hn]

/-- The TRUE closed derivative is ordinary scalar cylinder differentiation along original h. -/
theorem gradient_value_ae (n : ℕ) (h : T) :
    GaussianDivergence.closedGradient D basis
      ⟨value D basis (n + 1) h, mem_domain D basis _ h⟩ =ᵐ[P]
      (fun ω ↦ deriv (fun x ↦ PAM.WickPolynomial.coefficient x (‖h‖ ^ 2) (n + 1))
        (D.W h ω) • h) := by
  rw [gradient_value]
  filter_upwards [PAM.ScalarTensorLp.row_ae_eq P h (value D basis n h).val,
    value_ae D basis n h] with ω hr hv
  rw [hr, hv, WickPolynomialDerivative.deriv_coefficient]

end BCCK.WickCylinderGradient
