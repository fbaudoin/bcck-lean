module
public import BCCK.VectorChaosProjection
public import BCCK.ScalarChaosProjection
public import BCCK.WienerDivergenceDomain
/-! # Actual divergence shifts the original homogeneous chaos grade

Every genuine homogeneous vector projection belongs to the actual original
adjoint domain, with its original completed-row creation value. Genuine full
coefficient and energy identities then show that scalar grade n+1 of an actual
divergence is the divergence of vector grade n; grade zero vanishes. No
projected predictability, assumed representation or heat recursion is used.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct DirectSum Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChaosDivergenceProjection
open FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "δ" => GaussianDivergence.divergence D basis
local notation "Q" => VectorChaosProjection.projection D basis
local notation "C" => WienerVectorCoefficients.coefficient D basis
local notation "c" => GaussianChaosCoefficients.coefficient D basis
local notation "𝓣" => TemporalNoise.Space H
local instance sourceSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- EVERY original homogeneous vector component belongs to the genuine adjoint domain. -/
theorem projection_mem_domain (n : ℕ) (F : WienerVectorNoise.Space D) :
    (Q n F).val ∈ (δ).domain := by
  rw [VectorChaosProjection.projection_val]
  exact (WienerDivergenceRows.divergence_field D basis n (C F n)).choose

/-- Its actual original divergence is the SAME completed-row creation value. -/
theorem divergence_projection (n : ℕ) (F : WienerVectorNoise.Space D) :
    δ ⟨(Q n F).val, projection_mem_domain D basis n F⟩ = output D basis n (C F n) := by
  have hg : ((Q n F).val, output D basis n (C F n)) ∈ (δ).graph := by
    rw [VectorChaosProjection.projection_val]
    exact WienerDivergenceRows.mem_graph D basis n (C F n)
  exact (δ).mem_graph_snd_inj ((δ).mem_graph ⟨_, projection_mem_domain D basis n F⟩) hg rfl

/-- Actual original divergence membership forces the precise next scalar creation coefficient. -/
theorem coefficient_divergence (F : WienerVectorNoise.Space D) (hF : F.val ∈ (δ).domain)
    (n : ℕ) :
    c (n + 1) (δ ⟨F.val,hF⟩) = HilbertSymmetrization.projection 𝓣 (n + 1)
      (tensor (H := H) n (C F n)) := by
  let v : (m : ℕ) → Rows (H := H) m := fun m ↦ C F m
  have hs := WienerVectorCoefficients.hasSum_ambient D basis F
  have hv : (∑' m, field D basis m (v m)) ∈ (δ).domain := by
    rw [hs.tsum_eq]
    exact hF
  let G : (δ).domain := ⟨∑' m, field D basis m (v m), hv⟩
  have hval : G.val = F.val := hs.tsum_eq
  have hd : δ G = δ ⟨F.val,hF⟩ := congrArg δ (Subtype.ext hval)
  have hc := WienerDivergenceDomain.coefficient_divergence D basis v
    (WienerVectorCoefficients.hasSum_energy D basis F).summable hv n
  change c (n + 1) (δ G) = _ at hc
  exact (congrArg (c (n + 1)) hd).symm.trans hc

/-- Scalar grade n+1 of the actual divergence equals divergence of the true vector grade n. -/
theorem scalar_projection_divergence (n : ℕ) (F : WienerVectorNoise.Space D)
    (hF : F.val ∈ (δ).domain) :
    ScalarChaosProjection.projection D basis (n + 1) (δ ⟨F.val,hF⟩).val =
      (δ ⟨(Q n F).val, projection_mem_domain D basis n F⟩).val := by
  have hs := ScalarChaosProjection.projection_noise D basis (n + 1) (δ ⟨F.val,hF⟩)
  have hc := congrArg (fun g : HilbertWienerTransport.Kernel H (n + 1) ↦
    (gradeIntegral D basis (n + 1) g).val) (coefficient_divergence D basis F hF n)
  have hd := congrArg Subtype.val (divergence_projection D basis n F)
  exact hs.trans (hc.trans hd.symm)

/-- The actual scalar degree-zero coefficient of EVERY original divergence vanishes. -/
theorem coefficient_zero_divergence (F : WienerVectorNoise.Space D)
    (hF : F.val ∈ (δ).domain) : c 0 (δ ⟨F.val,hF⟩) = 0 := by
  let z := δ ⟨F.val,hF⟩
  let g := c 0 z
  have h := GaussianDivergence.finite_duality D basis ⟨F.val,hF⟩
    (DirectSum.lof ℝ ℕ (fun n ↦ HilbertWienerTransport.Kernel H n) 0 g)
  rw [integral_lof, gradient, DirectSum.toModule_lof] at h
  change inner ℝ z (gradeIntegral D basis 0 g) = inner ℝ F.val (gradeGradient D basis 0 g) at h
  rw [WienerDivergenceDomain.inner_noise_grade] at h
  have hg : inner ℝ g g = 0 := by
    simpa only [Nat.factorial_zero, Nat.cast_one, one_mul, gradeGradient,
      zero_apply, inner_zero_right] using h
  exact inner_self_eq_zero.mp hg

/-- The genuine scalar-zero projection of every actual original divergence is zero. -/
theorem scalar_projection_zero_divergence (F : WienerVectorNoise.Space D)
    (hF : F.val ∈ (δ).domain) :
    ScalarChaosProjection.projection D basis 0 (δ ⟨F.val,hF⟩).val = 0 := by
  rw [ScalarChaosProjection.projection_noise]
  change (gradeIntegral D basis 0 (c 0 (δ ⟨F.val,hF⟩))).val = 0
  rw [coefficient_zero_divergence, map_zero, Submodule.coe_zero]

end BCCK.ChaosDivergenceProjection
