module
public import BCCK.WienerVectorNoise
public import PAM.WienerDamping
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Actual complete homogeneous decomposition of original vector noise L²

Original scalar Wiener completeness and genuine scalar/vector tensor realization
prove totality of actual normalized homogeneous rows. The resulting Hilbert sum
retains the original noise sub-sigma algebra, without Hilbert separability or
ambient-noise completeness assumptions.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerVectorCompleteness
open FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

local instance noiseTensorBounded : IsBoundedSMul ℝ (T ⊗[ℝ] NoiseL2 D) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := T ⊗[ℝ] NoiseL2 D)

/-- Original scalar normalization reuses the actual proved PAM isometry and source transport. -/
def scalar (n : ℕ) : HilbertWienerTransport.Kernel H n →ₗᵢ[ℝ] NoiseL2 D where
  toLinearMap := (Real.sqrt (n.factorial : ℝ))⁻¹ • (gradeIntegral D basis n).toLinearMap
  norm_map' f := by
    exact ((PAM.WienerDamping.normalized G N n).comp
      (HilbertWienerTransport.kernelEquivalence D basis n).toLinearIsometry).norm_map f

/-- Genuine completed vector-noise row isometry, with no supplied decomposition premise. -/
def normalized (n : ℕ) : Rows (H := H) n →ₗᵢ[ℝ] WienerVectorNoise.Space D :=
  (WienerVectorNoise.realization D).toLinearIsometry.comp
    (PAM.CompletedTensorMap.map LinearIsometry.id (scalar D basis n))

/-- Pure normalized rows retain exactly the original inverse-sqrt-factorial field. -/
theorem normalized_tmul (n : ℕ) (h : T) (g : HilbertWienerTransport.Kernel H n) :
    normalized D basis n ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] HilbertWienerTransport.Kernel H n) :
      Rows (H := H) n) = (Real.sqrt (n.factorial : ℝ))⁻¹ •
        WienerVectorNoise.field D basis n ((h ⊗ₜ[ℝ] g :
          T ⊗[ℝ] HilbertWienerTransport.Kernel H n) : Rows (H := H) n) := by
  change WienerVectorNoise.realization D (PAM.CompletedTensorMap.map
    LinearIsometry.id (scalar D basis n) _) = _
  rw [PAM.CompletedTensorMap.map_tmul, WienerVectorNoise.field_tmul]
  change WienerVectorNoise.realization D
    ((h ⊗ₜ[ℝ] ((Real.sqrt (n.factorial : ℝ))⁻¹ • gradeIntegral D basis n g) :
      T ⊗[ℝ] NoiseL2 D) : Completion (T ⊗[ℝ] NoiseL2 D)) = _
  rw [TensorProduct.tmul_smul, Completion.coe_smul, map_smul]

/-- Every completed normalized row is its actual original field divided by sqrt(n!). -/
theorem normalized_eq (n : ℕ) (c : Rows (H := H) n) :
    normalized D basis n c = (Real.sqrt (n.factorial : ℝ))⁻¹ •
      WienerVectorNoise.field D basis n c := by
  refine Completion.induction_on c
    (isClosed_eq (normalized D basis n).continuous
      (show Continuous (fun a : Rows (H := H) n ↦
        (Real.sqrt (n.factorial : ℝ))⁻¹ • WienerVectorNoise.field D basis n a) from
      ((Real.sqrt (n.factorial : ℝ))⁻¹ • WienerVectorNoise.field D basis n).continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g => exact normalized_tmul D basis n h g
  | add x y hx hy => simp only [Completion.coe_add, map_add, hx, hy, smul_add]

/-- Closed supremum of the actual original normalized homogeneous field images. -/
def span : Submodule ℝ (WienerVectorNoise.Space D) :=
  (⨆ n, (normalized D basis n).toLinearMap.range).topologicalClosure

/-- The actual original homogeneous closed span is closed by construction. -/
theorem isClosed_span : IsClosed (span D basis : Set (WienerVectorNoise.Space D)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every unnormalized actual completed homogeneous row lies in the proved closed span. -/
theorem field_mem_span (n : ℕ) (c : Rows (H := H) n) :
    WienerVectorNoise.field D basis n c ∈ span D basis := by
  apply Submodule.le_topologicalClosure
  apply Submodule.mem_iSup_of_mem n
  refine ⟨Real.sqrt (n.factorial : ℝ) • c, ?_⟩
  change normalized D basis n _ = _
  rw [normalized_eq, map_smul, smul_smul]
  rw [inv_mul_cancel₀ (PAM.WienerDamping.sqrt_factorial_pos n).ne', one_smul]

/-- Actual scalar Wiener summation puts every original pure vector/scalar row in the span. -/
theorem pure_mem_span (h : T) (F : NoiseL2 D) :
    WienerVectorNoise.realization D
      ((h ⊗ₜ[ℝ] F : T ⊗[ℝ] NoiseL2 D) : Completion (T ⊗[ℝ] NoiseL2 D)) ∈
        span D basis := by
  let J : NoiseL2 D →L[ℝ] WienerVectorNoise.Space D :=
    (WienerVectorNoise.realization D).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Completion.toComplL : (T ⊗[ℝ] NoiseL2 D) →L[ℝ]
        Completion (T ⊗[ℝ] NoiseL2 D)).comp (TensorProduct.mkL ℝ T (NoiseL2 D) h))
  have hs := J.hasSum (GaussianGradientDomain.hasSum_noise D basis F)
  change J F ∈ span D basis
  apply (isClosed_span D basis).mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro n hn
  change WienerVectorNoise.realization D
    ((h ⊗ₜ[ℝ] gradeIntegral D basis n (GaussianChaosCoefficients.coefficient D basis n F) :
      T ⊗[ℝ] NoiseL2 D) : Completion (T ⊗[ℝ] NoiseL2 D)) ∈ _
  rw [← WienerVectorNoise.field_tmul]
  exact field_mem_span D basis n _

/-- Scalar/vector noise tensor surjectivity proves totality in the ORIGINAL vector noise space. -/
theorem span_eq_top : span D basis = ⊤ := by
  apply top_unique
  intro F _
  obtain ⟨c, rfl⟩ := (WienerVectorNoise.realization D).surjective F
  refine Completion.induction_on c
    ((isClosed_span D basis).preimage
      (WienerVectorNoise.realization D).continuous) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h F => exact pure_mem_span D basis h F
  | add x y hx hy =>
    simpa only [Completion.coe_add, map_add] using (span D basis).add_mem hx hy

/-- The actual normalized original completed homogeneous rows are mutually orthogonal. -/
theorem orthogonalFamily : OrthogonalFamily ℝ
    (fun n ↦ Rows (H := H) n) (normalized D basis) := by
  intro m n hmn c d
  rw [normalized_eq, normalized_eq]
  change inner ℝ ((Real.sqrt (m.factorial : ℝ))⁻¹ • (WienerVectorNoise.field D basis m c).val)
    ((Real.sqrt (n.factorial : ℝ))⁻¹ • (WienerVectorNoise.field D basis n d).val) = 0
  rw [real_inner_smul_left, real_inner_smul_right, WienerVectorNoise.coe_field,
    WienerVectorNoise.coe_field, WienerDivergenceRowEnergy.inner_field_of_ne D basis m n hmn,
    mul_zero, mul_zero]

/-- Genuine Hilbert-sum decomposition of original vector noise L², proved by actual totality. -/
theorem hilbertSum : IsHilbertSum ℝ (fun n ↦ Rows (H := H) n) (normalized D basis) :=
  IsHilbertSum.mk (orthogonalFamily D basis) (by rw [← span, span_eq_top])

/-- Actual canonical normalized coefficient equivalence on the original vector noise space. -/
def equivalence : WienerVectorNoise.Space D ≃ₗᵢ[ℝ] lp (fun n ↦ Rows (H := H) n) 2 :=
  (hilbertSum D basis).linearIsometryEquiv

/-- Every original vector noise field is its genuine unconditional homogeneous row sum. -/
theorem hasSum_normalized (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ normalized D basis n (equivalence D basis F n)) F := by
  simpa only [equivalence, LinearIsometryEquiv.symm_apply_apply] using
    (hilbertSum D basis).hasSum_linearIsometryEquiv_symm (equivalence D basis F)

/-- The actual canonical normalized coefficients have exact original vector Parseval energy. -/
theorem hasSum_energy_normalized (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ ‖equivalence D basis F n‖ ^ 2) (‖F‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (equivalence D basis F)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (equivalence D basis).norm_map] using h

end BCCK.WienerVectorCompleteness
