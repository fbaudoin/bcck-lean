module
public import BCCK.ScalarChaosProjection
public import BCCK.WienerVectorExpansionUniqueness
/-! # Actual original homogeneous vector-chaos projections

The genuine original coefficient maps and homogeneous field realizations define
bounded projections on original noise-valued temporal L². Exact factorial
energy proves contractivity. Original scalar series and completed tensor
density identify their literal action on the scalar sample factor, with no
supplied representation, ambient-noise completeness or predictability premise.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.VectorChaosProjection
open FiniteWienerPolynomials WienerDivergenceRows
/-- Actual tensor completion density identifies continuous linear maps from their pure rows. -/
theorem eq_of_tensor_rows {A B E F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : Completion (A ⊗[ℝ] B) ≃ₗᵢ[ℝ] E) (L R : E →L[ℝ] F)
    (hpure : ∀ a b, L (J ((a ⊗ₜ[ℝ] b : A ⊗[ℝ] B) : Completion (A ⊗[ℝ] B))) =
      R (J ((a ⊗ₜ[ℝ] b : A ⊗[ℝ] B) : Completion (A ⊗[ℝ] B)))) (x : E) : L x = R x := by
  obtain ⟨c,rfl⟩ := J.surjective x
  refine Completion.induction_on c
    (isClosed_eq (L.continuous.comp J.continuous) (R.continuous.comp J.continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact hpure a b
  | add u v hu hv => simp only [Completion.coe_add, map_add, hu, hv]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "𝓣" => TemporalNoise.Space H
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

local instance noiseTensorBounded : IsBoundedSMul ℝ (𝓣 ⊗[ℝ] NoiseL2 D) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := 𝓣 ⊗[ℝ] NoiseL2 D)

/-- The actual original homogeneous field of the genuine nth vector coefficient. -/
def projection (n : ℕ) : WienerVectorNoise.Space D →L[ℝ] WienerVectorNoise.Space D :=
  (WienerVectorNoise.field D basis n).comp
    (WienerVectorExpansionUniqueness.coefficientL D basis n)

/-- Exact original factorial row energy makes every homogeneous vector projection contractive. -/
theorem norm_projection_le (n : ℕ) (F : WienerVectorNoise.Space D) :
    ‖projection D basis n F‖ ≤ ‖F‖ := by
  have he := WienerVectorCoefficients.hasSum_energy D basis F
  have hn := he.summable.le_tsum n (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [he.tsum_eq] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WienerVectorNoise.field D basis n
    (WienerVectorExpansionUniqueness.coefficientL D basis n F)‖ ^ 2 ≤ ‖F‖ ^ 2
  rw [WienerVectorExpansionUniqueness.coefficientL_apply, WienerVectorNoise.norm_field_sq]
  exact hn

/-- Every genuine completed original row of the same grade is retained exactly. -/
theorem projection_field (n : ℕ) (c : Rows (H := H) n) :
    projection D basis n (WienerVectorNoise.field D basis n c) =
      WienerVectorNoise.field D basis n c := by
  change WienerVectorNoise.field D basis n
    (WienerVectorExpansionUniqueness.coefficientL D basis n
      (WienerVectorNoise.field D basis n c)) = _
  rw [WienerVectorExpansionUniqueness.coefficient_field_same]

/-- Every different original homogeneous row grade is annihilated. -/
theorem projection_field_ne (n m : ℕ) (hnm : n ≠ m) (c : Rows (H := H) m) :
    projection D basis n (WienerVectorNoise.field D basis m c) = 0 := by
  change WienerVectorNoise.field D basis n
    (WienerVectorExpansionUniqueness.coefficientL D basis n
      (WienerVectorNoise.field D basis m c)) = _
  rw [WienerVectorExpansionUniqueness.coefficient_field_ne D basis n m hnm, map_zero]

/-- The original homogeneous vector projection is idempotent. -/
theorem projection_idem (n : ℕ) (F : WienerVectorNoise.Space D) :
    projection D basis n (projection D basis n F) = projection D basis n F :=
  projection_field D basis n (WienerVectorExpansionUniqueness.coefficientL D basis n F)

/-- Distinct original vector chaos projections have zero composition. -/
theorem projection_projection_ne (n m : ℕ) (hnm : n ≠ m) (F : WienerVectorNoise.Space D) :
    projection D basis n (projection D basis m F) = 0 :=
  projection_field_ne D basis n m hnm (WienerVectorExpansionUniqueness.coefficientL D basis m F)

/-- The SAME ambient original field is its actual unnormalized homogeneous row coefficient. -/
theorem projection_val (n : ℕ) (F : WienerVectorNoise.Space D) :
    (projection D basis n F).val = WienerDivergenceRows.field D basis n
      (WienerVectorCoefficients.coefficient D basis F n) := by
  change (WienerVectorNoise.field D basis n
    (WienerVectorExpansionUniqueness.coefficientL D basis n F)).val = _
  rw [WienerVectorExpansionUniqueness.coefficientL_apply, WienerVectorNoise.coe_field]

/-- Actual tensor insertion of a scalar-noise class beside an original temporal vector. -/
def row (h : 𝓣) : NoiseL2 D →L[ℝ] WienerVectorNoise.Space D :=
  (WienerVectorNoise.realization D).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Completion.toComplL : (𝓣 ⊗[ℝ] NoiseL2 D) →L[ℝ]
      Completion (𝓣 ⊗[ℝ] NoiseL2 D)).comp (TensorProduct.mkL ℝ 𝓣 (NoiseL2 D) h))

/-- Pure original vector/scalar noise rows retain their actual homogeneous tensor field. -/
theorem row_grade (h : 𝓣) (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    row D h (gradeIntegral D basis n f) =
      WienerVectorNoise.field D basis n
        ((h ⊗ₜ[ℝ] f : 𝓣 ⊗[ℝ] HilbertWienerTransport.Kernel H n) : Rows (H := H) n) := by
  exact (WienerVectorNoise.field_tmul D basis n h f).symm

omit [P.IsComplete] in
/-- The source-noise tensor row retains its original ambient scalar-times-vector class. -/
theorem row_ambient (h : 𝓣) (F : NoiseL2 D) :
    (row D h F).val = PAM.ScalarTensorLp.row P h F.val :=
  NoiseVectorTensor.ambient_tmul (GivenNoiseSigma.sourceSigma D) P
    (GivenNoiseSigma.sourceSigma_le D) h F

/-- Actual vector extraction is scalar chaos extraction on EVERY original pure noise row. -/
theorem projection_row (n : ℕ) (h : 𝓣) (F : NoiseL2 D) :
    projection D basis n (row D h F) = row D h (ScalarChaosProjection.noiseGrade D basis n F) := by
  have hs := (projection D basis n).hasSum
    ((row D h).hasSum (GaussianGradientDomain.hasSum_noise D basis F))
  change HasSum (fun m ↦ projection D basis n (row D h
    (gradeIntegral D basis m (GaussianChaosCoefficients.coefficient D basis m F))))
    (projection D basis n (row D h F)) at hs
  have ht : (∑' m, projection D basis n (row D h
      (gradeIntegral D basis m (GaussianChaosCoefficients.coefficient D basis m F)))) =
      row D h (gradeIntegral D basis n (GaussianChaosCoefficients.coefficient D basis n F)) := by
    rw [tsum_eq_single n]
    · rw [row_grade, projection_field, ← row_grade]
    · intro m hmn
      rw [row_grade, projection_field_ne D basis n m hmn.symm]
  exact hs.tsum_eq.symm.trans ht

/-- The original homogeneous vector projection has operator norm at most one. -/
theorem norm_projection (n : ℕ) : ‖projection D basis n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun F ↦ by simpa only [one_mul] using norm_projection_le D basis n F)

/-- All actual homogeneous vector projections genuinely sum to the original source-noise field. -/
theorem hasSum_projection (F : WienerVectorNoise.Space D) :
    HasSum (fun n ↦ projection D basis n F) F := by
  have h := WienerVectorCoefficients.hasSum_field D basis F
  simpa only [projection, ContinuousLinearMap.comp_apply,
    WienerVectorExpansionUniqueness.coefficientL_apply] using h

/-- Different actual homogeneous projected vector fields are orthogonal. -/
theorem inner_projection_of_ne (n m : ℕ) (hnm : n ≠ m)
    (F G : WienerVectorNoise.Space D) :
    inner ℝ (projection D basis n F) (projection D basis m G) = 0 :=
  WienerVectorNoise.inner_field_of_ne D basis n m hnm _ _

/-- Tensor density proves the actual scalar-factor action on EVERY source-noise vector. -/
theorem projection_realization (n : ℕ) (c : Completion (𝓣 ⊗[ℝ] NoiseL2 D)) :
    projection D basis n (WienerVectorNoise.realization D c) =
      WienerVectorNoise.realization D
        ((TensorProduct.mapL (ContinuousLinearMap.id ℝ 𝓣)
          (ScalarChaosProjection.noiseGrade D basis n)).completion c) := by
  refine Completion.induction_on c
    (isClosed_eq
      ((projection D basis n).continuous.comp (WienerVectorNoise.realization D).continuous)
      ((WienerVectorNoise.realization D).continuous.comp
        (TensorProduct.mapL (ContinuousLinearMap.id ℝ 𝓣)
          (ScalarChaosProjection.noiseGrade D basis n)).completion.continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h F =>
    change projection D basis n (row D h F) = _
    rw [projection_row, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
      ContinuousLinearMap.id_apply]
    rfl
  | add x y hx hy => simp only [Completion.coe_add, map_add, hx, hy]

end BCCK.VectorChaosProjection
