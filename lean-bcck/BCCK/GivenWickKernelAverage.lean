module

public import BCCK.GivenWickSeries
public import BCCK.ScalarChaosProjection

/-! # Actual original symmetric kernels of bounded Wick path averages -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.GivenWickKernelAverage

variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Pₙ" => ScalarChaosProjection.projection D basis
local notation "S" => FiniteWienerPolynomials.NoiseL2 D

theorem projection_value (v : T) (n : ℕ) : Pₙ n (W v) = GivenWickSeries.term D basis v n := by
  have hs := (Pₙ n).hasSum (GivenWickSeries.hasSum_term D basis v)
  have he (m : ℕ) : Pₙ n (GivenWickSeries.term D basis v m) =
      if m = n then GivenWickSeries.term D basis v n else 0 := by
    by_cases h : m = n
    · subst m
      simp only [ite_true, GivenWickSeries.term, map_smul, ScalarChaosProjection.projection_grade]
    · simp only [ite_eq_right h, GivenWickSeries.term, map_smul,
        ScalarChaosProjection.projection_grade_ne D basis n m (Ne.symm h), smul_zero]
  have hs' : HasSum (fun m : ℕ ↦ if m = n then GivenWickSeries.term D basis v n else 0)
      (Pₙ n (W v)) := by
    change HasSum (fun m ↦ Pₙ n (GivenWickSeries.term D basis v m)) _ at hs
    simpa only [he] using hs
  exact hs'.unique (hasSum_ite_eq n (GivenWickSeries.term D basis v n))

include basis in
theorem value_mem_noise (v : T) : W v ∈ S := by
  have hc : IsClosed (S : Set (Lp ℝ 2 P)) :=
    isClosed_aestronglyMeasurable (GivenNoiseSigma.sourceSigma_le D)
  apply hc.mem_of_tendsto (GivenWickSeries.hasSum_term D basis v)
  apply Eventually.of_forall
  intro s
  apply (S).sum_mem
  intro n _
  exact (S).smul_mem _
    (FiniteWienerPolynomials.gradeIntegral D basis n (PAM.WienerDiagonalTensor.diagonal T n v)).property

def weighted (directions : A → TemporalNoise.Space H) (f : A → ℝ)
    (n : ℕ) (a : A) : HilbertWienerTransport.Kernel H n :=
  (f a * (n.factorial : ℝ)⁻¹) •
    PAM.WienerDiagonalTensor.diagonal (TemporalNoise.Space H) n (directions a)

def kernel (ν : Measure A) (directions : A → TemporalNoise.Space H) (f : A → ℝ)
    (n : ℕ) : HilbertWienerTransport.Kernel H n :=
  ∫ a, weighted directions f n a ∂ν

variable (ν : Measure A) [IsFiniteMeasure ν]
  (directions : A → TemporalNoise.Space H) (f : A → ℝ)

omit [CompleteSpace H] in
theorem integrable_kernel (hv : StronglyMeasurable directions) (R : ℝ)
    (hR : ∀ a, ‖directions a‖ ≤ R) (hf : MemLp f ∞ ν) (n : ℕ) : Integrable (weighted directions f n) ν := by
  have hm : AEStronglyMeasurable (weighted directions f n) ν :=
    (hf.aestronglyMeasurable.mul aestronglyMeasurable_const).smul
      (((PAM.WienerDiagonalTensor.continuous_diagonal T n).comp_stronglyMeasurable
        hv).aestronglyMeasurable)
  refine (integrable_const (lpNorm f ∞ ν * (n.factorial : ℝ)⁻¹ * R ^ n)).mono' hm ?_
  filter_upwards [ae_le_lpNorm_exponent_top hf] with a ha
  have hfact : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
  simp only [weighted, norm_smul, norm_mul, Real.norm_eq_abs ((n.factorial : ℝ)⁻¹),
    abs_of_nonneg hfact, PAM.WienerDiagonalTensor.norm_diagonal]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right ha hfact
  · exact pow_le_pow_left₀ (norm_nonneg _) (hR a) n
  · exact pow_nonneg (norm_nonneg _) _
  · exact mul_nonneg lpNorm_nonneg hfact

theorem projection_average (hv : StronglyMeasurable directions) (R : ℝ)
    (hR : ∀ a, ‖directions a‖ ≤ R) (hf : MemLp f ∞ ν) (n : ℕ) :
    Pₙ n (GivenWickAverage.average D ν directions f) = I n (kernel ν directions f n) := by
  change Pₙ n (∫ a, f a • W (directions a) ∂ν) = I n (∫ a, weighted directions f n a ∂ν)
  rw [← (Pₙ n).integral_comp_comm (GivenWickAverage.integrable_weighted D ν directions f hv R hR hf),
    ← (I n).integral_comp_comm (integrable_kernel ν directions f hv R hR hf n)]
  apply integral_congr_ae
  filter_upwards with a
  rw [weighted, map_smul, projection_value D basis, GivenWickSeries.term, map_smul, smul_smul]

include basis in
theorem average_mem_noise (hv : StronglyMeasurable directions) (R : ℝ)
    (hR : ∀ a, ‖directions a‖ ≤ R) (hf : MemLp f ∞ ν) :
    GivenWickAverage.average D ν directions f ∈ S := by
  let Q : Lp ℝ 2 P →L[ℝ] S := ScalarChaosProjection.noiseProjection D
  let J : S →L[ℝ] Lp ℝ 2 P := (S).subtypeL
  let g : A → Lp ℝ 2 P := fun a ↦ f a • W (directions a)
  have hi := GivenWickAverage.integrable_weighted D ν directions f hv R hR hf
  have he : J (Q (∫ a, g a ∂ν)) = ∫ a, g a ∂ν := by
    change (J.comp Q) (∫ a, g a ∂ν) = _
    rw [← (J.comp Q).integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with a
    have hmem : g a ∈ S := (S).smul_mem _ (value_mem_noise D basis (directions a))
    have hfix := ScalarChaosProjection.noiseProjection_noise D (⟨g a, hmem⟩ : S)
    exact congrArg J hfix
  rw [GivenWickAverage.average, ← he]
  exact (Q (∫ a, g a ∂ν)).property

theorem hasSum_average (hv : StronglyMeasurable directions) (R : ℝ)
    (hR : ∀ a, ‖directions a‖ ≤ R) (hf : MemLp f ∞ ν) :
    HasSum (fun n ↦ I n (kernel ν directions f n)) (GivenWickAverage.average D ν directions f) := by
  have hs := ScalarChaosProjection.hasSum_projection_noise D basis
    ⟨GivenWickAverage.average D ν directions f, average_mem_noise D basis ν directions f hv R hR hf⟩
  change HasSum (fun n ↦ Pₙ n (GivenWickAverage.average D ν directions f)) _ at hs
  simpa only [projection_average D basis ν directions f hv R hR hf] using hs

end BCCK.GivenWickKernelAverage
