module
public import BCCK.WeightedBracketMoments
public import BCCK.OriginalScalarBDG
public import BCCK.SampleL2Sections
public import BCCK.RandomCovarianceEnergy

/-! # The original white bracket with an actual deterministic spatial and temporal weight -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.WeightedWhiteBracket
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p)
  (hi : ∀ s y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
local notation "ν" => GivenWhiteScalarIntegral.timeMeasure T
local notation "ρ" => (ν).prod μ
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U
local notation "A" => fun z : ℝ × X ↦ G z ^ (2 : ℕ)
local notation "B" => fun v : (ℝ × X) × Ω ↦ U ((v.1.1,v.2),v.1.2) ^ (2 : ℕ)

include hU in
/-- The actual white original weight and the sample square are jointly measurable. -/
theorem measurable_weight_square : Measurable B := by
  exact (hU.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd)).pow_const 2

include D hG hU hp hi hb in
omit [SigmaFinite μ] [P.IsComplete] in
/-- The deterministic scalar square of the coefficient is integrated once in space. -/
theorem integrable_weighted_square (hA : Integrable A ρ) :
    Integrable (fun q : (ℝ × X) × Ω ↦ A q.1 * B q) ((ρ).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hh (z : ℝ × X) := PositiveAverageMoments.section_first (P := P)
    ((measurable_weight_square U hU).comp (measurable_const.prodMk measurable_id))
    (fun ω ↦ sq_nonneg (U ((z.1,ω),z.2))) (p/2) (by linarith) M
    (by simpa only [Function.comp_apply, id_eq, WeightedBracketMoments.square_rpow] using hi z.1 z.2)
    (by simpa only [Function.comp_apply, id_eq, WeightedBracketMoments.square_rpow] using hb z.1 z.2)
  exact PositiveAverageMoments.integrable_mul (hG.pow_const 2) (fun _ ↦ sq_nonneg _) hA
    (measurable_weight_square U hU) (fun _ ↦ sq_nonneg _)
    (1+M) (fun z ↦ (hh z).1) (fun z ↦ (hh z).2)

include D hG hU hp hi hb in
omit [P.IsComplete] in
/-- Actual deterministic square integrability gives membership of the original white integrand. -/
theorem membership (hA : Integrable A ρ) : MemLp Φ 2 (((ν).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine (memLp_two_iff_integrable_sq
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU).aestronglyMeasurable).mpr ?_
  have hg := integrable_weighted_square μ D T G hG U hU p M hp hi hb hA
  have hs := (SampleL2Sections.measurePreserving_shuffle ν P μ).symm
    (SampleL2Sections.shuffle : (ℝ × X) × Ω ≃ᵐ (ℝ × Ω) × X)
  have he := hs.integrable_comp_of_integrable hg
  have hsh (q : (ℝ × Ω) × X) :
      (SampleL2Sections.shuffle : (ℝ × X) × Ω ≃ᵐ (ℝ × Ω) × X).symm q =
        ((q.1.1,q.2),q.1.2) := rfl
  have heq : (fun q : (ℝ × X) × Ω ↦ A q.1 * B q) ∘
      ⇑(SampleL2Sections.shuffle : (ℝ × X) × Ω ≃ᵐ (ℝ × Ω) × X).symm =
        (fun q ↦ (Φ q) ^ (2 : ℕ)) := by
    funext q
    rw [Function.comp_apply,hsh]
    exact (mul_pow (G (q.1.1,q.2)) (U q) 2).symm
  exact heq ▸ he

include D hG hU hp hi hb in
omit [P.IsComplete] in
/-- Genuine Fubini retains the same original white bracket in weighted-average coordinates. -/
theorem bracket_ae (hA : Integrable A ρ) :
    OriginalScalarBDG.White.bracket μ T Φ =ᵐ[P]
      (fun ω ↦ ∫ z, A z * B (z,ω) ∂ρ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hIp := (integrable_weighted_square μ D T G hG U hU p M hp hi hb hA).prod_left_ae
  filter_upwards [hIp] with ω hω
  rw [integral_prod _ hω]
  simp only [OriginalScalarBDG.White.bracket, GivenWhiteScalarIntegral.timeMeasure,
    RandomCovarianceEnergy.temporalWeighted, mul_pow]

include hU hp hi hb hG D in
omit [P.IsComplete] in
/-- The genuine original white pathwise bracket has the deterministic weighted moment bound. -/
theorem bracket_moment (hA : Integrable A ρ) :
    Integrable (fun ω ↦ OriginalScalarBDG.White.bracket μ T Φ ω ^ (p / 2)) P ∧
      (∫ ω, OriginalScalarBDG.White.bracket μ T Φ ω ^ (p / 2) ∂P) ≤
        M * (∫ z, A z ∂ρ) ^ (p / 2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := (bracket_ae μ D T G hG U hU p M hp hi hb hA).fun_comp (fun b : ℝ ↦ b^(p/2))
  have hh := PositiveAverageMoments.weighted_le (hG.pow_const (2 : ℕ)) (fun _ ↦ sq_nonneg _) hA
    (measurable_weight_square U hU) (fun _ ↦ sq_nonneg _) (p/2) (by linarith) M
    (fun z ↦ by simpa only [WeightedBracketMoments.square_rpow] using hi z.1 z.2)
    (fun z ↦ by simpa only [WeightedBracketMoments.square_rpow] using hb z.1 z.2)
  exact ⟨hh.1.congr he.symm, (integral_congr_ae he).le.trans hh.2⟩

variable (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)

include ha in
omit [SigmaFinite μ] in
/-- The actual original past is retained under each deterministic scalar multiplier. -/
theorem adapted_weighted :
    ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s,ω),y)) P := by
  exact ha.mono (fun s hs ↦ hs.mono (fun y hy ↦ hy.const_mul (G (s,y))))

local notation "I" => fun hA ↦ GivenWhiteScalarIntegral.process μ D basis T Φ
    (membership μ D T G hG U hU p M hp hi hb hA)
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU) (adapted_weighted μ D T G U ha) T

/-- The original weighted white Itô integral has the exact deterministic weight moment bound. -/
theorem integral_moment (hA : Integrable A ρ) :
    Integrable (fun ω ↦ |(I) hA ω| ^ p) P ∧
      (∫ ω, |(I) hA ω| ^ p ∂P) ≤ GivenGridBracket.constant p * M * (∫ z, A z ∂ρ) ^ (p/2) := by
  have hbr := bracket_moment μ D T G hG U hU p M hp hi hb hA
  have h := OriginalScalarBDG.White.moment_le μ D basis T Φ
    (membership μ D T G hG U hU p M hp hi hb hA)
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU) (adapted_weighted μ D T G U ha)
    p hp hbr.1
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbr.2 (GivenGridBracket.constant_pos p hp).le

/-- Taking the power 2/p gives the source squared absolute moment and exact deterministic mass. -/
theorem integral_moment_root (hA : Integrable A ρ) (hM : 0 ≤ M) :
    (∫ ω, |(I) hA ω| ^ p ∂P) ^ (2/p) ≤ GivenGridBracket.constant p ^ (2/p) *
      M ^ (2/p) * (∫ z, A z ∂ρ) :=
  WeightedBracketMoments.moment_root_le (zero_lt_two.trans_le hp)
    (GivenGridBracket.constant_pos p hp).le hM (integral_nonneg (fun _ ↦ sq_nonneg _))
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_moment μ D basis T G hG U hU p M hp hi hb ha hA).2

end BCCK.WeightedWhiteBracket
