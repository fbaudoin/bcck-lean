module
public import BCCK.WeightedBracketMoments
public import BCCK.OriginalScalarBDG
public import BCCK.ColoredDeterministicWeight

/-! # Actual colored pathwise brackets under deterministic singular covariance weights -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.WeightedColoredBracket
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p)
  (hi : ∀ s y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "ρ" => ((ν).prod (μ.prod μ))
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U
local notation "WA" => ColoredDeterministicWeight.weight (K := K) μ G

/-- The two random factors are the original, potentially correlated, spatial sections. -/
def pairAbsolute (q : (ℝ × (X × X)) × Ω) : ℝ :=
  |U ((q.1.1,q.2),q.1.2.1)| * |U ((q.1.1,q.2),q.1.2.2)|

local notation "B" => pairAbsolute U

include hU in
/-- The product of the two original absolute factors is jointly measurable. -/
theorem measurable_pairAbsolute : Measurable B :=
  (((hU.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd.fst)).norm).mul
      ((hU.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd.snd)).norm))

include hU hi hb in
omit [P.IsComplete] in
/-- Uniform original section moments control the genuine correlated product moment. -/
theorem pair_moment (z : ℝ × (X × X)) :
    Integrable (fun ω ↦ B (z,ω) ^ (p/2)) P ∧
      (∫ ω, B (z,ω) ^ (p/2) ∂P) ≤ M :=
  PositiveAverageMoments.product_abs_le p
    (fun ω ↦ U ((z.1,ω),z.2.1)) (fun ω ↦ U ((z.1,ω),z.2.2))
    (hU.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aemeasurable
    (hU.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aemeasurable
    (hi z.1 z.2.1) (hi z.1 z.2.2) M (hb z.1 z.2.1) (hb z.1 z.2.2)

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- Genuine deterministic mass and sample moments give an integrable pathwise majorant. -/
theorem majorant_integrable (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    Integrable (fun q : (ℝ × (X × X)) × Ω ↦ WA q.1 * B q) ((ρ).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hh (z : ℝ × (X × X)) := PositiveAverageMoments.section_first (P := P)
    ((measurable_pairAbsolute U hU).comp (measurable_const.prodMk measurable_id))
    (fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (p/2) (by linarith) M
    (pair_moment U hU p M hi hb z).1 (pair_moment U hU p M hi hb z).2
  exact PositiveAverageMoments.integrable_mul
    ((ColoredDeterministicWeight.measurable_extended μ hK G hG).ennreal_toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
    (ColoredDeterministicWeight.integrable_weight ν μ hK G hG hfin)
    (measurable_pairAbsolute U hU) (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (1+M) (fun z ↦ (hh z).1) (fun z ↦ (hh z).2)

/-- The signed integrand uses the actual original covariance and original sample field. -/
def signed (q : (ℝ × (X × X)) × Ω) : ℝ :=
  CovariancePairing.covarianceIntegrand μ K
    (fun y ↦ Φ ((q.1.1,q.2),y)) (fun y ↦ Φ ((q.1.1,q.2),y)) q.1.2

local notation "S" => signed (K := K) μ G U

include hK hG hU in
/-- The original signed covariance kernel is jointly measurable as a weighted real representative. -/
theorem measurable_signed : Measurable S := by
  have hm := RandomCovarianceEnergy.measurable_temporalWeighted hG hU
  exact (((hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd.fst)).mul (hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    measurable_fst.snd.snd))).mul
      (((AdmissibleTests.measurable_covariance μ hK).comp measurable_fst.snd).ennreal_toReal))

omit [SigmaFinite μ] [MeasurableSpace Ω] in
/-- The majorant is the exact absolute value of the original signed weighted integrand. -/
theorem abs_signed (q : (ℝ × (X × X)) × Ω) : |S q| = WA q.1 * B q := by
  simp only [signed, CovariancePairing.covarianceIntegrand,
    ColoredDeterministicWeight.weight, ColoredDeterministicWeight.extended,
    CovariancePairing.absoluteCovariance, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), pairAbsolute,
    RandomCovarianceEnergy.temporalWeighted, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  ring

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- The actual signed and absolute path integrands are genuinely integrable. -/
theorem signed_integrable (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    Integrable S ((ρ).prod P) :=
  (majorant_integrable μ hK D T G hG U hU p M hp hi hb hfin).mono'
    (measurable_signed μ hK G hG U hU).aestronglyMeasurable
    (Eventually.of_forall (fun q ↦ by rw [Real.norm_eq_abs, abs_signed]))

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- Genuine product Fubini identifies the actual signed pathwise covariance bracket. -/
theorem bracket_signed_ae (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    OriginalScalarBDG.Colored.bracket (K := K) μ T Φ =ᵐ[P]
      (fun ω ↦ ∫ z, S (z,ω) ∂ρ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [(signed_integrable μ hK D T G hG U hU p M hp hi hb hfin).prod_left_ae]
    with ω hω
  rw [integral_prod _ hω]
  apply integral_congr_ae
  filter_upwards [hω.prod_right_ae] with a ha
  rw [integral_prod _ ha]
  rfl

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- The genuine signed bracket is bounded by the actual full absolute covariance weight. -/
theorem bracket_le (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    ∀ᵐ ω ∂P, OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ≤
      ∫ z, WA z * B (z,ω) ∂ρ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [bracket_signed_ae μ hK D T G hG U hU p M hp hi hb hfin,
    (signed_integrable μ hK D T G hG U hU p M hp hi hb hfin).prod_left_ae,
    (majorant_integrable μ hK D T G hG U hU p M hp hi hb hfin).prod_left_ae] with ω hω hs ha
  rw [hω]
  exact integral_mono hs ha (fun z ↦ (le_abs_self (S (z,ω))).trans_eq (abs_signed μ G U (z,ω)))

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- The source moment bound derives both full admissibility and original signed-potential L². -/
theorem membership (hM : 0 ≤ M) (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    (∀ᵐ q ∂(ν).prod P, AdmissibleTests.Admissible μ K (fun y ↦ Φ (q,y))) ∧
      MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((ν).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hh (s : ℝ) (y : X) : (∫⁻ ω, ENNReal.ofReal (U ((s,ω),y) ^ 2) ∂P) ≤
      ENNReal.ofReal (1+M) := by
    have hUs : Measurable (fun ω ↦ U ((s,ω),y) ^ (2 : ℕ)) :=
      (hU.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).pow_const 2
    have hI := PositiveAverageMoments.section_first (P := P) hUs
      (fun ω ↦ sq_nonneg (U ((s,ω),y))) (p/2) (by linarith) M
      (by simpa only [WeightedBracketMoments.square_rpow] using hi s y)
      (by simpa only [WeightedBracketMoments.square_rpow] using hb s y)
    rw [← ofReal_integral_eq_lintegral_ofReal hI.1 (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hI.2
  exact RandomCovarianceEnergy.membership_temporal_weighted P μ hK ν G hG hfin U hU
    (1+M) (by linarith) (Eventually.of_forall hh)

include hK hG hU hp hi hb D in
omit [P.IsComplete] in
/-- The original signed source bracket has a genuine finite moment with exact deterministic energy. -/
theorem bracket_moment (hM : 0 ≤ M) (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    Integrable (fun ω ↦ OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ^ (p/2)) P ∧
      (∫ ω, OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ^ (p/2) ∂P) ≤
       M * (AdmissibleJointFields.energy ν μ (K := K) G).toReal ^ (p/2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let m := membership μ hK D T G hG U hU p M hp hi hb hM hfin
  have hbr := OriginalScalarBDG.Colored.bracket_ae μ hK D T Φ m.2 m.1
  have hL := bracket_le μ hK D T G hG U hU p M hp hi hb hfin
  have hQ : ∀ᵐ ω ∂P, 0 ≤ OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ∧
      OriginalScalarBDG.Colored.bracket (K := K) μ T Φ ω ≤ ∫ z, WA z * B (z,ω) ∂ρ := by
    filter_upwards [hbr,hL] with ω he hl
    refine ⟨?_,hl⟩
    rw [← he]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  have hMe := (signed_integrable μ hK D T G hG U hU p M hp hi hb hfin).integral_prod_right.aemeasurable
    |>.congr (bracket_signed_ae μ hK D T G hG U hU p M hp hi hb hfin).symm
  have h := WeightedBracketMoments.moment_le (A := WA)
    (ColoredDeterministicWeight.measurable_extended μ hK G hG).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg)
    (ColoredDeterministicWeight.integrable_weight ν μ hK G hG hfin)
    (measurable_pairAbsolute U hU) (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (p/2) (by linarith) M (fun z ↦ (pair_moment U hU p M hi hb z).1)
    (fun z ↦ (pair_moment U hU p M hi hb z).2) hMe hQ
  rw [ColoredDeterministicWeight.integral_weight ν μ hK G hG hfin] at h
  exact h

variable (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)

include ha in
/-- The original colored raw integrand is adapted by deterministic multiplication. -/
theorem adapted_weighted :
    ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s,ω),y)) P :=
  ha.mono (fun s hs ↦ hs.mono (fun y hy ↦ hy.const_mul (G (s,y))))

local notation "I" => fun hM hfin ↦ GivenScalarIntegral.process μ hK D basis T Φ
  (membership μ hK D T G hG U hU p M hp hi hb hM hfin).2
  (RandomCovarianceEnergy.measurable_temporalWeighted hG hU)
  (membership μ hK D T G hG U hU p M hp hi hb hM hfin).1
  (adapted_weighted μ hK D T G U ha) T

/-- The actual original weighted colored Itô integral has the exact source energy moment. -/
theorem integral_moment (hM : 0 ≤ M) (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    Integrable (fun ω ↦ |(I) hM hfin ω| ^ p) P ∧
      (∫ ω, |(I) hM hfin ω| ^ p ∂P) ≤ GivenGridBracket.constant p * M *
        (AdmissibleJointFields.energy ν μ (K := K) G).toReal ^ (p/2) := by
  have hbr := bracket_moment μ hK D T G hG U hU p M hp hi hb hM hfin
  let m := membership μ hK D T G hG U hU p M hp hi hb hM hfin
  have h := OriginalScalarBDG.Colored.moment_le μ hK D basis T Φ m.2
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU) m.1
    (adapted_weighted μ hK D T G U ha) p hp hbr.1
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbr.2 (GivenGridBracket.constant_pos p hp).le

/-- Taking power 2/p yields the original squared absolute moment bound with exact full energy. -/
theorem integral_moment_root (hM : 0 ≤ M) (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞) :
    (∫ ω, |(I) hM hfin ω| ^ p ∂P) ^ (2/p) ≤ GivenGridBracket.constant p ^ (2/p) *
      M ^ (2/p) * (AdmissibleJointFields.energy ν μ (K := K) G).toReal :=
  WeightedBracketMoments.moment_root_le (zero_lt_two.trans_le hp)
    (GivenGridBracket.constant_pos p hp).le hM ENNReal.toReal_nonneg
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_moment μ hK D basis T G hG U hU p M hp hi hb ha hM hfin).2

end BCCK.WeightedColoredBracket
