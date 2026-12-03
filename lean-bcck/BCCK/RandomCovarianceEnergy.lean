module
public import BCCK.JointCovarianceEnergy

/-! # Expected absolute covariance energy for genuine random spatial coefficients

The moment premises are literal nonnegative integrals, so no undefined real
expectation can masquerade as a finite bound. Positive Tonelli and the scalar
quadratic inequality control expected full covariance energy. This does not
assert conventional predictability of a random covariance-class process.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RandomCovarianceEnergy
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (P : Measure Ω)

/-- Genuine finite extended second moments bound the actual absolute mixed moment. -/
theorem absolute_pair_bound (U : Ω × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ y, (∫⁻ ω, ENNReal.ofReal (U (ω, y) ^ 2) ∂P) ≤ ENNReal.ofReal M) (y z : X) :
    (∫⁻ ω, ENNReal.ofReal |U (ω, y)| * ENNReal.ofReal |U (ω, z)| ∂P) ≤ ENNReal.ofReal M := by
  have hy : Measurable (fun ω => ENNReal.ofReal (U (ω, y) ^ 2)) :=
    ((hU.comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
  have hz : Measurable (fun ω => ENNReal.ofReal (U (ω, z) ^ 2)) :=
    ((hU.comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * (U (ω, y) ^ 2 + U (ω, z) ^ 2)) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (|U (ω, y)| - |U (ω, z)|), sq_abs (U (ω, y)), sq_abs (U (ω, z))]
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ ω, ENNReal.ofReal (U (ω, y) ^ 2) ∂P) + ∫⁻ ω, ENNReal.ofReal (U (ω, z) ^ 2) ∂P) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hy]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal M + ENNReal.ofReal M) :=
      mul_le_mul' le_rfl (add_le_add (hsecond y) (hsecond z))
    _ = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      ring

/-- Literal original deterministic spatial weight times the original random coefficient. -/
def weighted (g : X → ℝ) (U : Ω × X → ℝ) (q : Ω × X) : ℝ := g q.2 * U q

/-- Original scalar joint measurability is retained by actual multiplication. -/
theorem measurable_weighted {g : X → ℝ} (hg : Measurable g) {U : Ω × X → ℝ} (hU : Measurable U) :
    Measurable (weighted g U) := (hg.comp measurable_snd).mul hU

variable (μ : Measure X) [SFinite μ] [SFinite P]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
include hK

/-- Genuine probability moment control bounds expected full absolute covariance energy by the original deterministic energy. -/
theorem energy_weighted_le (g : X → ℝ) (hg : Measurable g) (U : Ω × X → ℝ) (hU : Measurable U)
    (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ y, (∫⁻ ω, ENNReal.ofReal (U (ω, y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy P μ (K := K) (weighted g U) ≤
      ENNReal.ofReal M * AdmissibleTests.energy μ K g := by
  let W := CovariancePairing.absoluteCovariance μ K g g
  let F : Ω × (X × X) → ℝ≥0∞ := fun q => W q.2 *
    (ENNReal.ofReal |U (q.1, q.2.1)| * ENNReal.ofReal |U (q.1, q.2.2)|)
  have hW : Measurable W := CovariancePairing.measurable_absoluteCovariance μ hK hg hg
  have hF : Measurable F := (hW.comp measurable_snd).mul
    (((hU.comp (measurable_fst.prodMk measurable_snd.fst)).norm.ennreal_ofReal).mul
      ((hU.comp (measurable_fst.prodMk measurable_snd.snd)).norm.ennreal_ofReal))
  calc
    _ = ∫⁻ ω, ∫⁻ q, F (ω, q) ∂μ.prod μ ∂P := by
      apply lintegral_congr
      intro ω
      have hFw : Measurable (fun q : X × X => F (ω, q)) := hF.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hFw.aemeasurable]
      unfold AdmissibleTests.energy
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro z
      simp only [weighted, F, W, CovariancePairing.absoluteCovariance, abs_mul,
        ENNReal.ofReal_mul (abs_nonneg _)]
      ring
    _ = ∫⁻ q, ∫⁻ ω, F (ω, q) ∂P ∂μ.prod μ := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ q, W q * (∫⁻ ω, ENNReal.ofReal |U (ω, q.1)| * ENNReal.ofReal |U (ω, q.2)| ∂P) ∂μ.prod μ := by
      apply lintegral_congr
      intro q
      change (∫⁻ ω, W q * (ENNReal.ofReal |U (ω, q.1)| * ENNReal.ofReal |U (ω, q.2)|) ∂P) = _
      apply lintegral_const_mul
      exact ((hU.comp (measurable_id.prodMk measurable_const)).norm.ennreal_ofReal).mul
        ((hU.comp (measurable_id.prodMk measurable_const)).norm.ennreal_ofReal)
    _ ≤ ∫⁻ q, W q * ENNReal.ofReal M ∂μ.prod μ := by
      apply lintegral_mono
      intro q
      exact mul_le_mul' le_rfl (absolute_pair_bound P U hU M hM hsecond q.1 q.2)
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
      congr 1
      exact CovariancePairing.lintegral_absoluteCovariance μ hK hg hg

/-- Finite deterministic absolute energy and actual finite moments give genuinely finite expected energy. -/
theorem energy_weighted_lt_top {g : X → ℝ} (hg : AdmissibleTests.Admissible μ K g)
    (U : Ω × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ y, (∫⁻ ω, ENNReal.ofReal (U (ω, y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy P μ (K := K) (weighted g U) < ∞ :=
  (energy_weighted_le P μ hK g hg.1 U hU M hM hsecond).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)

/-- The original random weighted tests genuinely belong to the full covariance-finite class a.e. -/
theorem admissible_weighted_ae {g : X → ℝ} (hg : AdmissibleTests.Admissible μ K g)
    (U : Ω × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ y, (∫⁻ ω, ENNReal.ofReal (U (ω, y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    ∀ᵐ ω ∂P, AdmissibleTests.Admissible μ K (fun y => g y * U (ω, y)) :=
  JointCovarianceEnergy.admissible_ae μ hK P (measurable_weighted hg.1 hU)
    (energy_weighted_lt_top P μ hK hg U hU M hM hsecond)

/-- Literal time-dependent deterministic weight times the original random field. -/
def temporalWeighted {S : Type*} (G : S × X → ℝ) (U : (S × Ω) × X → ℝ)
    (q : (S × Ω) × X) : ℝ := G (q.1.1, q.2) * U q

omit hK in
/-- Joint time/sample/space measurability is retained by the actual weighted field. -/
theorem measurable_temporalWeighted {S : Type*} [MeasurableSpace S]
    {G : S × X → ℝ} (hG : Measurable G) {U : (S × Ω) × X → ℝ} (hU : Measurable U) :
    Measurable (temporalWeighted G U) :=
  (hG.comp (measurable_fst.fst.prodMk measurable_snd)).mul hU

/-- Actual a.e. timewise second moments bound original expected temporal covariance energy. -/
theorem energy_temporal_weighted_le {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (G : S × X → ℝ) (hG : Measurable G)
    (U : (S × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ᵐ s ∂ν, ∀ y, (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy (ν.prod P) μ (K := K) (temporalWeighted G U) ≤
      ENNReal.ofReal M * AdmissibleJointFields.energy ν μ (K := K) G := by
  rw [JointCovarianceEnergy.energy_prod μ hK ν P (measurable_temporalWeighted hG hU)]
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal M * AdmissibleTests.energy μ K (fun y => G (s, y)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hsecond] with s hs
      exact energy_weighted_le P μ hK (fun y => G (s, y))
        (hG.comp (measurable_const.prodMk measurable_id)) (fun q : Ω × X => U ((s, q.1), q.2))
        (hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) M hM hs
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Finite deterministic temporal energy gives genuinely finite expected random weighted energy. -/
theorem energy_temporal_weighted_lt_top {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (G : S × X → ℝ) (hG : Measurable G)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞)
    (U : (S × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ᵐ s ∂ν, ∀ y, (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy (ν.prod P) μ (K := K) (temporalWeighted G U) < ∞ :=
  (energy_temporal_weighted_le P μ hK ν G hG U hU M hM hsecond).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

section SigmaFinite
variable [SigmaFinite μ]

/-- The expected-energy criterion gives actual a.e. full admissibility and original signed-potential product L².
Conventional predictability remains a separate obligation, not an input disguised as this conclusion. -/
theorem membership_temporal_weighted {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SigmaFinite ν] (G : S × X → ℝ) (hG : Measurable G)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) G < ∞)
    (U : (S × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ᵐ s ∂ν, ∀ y, (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    (∀ᵐ q ∂ν.prod P, AdmissibleTests.Admissible μ K (fun y => temporalWeighted G U (q, y))) ∧
      MemLp (AdmissibleJointFields.physical μ (K := K) (temporalWeighted G U)) 2 ((ν.prod P).prod μ) :=
  JointCovarianceEnergy.membership_of_energy μ hK (ν.prod P) (measurable_temporalWeighted hG hU)
    (energy_temporal_weighted_lt_top P μ hK ν G hG hfin U hU M hM hsecond)

end SigmaFinite
end BCCK.RandomCovarianceEnergy
