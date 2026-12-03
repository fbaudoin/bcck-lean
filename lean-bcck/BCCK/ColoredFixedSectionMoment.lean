module
public import BCCK.SharpSectionMoments
public import BCCK.RandomCovarianceEnergy

/-! # The fixed signed covariance square and its sharp (L^{p/2}) bounds -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredFixedSectionMoment
open SharpSectionMoments

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (p : ℝ) (hp : 2 ≤ p) (U : Ω × X → ℝ) (hU : Measurable U)
  (hi : ∀ y, Integrable (fun ω ↦ |U (ω,y)| ^ p) P)
  (h : X → ℝ) (hh : AdmissibleTests.Admissible μ K h)
  (C : ℝ) (hC : 0 ≤ C)
  (hb : ∀ y, lpNorm (fun ω ↦ U (ω,y)) (ENNReal.ofReal p) P ≤ C)

local notation "J" => SobolevCompletion.embed (AdmissiblePotential.transform μ hK)
local notation "m" => sectionNorm P p U
local notation "N" => normalize P p U
local notation "R" => fun y ↦ lpNorm (fun ω ↦ U (ω,y)) (ENNReal.ofReal p) P
local notation "f" => fun ω y ↦ h y * U (ω,y)

def square (ω : Ω) : ℝ :=
  ∫ y, ∫ z, f ω y * f ω z * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ

def absTest : AdmissibleTests.space μ hK :=
  ⟨fun y ↦ |h y|, AdmissibleTests.admissible_of_abs_le μ (hh.1.norm) hh
    (fun y ↦ by rw [abs_abs])⟩

local notation "Q" => square (K := K) μ U h
local notation "A₀" => fun z ↦ ENNReal.toReal (CovariancePairing.absoluteCovariance μ K h h z)

include hK hh in
private theorem mass :
    Integrable A₀ (μ.prod μ) ∧ (∫ z, A₀ z ∂μ.prod μ) = ‖J (absTest μ hK h hh)‖^2 := by
  let g := absTest μ hK h hh
  have he : A₀ = CovariancePairing.covarianceIntegrand μ K g g := by
    funext z
    simp only [CovariancePairing.absoluteCovariance, CovariancePairing.covarianceIntegrand,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  have hi := CovariancePairing.integrable_covarianceIntegrand μ hK g.property g.property
  rw [he]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, SobolevCompletion.norm_embed_sq, CovariancePairing.norm_transform_sq]
  rfl

include hp hK hU hi hh hC hb in
/-- Exact fixed-time colored source inequalities and a.e. identification with the original Sobolev square. -/
theorem bounds :
    (∀ᵐ ω ∂P, ∃ hω : AdmissibleTests.Admissible μ K (f ω),
      Q ω = ‖J ⟨f ω,hω⟩‖^2) ∧
    lpNorm Q (ENNReal.ofReal (p/2)) P ≤
      (∫ y, ∫ z, |h y * h z| * (AdmissibleTests.covariance μ K y z).toReal *
        (R y) * (R z) ∂μ ∂μ) ∧
    (∫ y, ∫ z, |h y * h z| * (AdmissibleTests.covariance μ K y z).toReal *
      (R y) * (R z) ∂μ ∂μ) ≤ C^2 * ‖J (absTest μ hK h hh)‖^2 := by
  have hp₀ : 0 < p := by linarith
  have hR : m = R := funext (sectionNorm_eq P p U hp₀ hU)
  have hn := measurable_normalize P p U hU
  have hm := measurable_sectionNorm P p U hU
  have hb' (y : X) : m y ≤ C := hR ▸ hb y
  have hmass := mass μ hK h hh
  have hm₀ : Measurable A₀ := (CovariancePairing.measurable_absoluteCovariance μ hK hh.1 hh.1).ennreal_toReal
  let A (z : X × X) := A₀ z * m z.1 * m z.2
  let B (q : (X × X) × Ω) := |N (q.2,q.1.1)| * |N (q.2,q.1.2)|
  have hmA : Measurable A := (hm₀.mul (hm.comp measurable_fst)).mul (hm.comp measurable_snd)
  have hnA (z : X × X) : 0 ≤ A z := mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (sectionNorm_nonneg P p U _)) (sectionNorm_nonneg P p U _)
  have hmajor (z : X × X) : A z ≤ A₀ z * C^2 := by
    change A₀ z * m z.1 * m z.2 ≤ A₀ z * C^2
    rw [mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hb' z.1) (hb' z.2) (sectionNorm_nonneg P p U _)
      hC) ENNReal.toReal_nonneg
  have hAi := hmass.1.mul_const (C^2)
  have hiA : Integrable A (μ.prod μ) :=
    hAi.mono' hmA.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hnA z)]
      exact hmajor z)
  have pairF : Measurable (fun q : (X × X) × Ω ↦ (q.2,q.1.1)) :=
    measurable_snd.prodMk measurable_fst.fst
  have pairG : Measurable (fun q : (X × X) × Ω ↦ (q.2,q.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have hmB : Measurable B := (hn.comp pairF).norm.mul (hn.comp pairG).norm
  have hnB (q : (X × X) × Ω) : 0 ≤ B q := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hFixed (y : X) : Measurable (fun ω ↦ N (ω,y)) :=
    hn.comp (measurable_id.prodMk measurable_const)
  have hB (z : X × X) : Integrable (fun ω ↦ B (z,ω)^(p/2)) P ∧
      (∫ ω, B (z,ω)^(p/2) ∂P) ≤ 1 :=
    PositiveAverageMoments.product_abs_le p _ _
      (hFixed z.1).aemeasurable (hFixed z.2).aemeasurable
      (normalized_moment P p U hp₀ z.1 (hi z.1)).1 (normalized_moment P p U hp₀ z.2 (hi z.2)).1
      1 (normalized_moment P p U hp₀ z.1 (hi z.1)).2 (normalized_moment P p U hp₀ z.2 (hi z.2)).2
  have hFirst (z : X × X) := PositiveAverageMoments.section_first
    (hmB.comp (show Measurable (fun ω : Ω ↦ (z,ω)) from measurable_prodMk_left))
    (fun ω ↦ hnB (z,ω)) (p/2) (by linarith) 1 (hB z).1 (hB z).2
  have hProd := PositiveAverageMoments.integrable_mul hmA hnA hiA hmB hnB 2
    (fun y ↦ (hFirst y).1) (fun y ↦ by simpa only [Function.comp_apply, one_add_one_eq_two] using (hFirst y).2)
  let S (q : (X × X) × Ω) := CovariancePairing.covarianceIntegrand μ K (f q.2) (f q.2) q.1
  have hS : Measurable S := by
    have hW := RandomCovarianceEnergy.measurable_weighted hh.1 hU
    exact ((hW.comp pairF).mul (hW.comp pairG)).mul
      (((AdmissibleTests.measurable_covariance μ hK).comp measurable_fst).ennreal_toReal)
  have he : ∀ᵐ ω ∂P, ∀ᵐ z ∂μ.prod μ, |S (z,ω)| = A z * B (z,ω) := by
    have hm' : Measurable (fun q : (X × X) × Ω ↦ A q.1 * B q) := (hmA.comp measurable_fst).mul hmB
    apply (Measure.ae_ae_comm (μ := μ.prod μ) (ν := P) (measurableSet_eq_fun hS.norm hm')).mp
    apply ae_of_all
    intro z
    filter_upwards [reconstruct_ae P p U hp₀ z.1 (hi z.1),
      reconstruct_ae P p U hp₀ z.2 (hi z.2)] with ω h₁ h₂
    simp only [S, A, B, CovariancePairing.covarianceIntegrand, CovariancePairing.absoluteCovariance,
      abs_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg ENNReal.toReal_nonneg]
    rw [h₁, h₂, abs_mul, abs_mul, abs_of_nonneg (sectionNorm_nonneg P p U z.1),
      abs_of_nonneg (sectionNorm_nonneg P p U z.2)]
    ring
  have hadm : ∀ᵐ ω ∂P, AdmissibleTests.Admissible μ K (f ω) :=
    RandomCovarianceEnergy.admissible_weighted_ae P μ hK hh U hU (1+C^p)
      (add_nonneg zero_le_one (Real.rpow_nonneg hC p)) (second_moment_le P p U hp hU hi C hb')
  have hmatch : ∀ᵐ ω ∂P, ∃ hω : AdmissibleTests.Admissible μ K (f ω),
      Q ω = ‖J ⟨f ω,hω⟩‖^2 := by
    filter_upwards [hadm] with ω hω
    refine ⟨hω, ?_⟩
    rw [SobolevCompletion.norm_embed_sq, CovariancePairing.norm_transform_sq]
    rfl
  have hQmeas : AEMeasurable Q P := by
    refine ((hS.stronglyMeasurable.integral_prod_left' (μ := μ.prod μ)).measurable.aemeasurable).congr ?_
    filter_upwards [hadm] with ω hω
    exact integral_prod _ (CovariancePairing.integrable_covarianceIntegrand μ hK hω hω)
  have hQ : ∀ᵐ ω ∂P, 0 ≤ Q ω ∧ Q ω ≤ ∫ z, A z * B (z,ω) ∂μ.prod μ := by
    filter_upwards [hmatch,he,hProd.prod_left_ae] with ω hn hω hAiω
    obtain ⟨hωa,hωn⟩ := hn
    have hSω := CovariancePairing.integrable_covarianceIntegrand μ hK hωa hωa
    refine ⟨hωn ▸ sq_nonneg _, ?_⟩
    have hEq : Q ω = ∫ z, S (z,ω) ∂μ.prod μ := (integral_prod _ hSω).symm
    rw [hEq]
    exact integral_mono_ae hSω hAiω (hω.mono fun z hz ↦ (le_abs_self _).trans_eq hz)
  have hNorm := weighted_norm_le P hmA hnA hiA hmB hnB (p/2) (by linarith)
    (fun z ↦ (hB z).1) (fun z ↦ (hB z).2) hQmeas hQ
  have hDet : (∫ z, A z ∂μ.prod μ) =
      (∫ y, ∫ z, |h y * h z| * (AdmissibleTests.covariance μ K y z).toReal *
        (R y) * (R z) ∂μ ∂μ) := by
    rw [integral_prod _ hiA, ← hR]
    simp only [A, CovariancePairing.absoluteCovariance, abs_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨hmatch,hNorm.2.trans_eq hDet, ?_⟩
  rw [← hDet]
  calc
    _ ≤ ∫ z, A₀ z * C^2 ∂μ.prod μ := integral_mono hiA hAi hmajor
    _ = _ := by rw [integral_mul_const, hmass.2, mul_comm]

end BCCK.ColoredFixedSectionMoment
