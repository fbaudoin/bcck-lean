module

public import BCCK.GivenRandomWhiteHeatConvolution
public import BCCK.GivenRandomRieszHeatConvolution
public import BCCK.WhiteScalarTerms
public import BCCK.ColoredScalarTermProcess

/-! # The finite-time second moment implies existence of the source convolution -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.RevisedMildMomentClass

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y, Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hC : 0 ≤ C) {P : Measure Ω} [P.IsComplete]
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
  (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
    (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M)

local notation "Φ" => RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U
local notation "hΦ" => RandomCovarianceEnergy.measurable_temporalWeighted
  (AdditiveHeatConvolution.measurable_kernel p hp T x) hU

namespace White

variable (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (hr : r < 1)
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s, ω), y)) P)

include hC hT hM hsecond hp hsym hCK hu hr hU in
omit [P.IsComplete] in
/-- The undamped expected white energy has the finite terminal power `1-r`. -/
theorem energy_bound [SFinite P] :
    (∫⁻ q, ENNReal.ofReal (Φ q ^ 2) ∂(TemporalNoise.timeMeasure.prod P).prod μ) ≤
      ENNReal.ofReal (M * (C * 2 ^ (-r)) * (T : ℝ) ^ (1-r) / (1-r)) := by
  apply (TimeWeightedWhiteHeatEnergy.energy_le P μ p hp hsym hCK r C hu
    T x U hU (fun _ ↦ M) hsecond).trans
  have hA : 0 ≤ C * 2 ^ (-r) := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hi := AdditiveHeatConvolution.terminal_power (-r) T (by linarith) hT
  have hi' : IntegrableOn
      (fun s : ℝ ↦ (M * (C * 2 ^ (-r))) * ((T : ℝ)-s) ^ (-r)) (Ioo 0 (T : ℝ)) :=
    (hi.1.mono_set Ioo_subset_Ioc_self).const_mul _
  have hn : ∀ᵐ s ∂volume.restrict (Ioo 0 (T : ℝ)),
      0 ≤ (M * (C * 2 ^ (-r))) * ((T : ℝ)-s) ^ (-r) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact mul_nonneg (mul_nonneg hM hA) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  simp_rw [← ENNReal.ofReal_mul hM]
  simp_rw [← mul_assoc] at hi' hn ⊢
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, hi.2, show -r+1 = 1-r by ring, mul_div_assoc]

include hC hT hM hsecond hp hsym hCK hu hr hU D in
omit [P.IsComplete] in
/-- The exact white terminal heat coefficient belongs to the genuine fixed-window L² space. -/
theorem membership : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hfin := (energy_bound μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hu hr).trans_lt
    ENNReal.ofReal_lt_top
  have hm : MemLp Φ 2 ((TemporalNoise.timeMeasure.prod P).prod μ) := by
    have hMeas := hΦ
    apply (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
    refine ⟨(hMeas.pow_const 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ q, ‖Φ q ^ 2‖ₑ ∂(TemporalNoise.timeMeasure.prod P).prod μ) < ∞
    simpa only [Real.enorm_eq_ofReal_abs, abs_sq] using hfin
  exact hm.mono_measure (Measure.prod_mono (Measure.prod_mono
    (GivenRandomWhiteHeatConvolution.local_le T) le_rfl) le_rfl)

/-- The adapted fixed-terminal white convolution from Definition 2.19. -/
def term : WhiteScalarTerms.Term μ D where
  horizon := T
  field := Φ
  membership := membership μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hu hr D
  measurable_field := hΦ
  adapted_field := GivenRandomWhiteHeatConvolution.adapted_scalar μ p D T x U ha

/-- The genuine white Itô convolution has a finite second moment and the undamped bound. -/
theorem terminal_sq_bound :
    let e := term μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hu hr D ha
    MemLp (WhiteScalarTerms.value basis e) 2 P ∧
    ENNReal.ofReal (∫ ω, WhiteScalarTerms.value basis e ω ^ 2 ∂P) ≤
      ENNReal.ofReal (M * (C * 2 ^ (-r)) * (T : ℝ) ^ (1-r) / (1-r)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let e := term μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hu hr D ha
  have he : (∫ ω, WhiteScalarTerms.value basis e ω ^ 2 ∂P) =
      ∫ q, Φ q ^ 2 ∂((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ := by
    exact (GivenWhiteScalarIntegral.process_energy μ D basis T Φ e.membership
      e.measurable_field e.adapted_field T le_rfl).trans
      (integral_prod _ e.membership.integrable_sq).symm
  refine ⟨(Lp.memLp (GivenChronologicalCreation.integral D basis
    (WhiteScalarTerms.target basis e))).ae_eq (WhiteScalarTerms.value_ae basis e), ?_⟩
  have hMem : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := e.membership
  rw [he, ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
  exact (lintegral_mono' (Measure.prod_mono (Measure.prod_mono
    (GivenRandomWhiteHeatConvolution.local_le T) le_rfl) le_rfl) le_rfl).trans
      (energy_bound μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hu hr)

end White

namespace Colored

variable (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y) (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
  (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s, ω), y)) P)

local notation "hK" => RieszKernel.measurable γ p hp
local notation "ν" => Measure.prod (GivenScalarIntegral.timeMeasure T) P

include hC hT hM hsecond hp hsym hCK hn hmass hu hγ hγr hD hU D in
omit [P.IsComplete] in
/-- The uniform moment bound implies both full spatial admissibility and local signed-potential L². -/
theorem membership :
    (∀ᵐ q ∂ν, AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (fun y ↦ Φ (q, y))) ∧
    MemLp (AdmissibleJointFields.physical μ (K := RieszKernel.kernel γ p) Φ) 2 ((ν).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨ha', hm⟩ := RandomHeatConvolutionEnergy.membership P μ p hp hn hmass hsym hCK r C hu
    γ hγ hγr hC hD T hT x U hU M hM hsecond
  have hle := Measure.prod_mono (GivenRandomRieszHeatConvolution.local_le T) (le_rfl : P ≤ P)
  exact ⟨ha'.filter_mono (ae_mono hle), hm.mono_measure (Measure.prod_mono hle le_rfl)⟩

/-- The adapted fixed-terminal colored convolution from Definition 2.19. -/
def term : ColoredScalarTerms.Term μ hK D where
  horizon := T
  field := Φ
  membership := (membership μ p hp hsym hCK r C hC T hT x U hU M hM hsecond
    hn hmass hu γ hγ hγr hD D).2
  measurable_field := hΦ
  admissible_field := (membership μ p hp hsym hCK r C hC T hT x U hU M hM hsecond
    hn hmass hu γ hγ hγr hD D).1
  adapted_field := GivenRandomRieszHeatConvolution.adapted_scalar μ p hp γ D T x U ha

/-- The genuine colored Itô convolution has a finite second moment and the undamped bound. -/
theorem terminal_sq_bound :
    let e := term μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hn hmass hu γ hγ hγr hD D ha
    MemLp (ColoredScalarTerms.value basis e) 2 P ∧
    ENNReal.ofReal (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) ≤
      ENNReal.ofReal M * ENNReal.ofReal
        (((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
          (T : ℝ) ^ (2 * γ - r + 1) / (2 * γ - r + 1)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let e := term μ p hp hsym hCK r C hC T hT x U hU M hM hsecond hn hmass hu γ hγ hγr hD D ha
  refine ⟨ColoredScalarTermProcess.memLp_terminal μ hK D basis e, ?_⟩
  have he : (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) =
      ‖AdmissibleJointFields.field ν μ hK Φ e.membership‖ ^ 2 := by
    change (∫ ω, ColoredScalarTermProcess.process μ hK D basis e T ω ^ 2 ∂P) = _
    rw [ColoredScalarTermProcess.process_energy μ hK D basis e T le_rfl,
      ← AdmissibleJointFields.inner_fields ν μ hK e.membership e.membership
        e.admissible_field e.admissible_field, real_inner_self_eq_norm_sq]
    rfl
  rw [he]
  refine (JointCovarianceNormBound.field_norm_sq_le ν μ hK Φ hΦ e.membership
    e.admissible_field).trans ?_
  have hle := Measure.prod_mono (GivenRandomRieszHeatConvolution.local_le T) (le_rfl : P ≤ P)
  exact (lintegral_mono' hle le_rfl).trans
    (RandomHeatConvolutionEnergy.energy_bound P μ p hp hn hmass hsym hCK r C hu γ hγ hγr hC hD
      T hT x U hU M hM hsecond)

end Colored
end BCCK.RevisedMildMomentClass
