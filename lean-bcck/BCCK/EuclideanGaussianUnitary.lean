module
public import BCCK.EuclideanGaussianFourierAction
public import BCCK.EuclideanFourierAgreement
public import BCCK.HeatComplexEvolution
public import BCCK.SourceHeatGeneratorIdentification

/-! # The unitary Fourier symbol of the actual Euclidean Gaussian heat semigroup -/

@[expose] public section

open MeasureTheory Set Complex Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianHeat

open HeatResolventComplexification

abbrev ComplexSpace (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

variable (n : ℕ)
local notation "μ" => (volume : Measure (Space n))
local notation "Ksrc" => EuclideanGaussianSource.sourceKernel n
local notation "k" => EuclideanGaussianSource.properties n
local notation "C" => EuclideanGaussianSemigroup.upperConstant n
local notation "u" => EuclideanGaussianSemigroup.uniform_upper n
local notation "s" => EuclideanGaussianSemigroup.semigroup n

/-- The actual original complexified Euclidean heat semigroup. -/
def complexEvolution (t : ℝ) : ComplexSpace n →L[ℂ] ComplexSpace n :=
  HeatComplexEvolution.evolution μ Ksrc (k).measurable (k).nonneg (k).mass (k).symmetric (n/2:ℝ) C u t

private theorem complexEvolution_ae (t : ℝ≥0) (ht : 0 < t) (f : ComplexSpace n)
    (hf : Integrable (fun y ↦ f y) μ) :
    (complexEvolution n t f : Space n → ℂ) =ᵐ[μ] kernelAction t f := by
  let r := realPart μ f
  let i := imagPart μ f
  let fr := fun y ↦ (r y : ℂ)
  let fi := fun y ↦ (i y : ℂ)
  have hr := (realPart_ae μ f)
  have hi := (imagPart_ae μ f)
  have hfr : Integrable fr μ :=
    (hf.re.congr (hr.symm)).ofReal
  have hfi : Integrable fi μ :=
    (hf.im.congr (hi.symm)).ofReal
  have hsum : (fun y ↦ fr y + I * fi y) =ᵐ[μ] f := by
    filter_upwards [hr, hi] with y hyr hyi
    simp only [fr, fi, r, i, hyr, hyi]
    simpa only [mul_comm] using Complex.re_add_im (f y)
  rw [complexEvolution, HeatComplexEvolution.evolution_apply,
    SourceHeatGeneratorIdentification.evolution_eq_extend μ Ksrc (k).measurable (k).nonneg (k).mass (k).symmetric
      (n/2:ℝ) C u s, SourceSemigroupKernelSymmetry.extend_coe]
  filter_upwards [Lp.coeFn_add (ofReal μ ((s).operator t r)) (I • ofReal μ ((s).operator t i)),
    Lp.coeFn_smul I (ofReal μ ((s).operator t i)), ofReal_ae μ ((s).operator t r),
    ofReal_ae μ ((s).operator t i), kernelAction_ofReal_ae t ht r, kernelAction_ofReal_ae t ht i]
    with x hAdd hSmul hR hI hRK hIK
  rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, smul_eq_mul, hR, hI, hRK, hIK]
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  have hp : Continuous (fun y : Space n ↦ kernel t x y) := by
    exact (continuousOn_kernel n).comp_continuous
      (show Continuous (fun y : Space n ↦ ((t:ℝ), (x, y))) by fun_prop) (fun _ ↦ ht')
  have hpB (y : Space n) : ‖(kernel t x y : ℂ)‖ ≤ C * (t:ℝ)^(-(n/2:ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive t ht' x y)]
    simpa only [EuclideanGaussianSource.sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht'] using
      u t ht' x y
  have hkr : Integrable (fun y ↦ (kernel t x y : ℂ) * fr y) μ := hfr.bdd_mul (Complex.continuous_ofReal.comp hp).aestronglyMeasurable
    (Eventually.of_forall hpB)
  have hki : Integrable (fun y ↦ (kernel t x y : ℂ) * fi y) μ := hfi.bdd_mul (Complex.continuous_ofReal.comp hp).aestronglyMeasurable
    (Eventually.of_forall hpB)
  change kernelAction t fr x + I * kernelAction t fi x = kernelAction t f x
  rw [kernelAction, kernelAction, kernelAction, ← integral_const_mul, ← integral_add hkr (hki.const_mul I)]
  apply integral_congr_ae
  filter_upwards [hsum] with y hy
  rw [← hy]
  ring

private theorem multiplier_continuous (t : ℝ) : Continuous (heatMultiplier (n := n) t) := by
  unfold heatMultiplier
  fun_prop

theorem multiplier_memLp (t : ℝ) (ht : 0 ≤ t) :
    MemLp (heatMultiplier (n := n) t) ∞ μ := by
  apply memLp_top_of_bound (multiplier_continuous n t).aestronglyMeasurable 1
  filter_upwards [] with ξ
  rw [heatMultiplier, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h : 0 ≤ 4 * Real.pi^2 * t * ‖ξ‖^2 := by positivity
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Multiplication by the exact heat symbol on the original unitary frequency L². -/
def frequencyOperator (t : ℝ) (ht : 0 ≤ t) : ComplexSpace n →L[ℂ] ComplexSpace n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 ((multiplier_memLp n t ht).toLp _)

theorem frequencyOperator_ae (t : ℝ) (ht : 0 ≤ t) (f : ComplexSpace n) :
    (frequencyOperator n t ht f : Space n → ℂ) =ᵐ[μ] fun ξ ↦ heatMultiplier t ξ * f ξ := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((multiplier_memLp n t ht).toLp (heatMultiplier t)) f,
    (multiplier_memLp n t ht).coeFn_toLp] with ξ he hm
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2 ((multiplier_memLp n t ht).toLp _) f ξ = _
  rw [he, hm]
  rfl

private theorem unitary_schwartz (t : ℝ≥0) (ht : 0 < t) (f : 𝓢(Space n, ℂ)) :
    𝓕 (complexEvolution n t (f.toLp 2 μ)) =
      frequencyOperator n t t.coe_nonneg (𝓕 (f.toLp 2 μ)) := by
  let a := f.toLp 2 μ
  let b := complexEvolution n t a
  let c := frequencyOperator n t t.coe_nonneg (𝓕 a)
  have ha : Integrable (a : Space n → ℂ) μ :=
    f.integrable.congr (f.coeFn_toLp 2 μ).symm
  have hb := complexEvolution_ae n t ht a ha
  have hbint : Integrable (b : Space n → ℂ) μ :=
    (integrable_kernelAction t (NNReal.coe_pos.mpr ht) a ha).congr hb.symm
  have hbc (ξ : Space n) : 𝓕 (b : Space n → ℂ) ξ = heatMultiplier t ξ * 𝓕 f ξ := by
    have hb' : (b : Space n → ℂ) =ᵐ[μ] kernelAction t a := hb
    rw [Real.fourier_congr_ae hb', fourier_kernelAction t (NNReal.coe_pos.mpr ht) a ha,
      Real.fourier_congr_ae (f.coeFn_toLp 2 μ), SchwartzMap.fourier_coe]
  have hfa : ((𝓕 a : ComplexSpace n) : Space n → ℂ)  =ᵐ[μ] ((𝓕 f : 𝓢(Space n, ℂ)) : Space n → ℂ) := by
    change ((𝓕 (f.toLp 2 μ) : ComplexSpace n) : Space n → ℂ)  =ᵐ[μ] ((𝓕 f : 𝓢(Space n, ℂ)) : Space n → ℂ)
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 f).coeFn_toLp 2 μ
  have hF : 𝓕 (b : Space n → ℂ) =ᵐ[μ] c := by
    filter_upwards [frequencyOperator_ae n t t.coe_nonneg (𝓕 a), hfa] with ξ hc haξ
    rw [hbc, hc, haξ]
  have hF2 : MemLp (𝓕 (b : Space n → ℂ)) 2 μ := (Lp.memLp c).ae_eq hF.symm
  have he := EuclideanFourierAgreement.unitary_eq (b : Space n → ℂ) hbint (Lp.memLp b) hF2
  rw [Lp.toLp_coeFn b (Lp.memLp b)] at he
  change (𝓕 b : ComplexSpace n) = c
  rw [he]
  apply Lp.ext
  exact hF2.coeFn_toLp.trans hF

/-- On all complex L² the actual original Gaussian heat semigroup has
the multiplier (e^{-4π^2 t\|ξ\|^2}) under the unitary Fourier transform. -/
theorem unitary_intertwines (t : ℝ≥0) (ht : 0 < t) (f : ComplexSpace n) :
    𝓕 (complexEvolution n t f) = frequencyOperator n t t.coe_nonneg (𝓕 f) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 μ : 𝓢(Space n, ℂ) →L[ℝ] ComplexSpace n) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  apply DenseRange.induction_on (p := fun a : ComplexSpace n ↦
    𝓕 (complexEvolution n t a) = frequencyOperator n t t.coe_nonneg (𝓕 a))
    hd f
  · apply isClosed_eq
    · exact ((Lp.fourierTransformₗᵢ (Space n) ℂ).continuous.comp
        (complexEvolution n t).continuous)
    · exact ((frequencyOperator n t t.coe_nonneg).continuous.comp
        (Lp.fourierTransformₗᵢ (Space n) ℂ).continuous)
  · intro a
    exact unitary_schwartz n t ht a

end BCCK.EuclideanGaussianHeat
