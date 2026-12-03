module
public import BCCK.FundamentalColoredNorm
public import BCCK.CovarianceFieldEnergy

/-! # Full original colored ordered-vector profile bounds

The actual ordered joint test, before any permutation average, is bounded through its
genuine absolute covariance energy. Existing literal heat dilation and Γ energy bounds
then give a finite endpoint heat-profile majorant for each fixed degree and duration.
The bound is uniform in both endpoints and suffices for finite-degree spatial Bochner
integration. It is not a new all-degree summability or uniform-in-time estimate.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredOrderedNorm
open PAM.OrderedWienerTensor

/-- The true tensor realization transfers the actual joint absolute-energy norm estimate. -/
private theorem norm_vector_sq_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [SigmaFinite ν] {K : Y → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    (S : ℕ → Set Y) (hS : ∀ k, MeasurableSet (S k))
    (hadmS : ∀ k, AdmissibleTests.Admissible ν K ((S k).indicator (fun _ ↦ (1 : ℝ))))
    (hcover : ∀ y, ∀ᶠ k in atTop, y ∈ S k) (n : ℕ)
    (f : CovarianceTemporalTests.TestSpace ν hK n) :
    ENNReal.ofReal (‖CovarianceTemporalTests.vector ν hK S hS hadmS hcover n f‖ ^ 2) ≤
      AdmissibleJointFields.energy (PositiveTimePiL2Equivalence.realMeasure n)
        (FiniteProductL2Tensor.tupleMeasure ν n)
        (K := FiniteFactorKernel.kernel (K := K) n) f := by
  have h := (CovarianceTemporalTensor.equivalence ν hK S hS hadmS hcover n).norm_map
    (CovarianceTemporalTests.vector ν hK S hS hadmS hcover n f)
  change ‖CovarianceTemporalTensor.equivalence ν hK S hS hadmS hcover n
    (CovarianceTemporalTensor.ofEnergy ν hK S hS hadmS hcover n f f.property.1 f.property.2)‖ =
      ‖CovarianceTemporalTests.vector ν hK S hS hadmS hcover n f‖ at h
  rw [CovarianceTemporalTensor.equivalence_ofEnergy] at h
  rw [← h]
  exact CovarianceFieldEnergy.norm_field_sq_le _ _
    (FiniteFactorKernel.measurable_kernel hK n) f.property.1 f.property.2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
local notation "q" => 1/(dw-1)
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hU heat.symmetric heat.chapman γ hγ h2γr
local notation "Cover" => RieszProductCutoffs.eventually_mem_cutoff μ
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut Cover
local notation "Test" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "E" => FundamentalColoredHalf.energy μ p β (K := RK)

/-- The actual full ordered-test vector, retaining the original Riesz covariance completion. -/
def ordered (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) := V n (Test n T hT x y)
local notation "O" => ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu

include μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu in
set_option maxHeartbeats 500000 in
/-- Literal original paired-space energy has the endpoint exponential profile in every degree. -/
theorem energy_profile (n : ℕ) (T : ℝ) (hT : 0 < T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y,
      E n T x y ≤ ENNReal.ofReal (A*(Real.exp (-(c/2*(dist x y^dw/T)^q)))^2) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos q (c/2) C (half_pos hc) hC
  have hB : 0 < B := HeatProfileDilation.constant_pos r q (c/2) c C (half_pos hc) hc hC
  let pp := fun t ↦ p (σ*t)
  let D := C*σ^(-r)
  have hD0 : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg hσ.le _)
  have hU' (t : ℝ) (ht : 0 < t) (x y : X) : pp t x y ≤ D*t^(-r) := by
    have h := hU (σ*t) (mul_pos hσ ht) x y
    rw [Real.mul_rpow hσ.le ht.le,← mul_assoc] at h
    exact h
  let hp' := FundamentalWhiteDecay.dilated_properties μ p heat σ hσ
  let L := ColoredHeatChainEnergy.lagConstant γ r D 1 β
  have hL : 0 ≤ L :=
    ColoredHeatChainEnergy.lagConstant_nonneg r D γ hγ h2γr hD0 β 1 zero_lt_one hD
  let Z := D^2*(2*2^(2*r)*L)^n*T^(-2*r)*Real.exp T
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  let M := (σ^γ)^n
  have hS : 0 ≤ σ^γ := (Real.rpow_pos_of_pos hσ γ).le
  have hM : 0 ≤ M := pow_nonneg hS n
  let A := ((C*B)^(n+1))^2*(M*M)*Z
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hM hM)) hZ
  refine ⟨A,hA,?_⟩
  intro x y
  have hb : FundamentalColoredHalf.energy μ pp β (K := RieszKernel.kernel γ pp) n T x y ≤
      ENNReal.ofReal Z := by
    simpa only [Z,L,pp,D,one_mul] using
      (FundamentalColoredEnergy.damped_energy μ pp β hp'.measurable hp'.nonneg hp'.mass
        hp'.symmetric hp'.chapman γ r D hγ h2γr hD0 hD hU' 1 zero_lt_one n T hT x y)
  have he := (FundamentalColoredDecay.energy_le_dilated μ p heat β r dw c C hdw hc hC hl hu
    γ n T hT x y).trans (mul_le_mul' le_rfl hb)
  refine he.trans_eq ?_
  simp only [← ENNReal.ofReal_pow hS]
  rw [← ENNReal.ofReal_mul (pow_nonneg hS n)]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (mul_nonneg hM hM))]
  congr 1
  dsimp only [A,M]
  ring

include μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu in
set_option maxHeartbeats 500000 in
/-- Each fixed-degree, fixed-duration full ordered vector has a genuine heat-kernel majorant. -/
theorem norm_profile (n : ℕ) (T : ℝ) (hT : 0 < T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y, ‖O n T hT x y‖ ≤ A*p (σ*T) x y := by
  obtain ⟨A,hA,hE⟩ := energy_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu n T hT
  have hpow : 0 < T^(-r) := Real.rpow_pos_of_pos hT _
  have hB : 0 < B := HeatProfileDilation.constant_pos r q (c/2) c C (half_pos hc) hc hC
  refine ⟨Real.sqrt A*(B/T^(-r)),mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hB.le hpow.le),?_⟩
  intro x y
  let e := Real.exp (-(c/2*(dist x y^dw/T)^q))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hV := norm_vector_sq_le (K := RK) μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut Cover n (Test n T hT x y)
  have hn : ‖O n T hT x y‖^2 ≤ A*e^2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (sq_nonneg e))).mp (hV.trans (hE x y))
  have hn' : ‖O n T hT x y‖ ≤ Real.sqrt A*e := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) he)).mp
    rw [mul_pow,Real.sq_sqrt hA]
    exact hn
  have hp := HeatProfileDilation.profile_bound p r dw q c C
    (one_div_pos.mpr (sub_pos.mpr hdw)) hc hC hl (c/2) (half_pos hc) T hT x y
  have he' : e ≤ (B*p (σ*T) x y)/T^(-r) := by
    apply (le_div_iff₀ hpow).mpr
    simpa only [e,mul_comm e] using hp
  calc
    _ ≤ Real.sqrt A*((B*p (σ*T) x y)/T^(-r)) :=
      hn'.trans (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _))
    _ = _ := by ring
end BCCK.ColoredOrderedNorm
