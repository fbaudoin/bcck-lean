module

public import BCCK.ColoredHeatChainMeasure
public import BCCK.ExtendedCovarianceEnergy
public import BCCK.HeatExponentialEnergy
public import BCCK.HeatInitialProfile

/-! # Actual original colored heat-chain full product energy

The derived last-slot recurrence, extended prior-potential estimate and exact
Riesz heat-row Gamma bound prove finite original colored-chain energy at every
order. Original measurable essentially bounded initial data suffice; no pointwise
initial bound, n-dependent Sobolev restriction or temporal delta is imposed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredHeatChainEnergy
open ColoredHeatChainMeasure
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))

include hK hp hi in
theorem step_le (n : ℕ) (T : ℝ) (x : X) (M : ℝ → ℝ≥0∞)
    (hprior : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y, energy μ p initial β (K := K) n s y ≤ M s) :
    energy μ p initial β (K := K) (n + 1) T x ≤
      ∫⁻ s in Ioo (0 : ℝ) T,
        M s * AdmissibleTests.energy μ K (fun y ↦ β * p (T - s) x y) := by
  rw [energy_last_integral μ hK p initial β hp hi]
  have hcut : Ioo (0 : ℝ) T ∩ Ioi 0 = Ioo 0 T :=
    inter_eq_left.mpr (fun _ hs ↦ hs.1)
  rw [← hcut, ← Measure.restrict_restrict measurableSet_Ioo]
  change (∫⁻ s, _ ∂TemporalNoise.timeMeasure) ≤
    ∫⁻ s in Ioo (0 : ℝ) T, _ ∂TemporalNoise.timeMeasure
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · rw [indicator_of_mem hs]
    have hF : Measurable (fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦
        separatedChain p initial β n s q.1.2 (q.1.1, q.2)) :=
      (WhiteHeatChainRecursion.measurable_chain p initial β hp hi n).comp
        ((measurable_const.prodMk measurable_fst.snd).prodMk
          (Measurable.of_eval (fun i ↦
            ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
              ((measurable_pi_apply i).comp measurable_snd))))
    have he := ExtendedCovarianceEnergy.integrated_product_weighted_energy_le
      (timeMeasure n) μ (FiniteProductL2Tensor.tupleMeasure μ n)
      hK (FiniteFactorKernel.measurable_kernel hK n)
      (fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦
        separatedChain p initial β n s q.1.2 (q.1.1, q.2)) hF
      (fun y ↦ β * p (T - s) x y)
      (measurable_const.mul (hp.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))))
      (M s) (hprior s hs)
    simpa only [weightedLast, AdditiveHeatConvolution.kernel, ite_eq_left hs] using he
  · rw [indicator_of_notMem hs]
    have hz : ∀ a, (fun q ↦ weightedLast p initial β n T x ((s, a), q)) =
        (0 : X × (Fin n → X) → ℝ) := by
      intro a
      funext q
      simp only [weightedLast, AdditiveHeatConvolution.kernel, ite_eq_right hs,
        mul_zero, zero_mul, Pi.zero_apply]
    simp_rw [hz, AdmissibleTests.energy_zero, lintegral_zero]
    exact le_rfl
end BCCK.ColoredHeatChainEnergy

namespace BCCK.ColoredHeatChainEnergy
open ColoredHeatChainMeasure
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (initial : ℝ → X → ℝ) (hi : Measurable (Function.uncurry initial)) (β : ℝ)

include hp hn hmass hsym hCK hu hγ h2γr hC in
theorem row_energy_le (t : ℝ) (ht : 0 < t) (x : X) :
    AdmissibleTests.energy μ (RieszKernel.kernel γ p) (fun y ↦ β * p t x y) ≤
      ENNReal.ofReal ((β ^ 2 * HeatExponentialEnergy.coefficient γ r C) *
        t ^ (2 * γ - r)) := by
  change AdmissibleTests.energy μ (RieszKernel.kernel γ p) (β • p t x) ≤ _
  rw [AdmissibleTests.energy_smul,
    AdditiveHeatConvolution.energy_row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t ht x]
  have hb := RieszHeatRows.norm_row_sq_le μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC t ht x
  rw [Real.mul_rpow (by norm_num) ht.le] at hb
  have hb' : ‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr t ht x‖ ^ 2 ≤ HeatExponentialEnergy.coefficient γ r C * t ^ (2 * γ - r) := by
    simpa only [HeatExponentialEnergy.coefficient, mul_assoc] using hb
  calc
    _ ≤ ENNReal.ofReal |β| ^ 2 *
        ENNReal.ofReal (HeatExponentialEnergy.coefficient γ r C * t ^ (2 * γ - r)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hb')
    _ = _ := by
      rw [← ENNReal.ofReal_pow (abs_nonneg β), sq_abs,
        ← ENNReal.ofReal_mul (sq_nonneg β)]
      congr 1
      ring

include hp hn hmass hsym hCK hu hγ h2γr hC hi in
theorem step_exp_le (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X)
    (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B) (hD : 0 < 1 + 2 * γ - r)
    (hprior : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      energy μ p initial β (K := RieszKernel.kernel γ p) n s y ≤
        ENNReal.ofReal (B * Real.exp (ρ * s))) :
    energy μ p initial β (K := RieszKernel.kernel γ p) (n + 1) T x ≤
      ENNReal.ofReal (B * (β ^ 2 * HeatExponentialEnergy.coefficient γ r C) *
        Real.exp (ρ * T) *
        ((1 / ρ) ^ (2 * γ - r + 1) * Real.Gamma (2 * γ - r + 1))) := by
  have he := ColoredHeatChainEnergy.step_le μ (RieszKernel.measurable γ p hp)
    p initial β hp hi n T x (fun s ↦ ENNReal.ofReal (B * Real.exp (ρ * s))) hprior
  apply he.trans
  apply le_trans _ (HeatExponentialEnergy.integral_le (2 * γ - r) ρ
    (β ^ 2 * HeatExponentialEnergy.coefficient γ r C) B T (by linarith) hρ
    (mul_nonneg (sq_nonneg β) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC))
    hB hT)
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  exact mul_le_mul' le_rfl
    (row_energy_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC β
      (T - s) (sub_pos.mpr hs.2) x)


def lagConstant (γ r C ρ β : ℝ) : ℝ :=
  (β ^ 2 * HeatExponentialEnergy.coefficient γ r C) *
    ((1 / ρ) ^ (2 * γ - r + 1) * Real.Gamma (2 * γ - r + 1))

include hγ h2γr hC in
theorem lagConstant_nonneg (ρ : ℝ) (hρ : 0 < ρ) (hD : 0 < 1 + 2 * γ - r) :
    0 ≤ lagConstant γ r C ρ β := by
  apply mul_nonneg
  · exact mul_nonneg (sq_nonneg β)
      (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC)
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith)).le

include hp hn hmass hsym hCK hu hγ h2γr hC hi in
theorem energy_bound (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hD : 0 < 1 + 2 * γ - r)
    (hinit : ∀ t > 0, ∀ x, initial t x ^ 2 ≤ B) :
    ∀ n : ℕ, ∀ T > 0, ∀ x,
      energy μ p initial β (K := RieszKernel.kernel γ p) n T x ≤
        ENNReal.ofReal (B * lagConstant γ r C ρ β ^ n * Real.exp (ρ * T)) := by
  intro n
  induction n with
  | zero =>
    intro T hT x
    rw [energy_zero]
    apply ENNReal.ofReal_le_ofReal
    simp only [pow_zero, mul_one]
    exact (hinit T hT x).trans
      (le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hρ.le hT.le)))
  | succ n ih =>
    intro T hT x
    have hL := lagConstant_nonneg r C γ hγ h2γr hC β ρ hρ hD
    have he := step_exp_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC
      initial hi β n T hT x ρ (B * lagConstant γ r C ρ β ^ n) hρ
      (mul_nonneg hB (pow_nonneg hL n)) hD
      (fun s hs y ↦ ih s hs.1 y)
    apply he.trans_eq
    apply congrArg ENNReal.ofReal
    simp only [pow_succ, lagConstant]
    ring

include hp hn hmass hsym hCK hu hγ h2γr hC hi in
theorem energy_lt_top (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hD : 0 < 1 + 2 * γ - r)
    (hinit : ∀ t > 0, ∀ x, initial t x ^ 2 ≤ B) (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    energy μ p initial β (K := RieszKernel.kernel γ p) n T x < ∞ :=
  (energy_bound μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC initial hi β
    ρ B hρ hB hD hinit n T hT x).trans_lt ENNReal.ofReal_lt_top


include hp hn hmass hsym hCK hu hγ h2γr hC in
theorem source_energy_bound (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ)
    (ρ : ℝ) (hρ : 0 < ρ) (hD : 0 < 1 + 2 * γ - r)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    energy μ p (HeatInitialProfile.value μ p u₀) β (K := RieszKernel.kernel γ p) n T x ≤
      ENNReal.ofReal (lpNorm u₀ ∞ μ ^ 2 * lagConstant γ r C ρ β ^ n * Real.exp (ρ * T)) :=
  energy_bound μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC
    (HeatInitialProfile.value μ p u₀) (HeatInitialProfile.measurable_value μ p hp u₀ hu₀) β
    ρ (lpNorm u₀ ∞ μ ^ 2) hρ (sq_nonneg _) hD
    (HeatInitialProfile.square_value_le μ p hn hmass u₀ huBound) n T hT x

end BCCK.ColoredHeatChainEnergy
