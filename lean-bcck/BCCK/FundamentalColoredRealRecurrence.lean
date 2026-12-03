module
public import BCCK.FundamentalColoredExactNorm
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Measurability and real integration for the original colored norm recurrence. -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace BCCK.FundamentalColoredRealRecurrence
open FundamentalColoredExactNorm

private theorem lowerSemicontinuous_lintegral {A : Type*} [MeasurableSpace A] (ν : Measure A)
    (F : ℝ → A → ℝ≥0∞) (hF : ∀ t, Measurable (F t))
    (hc : ∀ a, LowerSemicontinuous (fun t ↦ F t a)) :
    LowerSemicontinuous (fun t ↦ ∫⁻ a, F t a ∂ν) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro t
  exact (lintegral_mono fun a ↦ (lowerSemicontinuous_iff_le_liminf.mp (hc a)) t).trans
    (lintegral_liminf_le hF)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (hcont : ∀ x y, ContinuousOn (fun t ↦ p t x y) (Ioi 0))

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "CovE" => FundamentalColoredHalf.energy μ p β (K := RK)
local notation "M" => normSup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu

include hcont in
omit [MeasurableSpace X] [SigmaFinite μ] in
private theorem raw_continuousAt_of_nonzero (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X)
    (a : Fin n → ℝ) (z : Fin n → X)
    (hne : FundamentalColoredTensor.raw p β n T x y (a,z) ≠ 0) :
    ContinuousAt (fun t ↦ FundamentalColoredTensor.raw p β n t x y (a,z)) T := by
  cases n with
  | zero =>
    change ContinuousAt (fun t ↦ p t x y) T
    exact (hcont x y).continuousAt (Ioi_mem_nhds hT)
  | succ n =>
    let A := a (Fin.last n)
    let Z := z (Fin.last n)
    let D := WhiteHeatChainRecursion.chain p (fun t w ↦ p t w y) β n
      (fun i ↦ (a i.castSucc, z i.castSucc)) A Z
    change (if 0 < A ∧ A < T then β * p (T-A) x Z * D else 0) ≠ 0 at hne
    have hgate : 0 < A ∧ A < T := by
      by_contra h
      exact hne (ite_eq_right h)
    have hright : ContinuousAt (fun t ↦ p (t-A) x Z) T := by
      have h := (hcont x Z).continuousAt (Ioi_mem_nhds (sub_pos.mpr hgate.2))
      have hs : ContinuousAt (fun s : ℝ ↦ s-A) T := by fun_prop
      exact h.comp_of_eq hs rfl
    have hf : ContinuousAt (fun t ↦ β * p (t-A) x Z * D) T :=
      ((continuousAt_const (y := β)).mul hright).mul (continuousAt_const (y := D))
    refine hf.congr ?_
    filter_upwards [Ioi_mem_nhds hgate.2] with t ht
    change β * p (t-A) x Z * D = (if 0 < A ∧ A < t then β*p (t-A) x Z*D else 0)
    exact (ite_eq_left ⟨hgate.1,ht⟩).symm

include hp hcont
private theorem lowerSemicontinuous_ordered_energy (n : ℕ) (x y : X) :
    LowerSemicontinuous (fun t ↦ if 0 < t then CovE n t x y else 0) := by
  let W := fun (t : ℝ) (q : ((Fin n → ℝ) × (Fin n → X)) × (Fin n → X)) ↦
    if 0 < t then
      (ENNReal.ofReal |FundamentalColoredTensor.raw p β n t x y q.1| *
        ENNReal.ofReal |FundamentalColoredTensor.raw p β n t x y (q.1.1,q.2)|) *
        AdmissibleTests.covariance (PX n) (FK n) q.1.2 q.2
    else 0
  have hW (t : ℝ) : Measurable (W t) := by
    by_cases ht : 0 < t
    · simp only [W, ite_eq_left ht]
      have hR := FundamentalColoredTensor.measurable_raw p β hp n t x y
      exact (((measurable_norm.comp hR).ennreal_ofReal.comp measurable_fst).mul
        ((measurable_norm.comp hR).ennreal_ofReal.comp
          (measurable_fst.fst.prodMk measurable_snd))).mul
        ((AdmissibleTests.measurable_covariance (PX n) (FiniteFactorKernel.measurable_kernel hRK n)).comp
          (measurable_fst.snd.prodMk measurable_snd))
    · simp only [W, ite_eq_right ht, measurable_const]
  have hcW (a : Fin n → ℝ) (z z' : Fin n → X) :
      LowerSemicontinuous (fun t ↦ W t ((a,z),z')) := by
    intro t
    by_cases hzero : W t ((a,z),z') = 0
    · change LowerSemicontinuousAt (fun u ↦ W u ((a,z),z')) t
      apply lowerSemicontinuousAt_iff_le_liminf.mpr
      change W t ((a,z),z') ≤ _
      rw [hzero]
      exact zero_le
    have ht : 0 < t := by
      by_contra h
      exact hzero (ite_eq_right h)
    have h1 : FundamentalColoredTensor.raw p β n t x y (a,z) ≠ 0 := by
      intro hz
      apply hzero
      simp [W, ht, hz]
    have h2 : FundamentalColoredTensor.raw p β n t x y (a,z') ≠ 0 := by
      intro hz
      apply hzero
      simp [W, ht, hz]
    let F := fun u ↦ ENNReal.ofReal (|FundamentalColoredTensor.raw p β n u x y (a,z)| *
      |FundamentalColoredTensor.raw p β n u x y (a,z')|)
    have hF : ContinuousAt F t := ENNReal.continuous_ofReal.continuousAt.comp
      ((raw_continuousAt_of_nonzero p β hcont n t ht x y a z h1).abs.mul
        (raw_continuousAt_of_nonzero p β hcont n t ht x y a z' h2).abs)
    have hFn : F t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
      (mul_pos (abs_pos.mpr h1) (abs_pos.mpr h2))
    let K := AdmissibleTests.covariance (PX n) (FK n) z z'
    have hFK : ContinuousAt (fun u ↦ F u * K) t :=
      (ENNReal.continuousAt_mul_const (Or.inr hFn)).comp hF
    apply ContinuousAt.lowerSemicontinuousAt
    apply hFK.congr
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change 0 < u at hu
    simp only [F, K, W, ite_eq_left hu, ENNReal.ofReal_mul (abs_nonneg _)]
  have hEq (t : ℝ) : (if 0 < t then CovE n t x y else 0) =
      ∫⁻ a, ∫⁻ z, ∫⁻ z', W t ((a,z),z') ∂PX n ∂PX n ∂TM n := by
    by_cases ht : 0 < t
    · simp only [ht, ite_true, W]
      rfl
    · simp only [ht, ite_false, W, lintegral_zero]
  simp_rw [hEq]
  refine lowerSemicontinuous_lintegral (TM n) _ (fun t ↦
    ((hW t).lintegral_prod_right').lintegral_prod_right') (fun a ↦ ?_)
  refine lowerSemicontinuous_lintegral (PX n) _
    (fun t ↦ ((hW t).lintegral_prod_right').comp (measurable_const.prodMk measurable_id)) (fun z ↦ ?_)
  exact lowerSemicontinuous_lintegral (PX n) _
    (fun t ↦ (hW t).comp (measurable_const.prodMk measurable_id)) (hcW a z)

set_option maxHeartbeats 900000 in
/-- The actual colored Hilbert-norm supremum is lower semicontinuous in time. -/
theorem lowerSemicontinuous_normSup (hβ : 0 ≤ β) (n : ℕ) :
    LowerSemicontinuous (M n) := by
  have hE : M n = fun t ↦ ⨆ x : X, ⨆ y : X, if 0 < t then CovE n t x y else 0 := by
    funext t
    by_cases ht : 0 < t
    · unfold normSup
      simp only [dite_eq_left ht, ite_eq_left ht]
      simp_rw [factorial_norm_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n t ht]
    · unfold normSup
      simp [ht]
  rw [hE]
  exact lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun y ↦
    lowerSemicontinuous_ordered_energy μ p β hp γ hcont n x y

theorem measurable_normSup (hβ : 0 ≤ β) (n : ℕ) : Measurable (M n) :=
  (lowerSemicontinuous_normSup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hcont hβ n).measurable

omit hcont in
theorem normSup_ne_top (n : ℕ) (t : ℝ) : M n t ≠ ⊤ := by
  by_cases ht : 0 < t
  · exact ((normSup_le_damped μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
      1 zero_lt_one n t ht).trans_lt ENNReal.ofReal_lt_top).ne
  · unfold normSup
    simp [ht]

include hcont
set_option maxHeartbeats 1000000 in
theorem lag_integrable (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    IntervalIntegrable (fun s ↦ s^(2*γ-r) * (M n (T-s)).toReal) volume 0 (T/2) := by
  let A := C^2*(2*2^(2*r)*ColoredHeatChainEnergy.lagConstant γ r C 1 β)^n
  let B := A*(T/2)^(-2*r)*Real.exp T
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (pow_nonneg
    (mul_nonneg (by positivity) (ColoredHeatChainEnergy.lagConstant_nonneg
      r C γ hγ h2γr hC β 1 zero_lt_one hD)) _)
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg hA (Real.rpow_nonneg (half_pos hT).le _)) (Real.exp_pos T).le
  have hM (s : ℝ) (hs : s ∈ Ioc 0 (T/2)) : (M n (T-s)).toReal ≤ B := by
    have hs₀ : 0 < T-s := by linarith [hs.2]
    have h := normSup_le_damped μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
      1 zero_lt_one n (T-s) hs₀
    have hpow : (T-s)^(-2*r) ≤ (T/2)^(-2*r) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hT) (by linarith [hs.2]) (by linarith)
    have he : Real.exp (1*(T-s)) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith [hs.1])
    have h' : M n (T-s) ≤ ENNReal.ofReal B :=
      h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul
        (mul_le_mul_of_nonneg_left hpow hA) he (Real.exp_pos _).le (by positivity)))
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  have hR : Measurable (fun s ↦ (M n (T-s)).toReal) :=
    ENNReal.measurable_toReal.comp
      ((measurable_normSup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hcont hβ n).comp
        (measurable_const.sub measurable_id))
  rw [intervalIntegrable_iff, uIoc_of_le (half_pos hT).le]
  have hpw : IntervalIntegrable (fun s : ℝ ↦ s^(2*γ-r)) volume 0 (T/2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine (hpw.1.const_mul B).mono'
    (((measurable_id.pow_const _).mul hR).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' := Real.rpow_nonneg hs.1.le (2*γ-r)
  rw [Real.norm_of_nonneg (mul_nonneg hs' ENNReal.toReal_nonneg), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hM s hs) hs'

include hcont
private theorem ofReal_lag_integral (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    ENNReal.ofReal (∫ s in (0:ℝ)..(T/2), s^(2*γ-r) * (M n (T-s)).toReal) =
      ∫⁻ s in Ioc 0 (T/2), ENNReal.ofReal (s^(2*γ-r)) * M n (T-s) := by
  rw [intervalIntegral.integral_of_le (half_pos hT).le]
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc 0 (T/2))]
      fun s ↦ s^(2*γ-r) * (M n (T-s)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _) ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal
    (lag_integrable μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hcont hβ n T hT).1 hn']
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ENNReal.ofReal_toReal
    (normSup_ne_top μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n (T-s))]

include hcont
set_option maxHeartbeats 1000000 in
/-- The full source recurrence for the actual real supremum and real Lebesgue integral. -/
theorem normSup_succ_real_le (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    (M (n+1) T).toReal ≤ (2*β^2*HeatExponentialEnergy.coefficient γ r C) *
      ∫ s in (0:ℝ)..(T/2), s^(2*γ-r) * (M n (T-s)).toReal := by
  have hc : 0 ≤ 2*β^2*HeatExponentialEnergy.coefficient γ r C :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC)
  have hInt : 0 ≤ ∫ s in (0:ℝ)..(T/2), s^(2*γ-r) * (M n (T-s)).toReal := by
    apply intervalIntegral.integral_nonneg (half_pos hT).le
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1 _) ENNReal.toReal_nonneg
  have h := normSup_succ_le μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T hT
  rw [← ofReal_lag_integral μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hcont hβ n T hT,
    ← ENNReal.ofReal_mul hc] at h
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hc hInt)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

include hcont
set_option maxHeartbeats 1000000 in
/-- The first-region bound with the literal real lag integral. -/
theorem lateEnergy_real_le (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (FundamentalColoredHalf.lateEnergy μ p β (K := RK) n T x y).toReal ≤
      (β^2*HeatExponentialEnergy.coefficient γ r C) *
        ∫ s in (0:ℝ)..(T/2), s^(2*γ-r) * (M n (T-s)).toReal := by
  have hc : 0 ≤ β^2*HeatExponentialEnergy.coefficient γ r C :=
    mul_nonneg (sq_nonneg _) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC)
  have hInt : 0 ≤ ∫ s in (0:ℝ)..(T/2), s^(2*γ-r) * (M n (T-s)).toReal := by
    apply intervalIntegral.integral_nonneg (half_pos hT).le
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1 _) ENNReal.toReal_nonneg
  have h := lateEnergy_le_normSup_lag μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T x y
  rw [← ofReal_lag_integral μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hcont hβ n T hT,
    ← ENNReal.ofReal_mul hc] at h
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hc hInt)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end BCCK.FundamentalColoredRealRecurrence
