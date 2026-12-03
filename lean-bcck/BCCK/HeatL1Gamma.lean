module
public import BCCK.OriginalInverseReal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual original L¹∩L² inclusion in the finite spectral inverse domain

Original heat contraction near zero and actual doubled-time heat decay at infinity
supply the exact Gamma time condition. No essential boundedness or finite volume
is required for this source domain inclusion.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatL1Gamma
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


include hCK in
/-- Actual original L¹ tests obey the exact heat-decay exponent in the original L² norm. -/
theorem norm_decay (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t > 0,
      ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖ ≤ A * t ^ (-r / 2) := by
  let B := C * 2 ^ (-r) * lpNorm (f : X → ℝ) 1 μ ^ 2
  refine ⟨Real.sqrt (max B 0), Real.sqrt_nonneg _, ?_⟩
  intro t ht
  have hb := HeatL2Decay.norm_sq_le μ p hp hn hmass hsym r C hu hCK t ht f hf
  rw [Real.mul_rpow (by norm_num) ht.le] at hb
  have hb' : ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖ ^ 2 ≤ B * t ^ (-r) := by
    simpa only [B, mul_assoc, mul_left_comm, mul_comm] using hb
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg ht.le _))).mp
  rw [mul_pow, Real.sq_sqrt (le_max_right B 0), ← Real.rpow_mul_natCast ht.le]
  have he : (-r / 2) * (2 : ℕ) = -r := by norm_num
  rw [he]
  exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.rpow_nonneg ht.le _))

include hc hCK in
/-- Source exponent bounds derive the actual original weighted heat norm time integral. -/
theorem norm_time_integrable (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖) (Ioi 0) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (γ - 1) *
    ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖
  have hm : StronglyMeasurable F :=
    (measurable_id.pow_const (γ - 1)).stronglyMeasurable.mul
      (HeatLaplaceResolvent.continuous_orbit
        μ p hp hn hmass hsym r C hu hc f).norm.stronglyMeasurable
  have hnear : IntegrableOn F (Ioc 0 1) := by
    have hb : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * ‖f‖) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith)).mul_const ‖f‖
    apply hb.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t f)
      (Real.rpow_nonneg ht.1.le _)
  obtain ⟨A, hA, hbound⟩ := norm_decay μ p hp hn hmass hsym r C hu hCK f hf
  have hfar : IntegrableOn F (Ioi 1) := by
    have hb : IntegrableOn (fun t : ℝ ↦ A * t ^ (γ - 1 - r / 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : γ - 1 - r / 2 < -1) zero_lt_one).const_mul A
    apply hb.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    change ‖t ^ (γ - 1) * ‖HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) (norm_nonneg _))]
    calc
      _ ≤ t ^ (γ - 1) * (A * t ^ (-r / 2)) :=
        mul_le_mul_of_nonneg_left (hbound t htpos) (Real.rpow_nonneg htpos.le _)
      _ = A * t ^ (γ - 1 - r / 2) := by
        rw [← mul_assoc, mul_comm (t ^ (γ - 1)) A, mul_assoc, ← Real.rpow_add htpos]
        congr 2
        ring
  have hi := hnear.union hfar
  simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] using hi


include hc hCK in
/-- Original L¹∩L² tests belong to the common spectral inverse domain and satisfy real Gamma. -/
theorem original_L1_mem_domain_and_gamma (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    ∃ hd : HeatResolventComplexification.ofReal μ f ∈
      SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
        ⟨HeatResolventComplexification.ofReal μ f, hd⟩ =
          HeatResolventComplexification.ofReal μ ((Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
            OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f t) := by
  exact OriginalInverseReal.bochner_gamma μ p hp hn hmass hsym r C hu hc hCK
    (by linarith) γ hγ f
      (norm_time_integrable μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hf)

end BCCK.HeatL1Gamma
