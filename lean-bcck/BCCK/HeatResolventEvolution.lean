module

public import BCCK.HeatLaplaceResolvent
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Original heat evolution on the actual Laplace resolvent range

Actual CK and vectorwise integrability give resolvent commutation, the shifted
Laplace formula and differentiability on the actual resolvent range. The source
C0 adapter remains explicit; no bounded original generator is substituted.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatResolventEvolution

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)

local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu
local notation "R" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc
local notation "w" => HeatLaplaceResolvent.weighted μ p hp hn hmass hsym r C hu

include hCK hc
/-- Every fixed actual heat operator commutes with the genuine vectorwise resolvent integral. -/
theorem evolution_resolvent_comm (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    P t (R f) = R (P t f) := by
  change P t (∫ s in Ioi (0 : ℝ), w f s) =
    ∫ s in Ioi (0 : ℝ), w (P t f) s
  rw [← (P t).integral_comp_comm
    (HeatLaplaceResolvent.integrable_weighted μ p hp hn hmass hsym r C hu hc f)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [HeatLaplaceResolvent.weighted]
  rw [map_smul]
  congr 1
  have hts := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f)
    (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK t s ht hs.le)
  have hst := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f)
    (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK s t hs.le ht)
  change P t (P s f) = _ at hts
  change P s (P t f) = _ at hst
  rw [hts, hst, add_comm t s]

/-- Fixed-time actual heat action under the weighted integral composes by literal CK. -/
theorem evolution_resolvent_integral (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    P t (R f) = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • P (t + s) f := by
  change P t (∫ s in Ioi (0 : ℝ), w f s) = _
  rw [← (P t).integral_comp_comm
    (HeatLaplaceResolvent.integrable_weighted μ p hp hn hmass hsym r C hu hc f)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [HeatLaplaceResolvent.weighted]
  rw [map_smul]
  congr 1
  exact congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f)
    (HeatL2Decay.evolution_comp μ p hp hn hmass hsym r C hu hCK t s ht hs.le)

omit hCK hc in
/-- Translating the actual weighted time integral preserves its positive-time tail. -/
theorem weighted_integral_shift (t : ℝ) (f : Lp ℝ 2 μ) :
    (∫ s in Ioi (0 : ℝ), w f (t + s)) = ∫ s in Ioi t, w f s := by
  have he : (fun s : ℝ ↦ t + s) ⁻¹' Ioi t = Ioi 0 := by
    ext s
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have hh := (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding (w f) (Ioi t)
  rw [he] at hh
  exact hh

/-- Exact shifted Laplace formula on every actual nonnegative heat time. -/
theorem evolution_resolvent_tail (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    P t (R f) = Real.exp t • ∫ s in Ioi t, w f s := by
  rw [evolution_resolvent_integral μ p hp hn hmass hsym r C hu hCK hc t ht f,
    ← weighted_integral_shift μ p hp hn hmass hsym r C hu t f, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _hs
  dsimp only [HeatLaplaceResolvent.weighted]
  rw [smul_smul, ← Real.exp_add]
  have he : t + -(t + s) = -s := by ring
  rw [he]

omit hCK in
/-- The tail is genuinely integrable, by restriction of the actual positive-time vector integral. -/
theorem integrable_weighted_tail (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    IntegrableOn (w f) (Ioi t) :=
  (HeatLaplaceResolvent.integrable_weighted μ p hp hn hmass hsym r C hu hc f).mono_set
    (Ioi_subset_Ioi ht)

/-- Actual finite-interval formula, convenient for vector differentiation. -/
theorem evolution_resolvent_interval (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    P t (R f) = Real.exp t • (R f - ∫ s in (0 : ℝ)..t, w f s) := by
  rw [evolution_resolvent_tail μ p hp hn hmass hsym r C hu hCK hc t ht f]
  congr 1
  have hh := intervalIntegral.integral_Ioi_sub_Ioi
    (HeatLaplaceResolvent.integrable_weighted μ p hp hn hmass hsym r C hu hc f) ht
  change R f - (∫ s in Ioi t, w f s) = (∫ s in (0 : ℝ)..t, w f s) at hh
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hh).symm

/-- Vector FTC differentiates the explicit finite-interval formula at nonnegative times. -/
theorem hasDerivAt_interval_formula (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u • (R f - ∫ s in (0 : ℝ)..u, w f s))
      (P t (R f) - P t f) t := by
  have hw := HeatLaplaceResolvent.continuous_weighted μ p hp hn hmass hsym r C hu hc f
  have hi := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
    (hw.stronglyMeasurable.stronglyMeasurableAtFilter) hw.continuousAt
  have hd := (Real.hasDerivAt_exp t).smul ((hasDerivAt_const t (R f)).sub hi)
  have he : Real.exp t • w f t = P t f := by
    simp only [HeatLaplaceResolvent.weighted, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  change HasDerivAt (fun u : ℝ ↦ Real.exp u • (R f - ∫ s in (0 : ℝ)..u, w f s))
    (Real.exp t • (0 - w f t) + Real.exp t • (R f - ∫ s in (0 : ℝ)..t, w f s)) t at hd
  rw [zero_sub, smul_neg, he,
    ← evolution_resolvent_interval μ p hp hn hmass hsym r C hu hCK hc t ht f] at hd
  simpa only [neg_add_eq_sub] using hd

/-- Actual positive-time differentiation of the heat orbit on the genuine resolvent range. -/
theorem hasDerivAt_evolution_resolvent (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    HasDerivAt (fun u : ℝ ↦ P u (R f)) (P t (R f) - P t f) t := by
  have hd := hasDerivAt_interval_formula μ p hp hn hmass hsym r C hu hCK hc t ht.le f
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu'
  exact evolution_resolvent_interval μ p hp hn hmass hsym r C hu hCK hc u hu'.le f

/-- The same actual derivative holds within nonnegative times, including the time-zero boundary. -/
theorem hasDerivWithinAt_evolution_resolvent (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    HasDerivWithinAt (fun u : ℝ ↦ P u (R f)) (P t (R f) - P t f) (Ici 0) t := by
  have hd := hasDerivAt_interval_formula μ p hp hn hmass hsym r C hu hCK hc t ht f
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro u hu'
    exact evolution_resolvent_interval μ p hp hn hmass hsym r C hu hCK hc u hu' f
  · exact ht

/-- The actual right generator on a resolvent image is Rf-f, with no bounded-generator claim. -/
theorem hasDerivWithinAt_zero (f : Lp ℝ 2 μ) :
    HasDerivWithinAt (fun u : ℝ ↦ P u (R f)) (R f - f) (Ici 0) 0 := by
  simpa only [HeatL2Decay.evolution_zero, ContinuousLinearMap.id_apply] using
    hasDerivWithinAt_evolution_resolvent μ p hp hn hmass hsym r C hu hCK hc 0 le_rfl f

end BCCK.HeatResolventEvolution
