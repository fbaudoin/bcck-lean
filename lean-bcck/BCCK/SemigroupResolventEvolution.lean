module

public import BCCK.SymmetricSemigroupResolvent
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Actual semigroup evolution of its vectorwise Laplace resolvent

The genuine semigroup law and actual vector integrability prove commutation,
the shifted Laplace tail formula and FTC derivatives on the true resolvent
range. Right differentiation at zero uses the actual zero-time identity.
No original generator boundedness, operator-norm Bochner integration or
supplied resolvent-domain conclusion is assumed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupResolventEvolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "w" => SymmetricSemigroupResolvent.weighted T

include hc hcon hadd
/-- Every fixed actual heat operator commutes with the genuine vectorwise resolvent integral. -/
theorem evolution_resolvent_comm (t : ℝ) (ht : 0 ≤ t) (f : H) :
    P t (R f) = R (P t f) := by
  change P t (∫ s in Ioi (0 : ℝ), w f s) =
    ∫ s in Ioi (0 : ℝ), w (P t f) s
  rw [← (P t).integral_comp_comm
    (SymmetricSemigroupResolvent.integrable_weighted T hc hcon f)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [SymmetricSemigroupResolvent.weighted]
  rw [map_smul]
  congr 1
  have hts := congrArg (fun T : H →L[ℝ] H ↦ T f)
    (SourceSemigroupKernelSymmetry.extend_comp T hadd t s ht hs.le)
  have hst := congrArg (fun T : H →L[ℝ] H ↦ T f)
    (SourceSemigroupKernelSymmetry.extend_comp T hadd s t hs.le ht)
  change P t (P s f) = _ at hts
  change P s (P t f) = _ at hst
  rw [hts, hst, add_comm t s]

/-- Fixed-time actual heat action under the weighted integral composes by literal CK. -/
theorem evolution_resolvent_integral (t : ℝ) (ht : 0 ≤ t) (f : H) :
    P t (R f) = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • P (t + s) f := by
  change P t (∫ s in Ioi (0 : ℝ), w f s) = _
  rw [← (P t).integral_comp_comm
    (SymmetricSemigroupResolvent.integrable_weighted T hc hcon f)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [SymmetricSemigroupResolvent.weighted]
  rw [map_smul]
  congr 1
  exact congrArg (fun T : H →L[ℝ] H ↦ T f)
    (SourceSemigroupKernelSymmetry.extend_comp T hadd t s ht hs.le)

omit hc hcon hadd [CompleteSpace H] in
/-- Translating the actual weighted time integral preserves its positive-time tail. -/
theorem weighted_integral_shift (t : ℝ) (f : H) :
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
theorem evolution_resolvent_tail (t : ℝ) (ht : 0 ≤ t) (f : H) :
    P t (R f) = Real.exp t • ∫ s in Ioi t, w f s := by
  rw [evolution_resolvent_integral T hc hcon hadd t ht f,
    ← weighted_integral_shift T t f, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _hs
  dsimp only [SymmetricSemigroupResolvent.weighted]
  rw [smul_smul, ← Real.exp_add]
  have he : t + -(t + s) = -s := by ring
  rw [he]

omit hadd [CompleteSpace H] in
/-- The tail is genuinely integrable, by restriction of the actual positive-time vector integral. -/
theorem integrable_weighted_tail (t : ℝ) (ht : 0 ≤ t) (f : H) :
    IntegrableOn (w f) (Ioi t) :=
  (SymmetricSemigroupResolvent.integrable_weighted T hc hcon f).mono_set
    (Ioi_subset_Ioi ht)

/-- Actual finite-interval formula, convenient for vector differentiation. -/
theorem evolution_resolvent_interval (t : ℝ) (ht : 0 ≤ t) (f : H) :
    P t (R f) = Real.exp t • (R f - ∫ s in (0 : ℝ)..t, w f s) := by
  rw [evolution_resolvent_tail T hc hcon hadd t ht f]
  congr 1
  have hh := intervalIntegral.integral_Ioi_sub_Ioi
    (SymmetricSemigroupResolvent.integrable_weighted T hc hcon f) ht
  change R f - (∫ s in Ioi t, w f s) = (∫ s in (0 : ℝ)..t, w f s) at hh
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hh).symm

/-- Vector FTC differentiates the explicit finite-interval formula at nonnegative times. -/
theorem hasDerivAt_interval_formula (t : ℝ) (ht : 0 ≤ t) (f : H) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u • (R f - ∫ s in (0 : ℝ)..u, w f s))
      (P t (R f) - P t f) t := by
  have hw := SymmetricSemigroupResolvent.continuous_weighted T hc f
  have hi := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
    (hw.stronglyMeasurable.stronglyMeasurableAtFilter) hw.continuousAt
  have hd := (Real.hasDerivAt_exp t).smul ((hasDerivAt_const t (R f)).sub hi)
  have he : Real.exp t • w f t = P t f := by
    simp only [SymmetricSemigroupResolvent.weighted, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  change HasDerivAt (fun u : ℝ ↦ Real.exp u • (R f - ∫ s in (0 : ℝ)..u, w f s))
    (Real.exp t • (0 - w f t) + Real.exp t • (R f - ∫ s in (0 : ℝ)..t, w f s)) t at hd
  rw [zero_sub, smul_neg, he,
    ← evolution_resolvent_interval T hc hcon hadd t ht f] at hd
  simpa only [neg_add_eq_sub] using hd

/-- Actual positive-time differentiation of the heat orbit on the genuine resolvent range. -/
theorem hasDerivAt_evolution_resolvent (t : ℝ) (ht : 0 < t) (f : H) :
    HasDerivAt (fun u : ℝ ↦ P u (R f)) (P t (R f) - P t f) t := by
  have hd := hasDerivAt_interval_formula T hc hcon hadd t ht.le f
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu'
  exact evolution_resolvent_interval T hc hcon hadd u hu'.le f

/-- The same actual derivative holds within nonnegative times, including the time-zero boundary. -/
theorem hasDerivWithinAt_evolution_resolvent (t : ℝ) (ht : 0 ≤ t) (f : H) :
    HasDerivWithinAt (fun u : ℝ ↦ P u (R f)) (P t (R f) - P t f) (Ici 0) t := by
  have hd := hasDerivAt_interval_formula T hc hcon hadd t ht f
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro u hu'
    exact evolution_resolvent_interval T hc hcon hadd u hu' f
  · exact ht

include hzero in
/-- The actual right generator on a resolvent image is Rf-f, with no bounded-generator claim. -/
theorem hasDerivWithinAt_zero (f : H) :
    HasDerivWithinAt (fun u : ℝ ↦ P u (R f)) (R f - f) (Ici 0) 0 := by
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using hzero
  simpa only [hz, ContinuousLinearMap.id_apply] using
    hasDerivWithinAt_evolution_resolvent T hc hcon hadd 0 le_rfl f


end BCCK.SemigroupResolventEvolution
