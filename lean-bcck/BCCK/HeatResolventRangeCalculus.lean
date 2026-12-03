module

public import BCCK.HeatResolventComplexification
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Continuous range multipliers for the actual bounded heat resolvent

Positive-time multipliers extend continuously at zero resolvent frequency.
The range multiplier has genuine uniform time-zero control and a derivative
in the normed continuous-function space, established by actual vector FTC.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatResolventRangeCalculus

/-- The original compact resolvent coordinate interval. -/
abbrev Coordinate := Icc (0 : ℝ) 1

/-- The actual continuous coordinate function. -/
def coordinate : C(Coordinate, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Joint positive-time multiplier with the genuine smooth zero extension at frequency zero. -/
def positivePhi : C(Ioi (0 : ℝ) × Coordinate, ℝ) where
  toFun q := Real.exp q.1.val * expNegInvGlue (q.2.val / q.1.val)
  continuous_toFun := (Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((expNegInvGlue.contDiff (n := 1)).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).div
        (continuous_subtype_val.comp continuous_fst) (fun q ↦ ne_of_gt q.1.property)))

/-- Genuine continuous frequency multiplier at positive time, with identity at nonpositive time. -/
def phi (t : ℝ) : C(Coordinate, ℝ) :=
  if ht : 0 < t then positivePhi.curry ⟨t, ht⟩ else 1

/-- Exact literal scalar heat multiplier on positive resolvent frequencies. -/
theorem phi_apply_pos (t : ℝ) (ht : 0 < t) (ρ : Coordinate) (hρ : 0 < (ρ : ℝ)) :
    phi t ρ = Real.exp (-t * ((ρ : ℝ)⁻¹ - 1)) := by
  simp only [phi, dite_eq_left ht, ContinuousMap.curry_apply, positivePhi,
    ContinuousMap.coe_mk, expNegInvGlue, not_le.mpr (div_pos hρ ht), ite_false]
  rw [← Real.exp_add, inv_div, div_eq_mul_inv]
  congr 1
  ring

/-- The positive-time scalar multiplier is exactly zero at zero resolvent frequency. -/
theorem phi_apply_zero (t : ℝ) (ht : 0 < t) (ρ : Coordinate) (hρ : (ρ : ℝ) = 0) :
    phi t ρ = 0 := by
  simp only [phi, dite_eq_left ht, ContinuousMap.curry_apply, positivePhi,
    ContinuousMap.coe_mk, hρ, zero_div, expNegInvGlue.zero, mul_zero]

/-- The time-zero multiplier is the genuine identity function, including at frequency zero. -/
@[simp] theorem phi_zero : phi 0 = 1 := by simp only [phi, lt_self_iff_false, dite_false]

/-- Positive-time heat multipliers lie between zero and one on the entire compact interval. -/
theorem phi_bounds (t : ℝ) (ht : 0 ≤ t) (ρ : Coordinate) : 0 ≤ phi t ρ ∧ phi t ρ ≤ 1 := by
  by_cases ht' : 0 < t
  · by_cases hρ : (ρ : ℝ) = 0
    · rw [phi_apply_zero t ht' ρ hρ]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [phi_apply_pos t ht' ρ (lt_of_le_of_ne ρ.property.1 (Ne.symm hρ))]
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      have hi : 1 ≤ (ρ : ℝ)⁻¹ := (one_le_inv₀
        (lt_of_le_of_ne ρ.property.1 (Ne.symm hρ))).mpr ρ.property.2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sub_nonneg.mpr hi)
  · have he : t = 0 := le_antisymm (not_lt.mp ht') ht
    simp only [he, phi_zero, ContinuousMap.one_apply, zero_le_one, le_refl, and_self]

/-- The original continuous heat multiplier has supremum norm at most one. -/
theorem norm_phi_le_one (t : ℝ) (ht : 0 ≤ t) : ‖phi t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_bounds t ht ρ).1]
  exact (phi_bounds t ht ρ).2

/-- Actual range multiplier F_t(ρ)=ρ phi_t(ρ). -/
def rangeMultiplier (t : ℝ) : C(Coordinate, ℝ) := coordinate * phi t

/-- Actual positive-time derivative multiplier G_t(ρ)=(ρ-1) phi_t(ρ). -/
def derivativeMultiplier (t : ℝ) : C(Coordinate, ℝ) := (coordinate - 1) * phi t

/-- Uniform time-zero control, before applying any operator calculus. -/
theorem rangeMultiplier_sub_coordinate_bound (t : ℝ) (ht : 0 ≤ t) (ρ : Coordinate) :
    ‖rangeMultiplier t ρ - coordinate ρ‖ ≤ t := by
  have hb := phi_bounds t ht ρ
  have hn : (ρ : ℝ) * phi t ρ - (ρ : ℝ) ≤ 0 := by nlinarith [ρ.property.1]
  simp only [rangeMultiplier, ContinuousMap.mul_apply, coordinate, ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs, abs_of_nonpos hn]
  by_cases ht' : 0 < t
  · by_cases hρ : (ρ : ℝ) = 0
    · simp only [hρ, zero_mul, sub_self, neg_zero]
      exact ht
    · have hp : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hρ)
      rw [phi_apply_pos t ht' ρ hp]
      have he := Real.add_one_le_exp (-t * ((ρ : ℝ)⁻¹ - 1))
      have hc : (ρ : ℝ) * ((ρ : ℝ)⁻¹ - 1) = 1 - (ρ : ℝ) := by
        rw [mul_sub, mul_inv_cancel₀ hρ, mul_one]
      have hm := mul_le_mul_of_nonneg_left he ρ.property.1
      nlinarith [mul_nonneg ht ρ.property.1]
  · have he : t = 0 := le_antisymm (not_lt.mp ht') ht
    simp only [he, phi_zero, ContinuousMap.one_apply, mul_one, sub_self, neg_zero, le_refl]

/-- Exact supremum-norm time-zero bound on the original continuous-map space. -/
theorem norm_rangeMultiplier_sub_coordinate (t : ℝ) (ht : 0 ≤ t) :
    ‖rangeMultiplier t - coordinate‖ ≤ t := by
  apply (ContinuousMap.norm_le _ ht).mpr
  intro ρ
  exact rangeMultiplier_sub_coordinate_bound t ht ρ

/-- Positive-time joint continuity gives actual norm continuity of the continuous-map family. -/
theorem continuousOn_phi : ContinuousOn phi (Ioi (0 : ℝ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (Ioi (0 : ℝ)).domRestrict phi = positivePhi.curry := by
    funext t
    dsimp only [Set.domRestrict, phi]
    split_ifs with ht
    · rfl
    · exact (ht t.property).elim
  rw [he]
  exact positivePhi.curry.continuous

/-- The range multipliers are norm-continuous at every positive time. -/
theorem continuousOn_rangeMultiplier : ContinuousOn rangeMultiplier (Ioi (0 : ℝ)) :=
  continuousOn_const.mul continuousOn_phi

/-- The derivative multipliers are genuinely norm-continuous at positive time. -/
theorem continuousOn_derivativeMultiplier :
    ContinuousOn derivativeMultiplier (Ioi (0 : ℝ)) := continuousOn_const.mul continuousOn_phi

/-- Literal scalar time derivative of the actual range multiplier, including frequency zero. -/
theorem hasDerivAt_rangeMultiplier_apply (t : ℝ) (ht : 0 < t) (ρ : Coordinate) :
    HasDerivAt (fun s : ℝ ↦ rangeMultiplier s ρ) (derivativeMultiplier t ρ) t := by
  by_cases hρ : (ρ : ℝ) = 0
  · have he : (fun s : ℝ ↦ rangeMultiplier s ρ) = fun _ ↦ 0 := by
      funext s
      simp only [rangeMultiplier, ContinuousMap.mul_apply, coordinate, ContinuousMap.coe_mk,
        hρ, zero_mul]
    rw [he]
    have hg : derivativeMultiplier t ρ = 0 := by
      simp only [derivativeMultiplier, ContinuousMap.mul_apply, phi_apply_zero t ht ρ hρ,
        mul_zero]
    rw [hg]
    exact hasDerivAt_const t 0
  · have hp : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hρ)
    have hd := (((hasDerivAt_id t).neg.mul_const ((ρ : ℝ)⁻¹ - 1)).exp).const_mul (ρ : ℝ)
    have he : (ρ : ℝ) * (-( (ρ : ℝ)⁻¹ - 1) *
        Real.exp (-t * ((ρ : ℝ)⁻¹ - 1))) = derivativeMultiplier t ρ := by
      simp only [derivativeMultiplier, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        coordinate, ContinuousMap.coe_mk, ContinuousMap.one_apply, phi_apply_pos t ht ρ hp]
      field_simp
      ring
    simp only [Pi.neg_apply, id_eq] at hd
    have hd' : HasDerivAt (fun s : ℝ ↦ (ρ : ℝ) * Real.exp (-s * ((ρ : ℝ)⁻¹ - 1)))
        (derivativeMultiplier t ρ) t := by
      convert hd using 1
      rw [← he]
      ring
    apply hd'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp only [rangeMultiplier, ContinuousMap.mul_apply, coordinate, ContinuousMap.coe_mk,
      phi_apply_pos s hs ρ hp]

/-- Actual finite-interval integrability of the derivative family in supremum norm. -/
theorem intervalIntegrable_derivativeMultiplier (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable derivativeMultiplier volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_derivativeMultiplier.mono
  intro s hs
  exact lt_of_lt_of_le (lt_min ha hb) hs.1

/-- Scalar FTC and bounded evaluation identify the actual continuous-map integral. -/
theorem rangeMultiplier_eq_add_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rangeMultiplier b = rangeMultiplier a + ∫ s in a..b, derivativeMultiplier s := by
  apply ContinuousMap.ext
  intro ρ
  have hi := intervalIntegrable_derivativeMultiplier a b ha hb
  have he := (ContinuousMap.evalCLM ℝ ρ).intervalIntegral_comp_comm hi
  change (∫ s in a..b, derivativeMultiplier s ρ) = (∫ s in a..b, derivativeMultiplier s) ρ at he
  have hsi : IntervalIntegrable (fun s ↦ derivativeMultiplier s ρ) volume a b := by
    constructor
    · have hh := (ContinuousMap.evalCLM ℝ ρ : C(Coordinate, ℝ) →L[ℝ] ℝ).integrable_comp hi.1
      exact hh
    · have hh := (ContinuousMap.evalCLM ℝ ρ : C(Coordinate, ℝ) →L[ℝ] ℝ).integrable_comp hi.2
      exact hh
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s h ↦ hasDerivAt_rangeMultiplier_apply s
      (lt_of_lt_of_le (lt_min ha hb) h.1) ρ)
    hsi
  simp only [ContinuousMap.add_apply]
  rw [← he, hs]
  abel

/-- Genuine norm derivative in C([0,1]), obtained by vector FTC rather than point evaluation. -/
theorem hasDerivAt_rangeMultiplier (t : ℝ) (ht : 0 < t) :
    HasDerivAt rangeMultiplier (derivativeMultiplier t) t := by
  have ha : 0 < t / 2 := half_pos ht
  have hi := intervalIntegrable_derivativeMultiplier (t / 2) t ha ht
  have hc := continuousOn_derivativeMultiplier.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hd₀ := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi continuousOn_derivativeMultiplier t ht) hc
  have hd := hd₀.const_add (rangeMultiplier (t / 2))
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact rangeMultiplier_eq_add_integral (t / 2) s ha hs

/-- Actual time-zero range multiplier is the original coordinate, including zero frequency. -/
@[simp] theorem rangeMultiplier_zero : rangeMultiplier 0 = coordinate := by
  simp only [rangeMultiplier, phi_zero, mul_one]

/-- The uniform bound gives actual supremum-norm continuity at zero from nonnegative times. -/
theorem continuousWithinAt_rangeMultiplier_zero :
    ContinuousWithinAt rangeMultiplier (Ici (0 : ℝ)) 0 := by
  rw [ContinuousWithinAt, rangeMultiplier_zero]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun t ↦ norm_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_rangeMultiplier_sub_coordinate t ht
  · exact tendsto_id.mono_left inf_le_left

/-- Exact continuous-function algebra behind the bounded-resolvent range differential identity. -/
theorem coordinate_mul_derivativeMultiplier (t : ℝ) :
    coordinate * derivativeMultiplier t = (coordinate - 1) * rangeMultiplier t := by
  simp only [derivativeMultiplier, rangeMultiplier]
  ring

section ActualResolvent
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
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H →L[ℂ] H)
local instance : NormedAlgebra ℝ (H →L[ℂ] H) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
local instance : StarModule ℝ (H →L[ℂ] H) where
  star_smul a T := by
    change star ((a : ℂ) • T) = (a : ℂ) • star T
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

local instance : IsometricContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := H →L[ℂ] H)

include hCK
/-- The spectrum of the actual bounded complex resolvent is genuinely contained in [0,1]. -/
theorem spectrum_subset_coordinate : spectrum ℝ R ⊆ Icc (0 : ℝ) 1 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [spectrum.of_subsingleton]
    exact empty_subset _
  intro ρ hρ
  have hs := (HeatResolventComplexification.isPositive_operator
    μ p hp hn hmass hsym r C hu hc hCK).spectrumRestricts
  have hpρ : 0 ≤ ρ := (SpectrumRestricts.nnreal_iff.mp hs) ρ hρ
  refine ⟨hpρ, ?_⟩
  have hb := spectrum.norm_le_norm_of_mem hρ
  rw [Real.norm_eq_abs, abs_of_nonneg hpρ] at hb
  exact hb.trans (HeatResolventComplexification.norm_operator_le μ p hp hn hmass hsym r C hu hc)

/-- Actual continuous algebra calculus of the proved bounded original resolvent on [0,1]. -/
def calculusHom : C(Coordinate, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  cfcHomSuperset (HeatResolventComplexification.isSelfAdjoint_operator
    μ p hp hn hmass hsym r C hu hc)
    (spectrum_subset_coordinate μ p hp hn hmass hsym r C hu hc hCK)

/-- The actual fixed CFC is a bounded real-linear map on the genuine continuous-function space. -/
def calculus : C(Coordinate, ℝ) →L[ℝ] (H →L[ℂ] H) where
  __ := (calculusHom μ p hp hn hmass hsym r C hu hc hCK).toLinearMap
  cont := cfcHomSuperset_continuous
    (HeatResolventComplexification.isSelfAdjoint_operator μ p hp hn hmass hsym r C hu hc)
    (spectrum_subset_coordinate μ p hp hn hmass hsym r C hu hc hCK)

/-- The actual continuous coordinate maps back to the actual original bounded resolvent. -/
theorem calculus_coordinate : calculus μ p hp hn hmass hsym r C hu hc hCK coordinate = R :=
  cfcHomSuperset_id (HeatResolventComplexification.isSelfAdjoint_operator
    μ p hp hn hmass hsym r C hu hc)
    (spectrum_subset_coordinate μ p hp hn hmass hsym r C hu hc hCK)

/-- Actual compact-spectrum CFC does not enlarge the original supremum norm. -/
theorem norm_calculus_le (f : C(Coordinate, ℝ)) :
    ‖calculus μ p hp hn hmass hsym r C hu hc hCK f‖ ≤ ‖f‖ := by
  let : CompactSpace (spectrum ℝ R) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum R)
  let inclusion : C(spectrum ℝ R, Coordinate) :=
    ⟨fun ρ ↦ ⟨(ρ : ℝ), spectrum_subset_coordinate μ p hp hn hmass hsym r C hu hc hCK ρ.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  change ‖cfcHom (HeatResolventComplexification.isSelfAdjoint_operator
    μ p hp hn hmass hsym r C hu hc) (f.comp inclusion)‖ ≤ ‖f‖
  rw [norm_cfcHom R (f.comp inclusion)
    (HeatResolventComplexification.isSelfAdjoint_operator μ p hp hn hmass hsym r C hu hc)]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro ρ
  exact f.norm_coe_le_norm (inclusion ρ)

/-- The positive-time heat function of the actual bounded resolvent. -/
def candidate (t : ℝ) : H →L[ℂ] H := calculus μ p hp hn hmass hsym r C hu hc hCK (phi t)

/-- The actual time-zero candidate is the original identity operator. -/
@[simp] theorem candidate_zero : candidate μ p hp hn hmass hsym r C hu hc hCK 0 = 1 := by
  change calculusHom μ p hp hn hmass hsym r C hu hc hCK (phi 0) = 1
  rw [phi_zero, map_one]

/-- The genuine range multiplier of the actual bounded resolvent. -/
def candidateRange (t : ℝ) : H →L[ℂ] H :=
  calculus μ p hp hn hmass hsym r C hu hc hCK (rangeMultiplier t)

/-- The actual bounded-resolvent candidates contract at every nonnegative time. -/
theorem norm_candidate_le_one (t : ℝ) (ht : 0 ≤ t) :
    ‖candidate μ p hp hn hmass hsym r C hu hc hCK t‖ ≤ 1 :=
  (norm_calculus_le μ p hp hn hmass hsym r C hu hc hCK _).trans (norm_phi_le_one t ht)

/-- Actual CFC multiplication identifies the constructed range multiplier with R times candidate. -/
theorem candidateRange_eq (t : ℝ) :
    candidateRange μ p hp hn hmass hsym r C hu hc hCK t =
      R * candidate μ p hp hn hmass hsym r C hu hc hCK t := by
  change calculusHom μ p hp hn hmass hsym r C hu hc hCK (coordinate * phi t) = _
  rw [map_mul]
  rw [← calculus_coordinate μ p hp hn hmass hsym r C hu hc hCK]
  rfl

/-- Actual operator-norm derivative of Q_t R at every strictly positive time. -/
theorem hasDerivAt_candidateRange (t : ℝ) (ht : 0 < t) :
    HasDerivAt (candidateRange μ p hp hn hmass hsym r C hu hc hCK)
      (calculus μ p hp hn hmass hsym r C hu hc hCK (derivativeMultiplier t)) t :=
  (calculus μ p hp hn hmass hsym r C hu hc hCK).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_rangeMultiplier t ht)

/-- Uniform coordinate control gives actual operator-norm range continuity at zero. -/
theorem continuousWithinAt_candidateRange_zero :
    ContinuousWithinAt (candidateRange μ p hp hn hmass hsym r C hu hc hCK) (Ici 0) 0 :=
  (calculus μ p hp hn hmass hsym r C hu hc hCK).continuous.continuousAt.comp_continuousWithinAt
    continuousWithinAt_rangeMultiplier_zero

/-- The actual time-zero range operator is the actual resolvent. -/
@[simp] theorem candidateRange_zero :
    candidateRange μ p hp hn hmass hsym r C hu hc hCK 0 = R := by
  rw [candidateRange, rangeMultiplier_zero, calculus_coordinate]

/-- Exact operator-norm time-zero range bound for the actual original bounded resolvent. -/
theorem norm_candidateRange_sub_resolvent (t : ℝ) (ht : 0 ≤ t) :
    ‖candidateRange μ p hp hn hmass hsym r C hu hc hCK t - R‖ ≤ t := by
  rw [← calculus_coordinate μ p hp hn hmass hsym r C hu hc hCK, candidateRange, ← map_sub]
  exact (norm_calculus_le μ p hp hn hmass hsym r C hu hc hCK _).trans
    (norm_rangeMultiplier_sub_coordinate t ht)

/-- Actual CFC multiplication gives R times the derivative equal to (R-I) times the range orbit. -/
theorem resolvent_mul_derivative (t : ℝ) :
    R * calculus μ p hp hn hmass hsym r C hu hc hCK (derivativeMultiplier t) =
      (R - 1) * candidateRange μ p hp hn hmass hsym r C hu hc hCK t := by
  have he := congrArg (calculusHom μ p hp hn hmass hsym r C hu hc hCK)
    (coordinate_mul_derivativeMultiplier t)
  simp only [map_mul, map_sub, map_one] at he
  rw [← calculus_coordinate μ p hp hn hmass hsym r C hu hc hCK]
  exact he

/-- The range multiplier is equally the actual candidate acting on R, by genuine CFC commutation. -/
theorem candidateRange_eq_right (t : ℝ) :
    candidateRange μ p hp hn hmass hsym r C hu hc hCK t =
      candidate μ p hp hn hmass hsym r C hu hc hCK t * R := by
  change calculusHom μ p hp hn hmass hsym r C hu hc hCK (coordinate * phi t) = _
  rw [mul_comm coordinate, map_mul]
  rw [← calculus_coordinate μ p hp hn hmass hsym r C hu hc hCK]
  rfl

end ActualResolvent

end BCCK.HeatResolventRangeCalculus
