module

public import BCCK.HeatComplexEvolution
public import BCCK.HeatResolventRangeCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Actual original heat reconstruction from its bounded Laplace resolvent

Actual range derivatives and a nonnegative energy prove equality on the actual
resolvent range. Dense range then identifies the actual original complex heat
operators with the constructed continuous functions of the bounded resolvent.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatResolventReconstruction
open HeatResolventComplexification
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
local notation "P" => HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "Rr" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc
local notation "Q" => HeatResolventRangeCalculus.candidate μ p hp hn hmass hsym r C hu hc hCK
local notation "F" => HeatResolventRangeCalculus.candidateRange μ p hp hn hmass hsym r C hu hc hCK
local notation "G" => fun t : ℝ ↦ HeatResolventRangeCalculus.calculus
  μ p hp hn hmass hsym r C hu hc hCK (HeatResolventRangeCalculus.derivativeMultiplier t)

/-- Actual difference of the original and CFC range trajectories. -/
def error (f : H) (t : ℝ) : H := P t (R f) - F t f

/-- Actual derivative value of the two range trajectories. -/
def errorDerivative (f : H) (t : ℝ) : H := P t (R f) - P t f - G t f

/-- Both proved genuine range derivatives give the genuine error derivative. -/
theorem hasDerivAt_error (f : H) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (error μ p hp hn hmass hsym r C hu hc hCK f)
      (errorDerivative μ p hp hn hmass hsym r C hu hc hCK f t) t := by
  have ha := HeatComplexEvolution.hasDerivAt_evolution_resolvent
    μ p hp hn hmass hsym r C hu hc hCK t ht f
  have hq := ((ContinuousLinearMap.apply ℂ H f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (HeatResolventRangeCalculus.hasDerivAt_candidateRange μ p hp hn hmass hsym r C hu hc hCK t ht)
  exact ha.sub hq

/-- Actual commutation and the actual CFC algebra give the resolvent-weighted error equation. -/
theorem resolvent_errorDerivative (f : H) (t : ℝ) (ht : 0 ≤ t) :
    R (errorDerivative μ p hp hn hmass hsym r C hu hc hCK f t) =
      (R - 1) (error μ p hp hn hmass hsym r C hu hc hCK f t) := by
  have he := HeatComplexEvolution.evolution_resolvent_comm
    μ p hp hn hmass hsym r C hu hc hCK t ht f
  have hq := congrArg (fun T : H →L[ℂ] H ↦ T f)
    (HeatResolventRangeCalculus.resolvent_mul_derivative μ p hp hn hmass hsym r C hu hc hCK t)
  change R (G t f) = (R - 1) (F t f) at hq
  simp only [errorDerivative, error, map_sub, hq, ← he,
    sub_apply, one_apply_eq_self]

/-- The actual two range trajectories coincide initially. -/
@[simp] theorem error_zero (f : H) : error μ p hp hn hmass hsym r C hu hc hCK f 0 = 0 := by
  simp only [error, HeatComplexEvolution.evolution_zero, ContinuousLinearMap.id_apply,
    HeatResolventRangeCalculus.candidateRange_zero, sub_self]

/-- The actual error is continuous on the genuine nonnegative-time domain. -/
theorem continuousOn_error (f : H) :
    ContinuousOn (error μ p hp hn hmass hsym r C hu hc hCK f) (Ici (0 : ℝ)) := by
  have ha := HeatComplexEvolution.continuous_orbit μ p hp hn hmass hsym r C hu hc (R f)
  apply ha.continuousOn.sub
  intro t ht
  by_cases ht₀ : t = 0
  · subst t
    exact ((ContinuousLinearMap.apply ℂ H f).continuous.continuousAt.comp_continuousWithinAt
      (HeatResolventRangeCalculus.continuousWithinAt_candidateRange_zero
        μ p hp hn hmass hsym r C hu hc hCK))
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht₀)
    exact ((ContinuousLinearMap.apply ℂ H f).continuous.continuousAt.comp
      (HeatResolventRangeCalculus.hasDerivAt_candidateRange
        μ p hp hn hmass hsym r C hu hc hCK t htpos).continuousAt).continuousWithinAt

/-- The actual positive resolvent energy of the error. -/
def energy (f : H) (t : ℝ) : ℝ :=
  (inner ℂ (error μ p hp hn hmass hsym r C hu hc hCK f t)
    (R (error μ p hp hn hmass hsym r C hu hc hCK f t))).re

/-- Actual resolvent energy is nonnegative. -/
theorem energy_nonneg (f : H) (t : ℝ) :
    0 ≤ energy μ p hp hn hmass hsym r C hu hc hCK f t := by
  exact (HeatResolventComplexification.isPositive_operator
    μ p hp hn hmass hsym r C hu hc hCK).re_inner_nonneg_right _

/-- The actual bounded resolvent contraction bounds energy by the original squared norm. -/
theorem energy_le_norm_sq (f : H) (t : ℝ) :
    energy μ p hp hn hmass hsym r C hu hc hCK f t ≤
      ‖error μ p hp hn hmass hsym r C hu hc hCK f t‖ ^ 2 := by
  let z := error μ p hp hn hmass hsym r C hu hc hCK f t
  calc
    _ ≤ ‖inner ℂ z (R z)‖ := Complex.re_le_norm _
    _ ≤ ‖z‖ * ‖R z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left
      (HeatResolventComplexification.norm_operator_apply_le μ p hp hn hmass hsym r C hu hc z)
      (norm_nonneg _)
    _ = _ := (pow_two _).symm

/-- The actual energy is continuous through time zero. -/
theorem continuousOn_energy (f : H) :
    ContinuousOn (energy μ p hp hn hmass hsym r C hu hc hCK f) (Ici (0 : ℝ)) := by
  have hz := continuousOn_error μ p hp hn hmass hsym r C hu hc hCK f
  exact Complex.continuous_re.comp_continuousOn
    (hz.inner ((R).continuous.comp_continuousOn hz))

/-- Genuine differentiation of the actual error gives the exact real energy derivative. -/
theorem hasDerivAt_energy (f : H) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (energy μ p hp hn hmass hsym r C hu hc hCK f)
      (2 * (energy μ p hp hn hmass hsym r C hu hc hCK f t -
        ‖error μ p hp hn hmass hsym r C hu hc hCK f t‖ ^ 2)) t := by
  let z := error μ p hp hn hmass hsym r C hu hc hCK f t
  let dz := errorDerivative μ p hp hn hmass hsym r C hu hc hCK f t
  have hz := hasDerivAt_error μ p hp hn hmass hsym r C hu hc hCK f t ht
  have hr := ((R).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hz
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz.inner ℂ hr)
  have he : R dz = R z - z := by
    have hh := resolvent_errorDerivative μ p hp hn hmass hsym r C hu hc hCK f t ht.le
    simpa only [sub_apply, one_apply_eq_self] using hh
  have hs := HeatResolventComplexification.inner_operator μ p hp hn hmass hsym r C hu hc dz z
  have hn : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  have hsym : (inner ℂ (R z) z).re = (inner ℂ z (R z)).re := inner_re_symm (𝕜 := ℂ) (R z) z
  convert hd using 1
  · rfl
  · change 2 * ((inner ℂ z (R z)).re - ‖z‖ ^ 2) =
      (inner ℂ z (R dz) + inner ℂ dz (R z)).re
    rw [← hs, he, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re,
      Complex.sub_re, hn, hsym]
    ring

include hCK in
/-- Strict zero of the complex energy is derived from the two actual real positive forms. -/
theorem eq_zero_of_resolvent_energy (z : H) (hz : (inner ℂ z (R z)).re = 0) : z = 0 := by
  have he : (inner ℂ (R z) z).re = 0 := (inner_re_symm (𝕜 := ℂ) (R z) z).trans hz
  rw [HeatResolventComplexification.re_inner_operator] at he
  have hr := HeatLaplaceResolvent.inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc
    (realPart μ z)
  have hi := HeatLaplaceResolvent.inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc
    (imagPart μ z)
  have hzr : inner ℝ (realPart μ z) (Rr (realPart μ z)) = 0 := by
    rw [real_inner_comm] at hr hi ⊢
    linarith
  have hzi : inner ℝ (imagPart μ z) (Rr (imagPart μ z)) = 0 := by
    rw [real_inner_comm] at hr hi ⊢
    linarith
  have hreal := HeatLaplaceResolvent.eq_zero_of_inner_operator_eq_zero
    μ p hp hn hmass hsym r C hu hCK hc (realPart μ z) hzr
  have himag := HeatLaplaceResolvent.eq_zero_of_inner_operator_eq_zero
    μ p hp hn hmass hsym r C hu hCK hc (imagPart μ z) hzi
  rw [decomposition μ z, hreal, himag, map_zero, smul_zero, add_zero]

/-- The genuine energy derivative and contraction make actual error energy antitone. -/
theorem antitoneOn_energy (f : H) :
    AntitoneOn (energy μ p hp hn hmass hsym r C hu hc hCK f) (Ici (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuousOn_energy μ p hp hn hmass hsym r C hu hc hCK f)
  · rw [interior_Ici]
    intro t ht
    have hd := hasDerivAt_energy μ p hp hn hmass hsym r C hu hc hCK f t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    have htpos : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    rw [(hasDerivAt_energy μ p hp hn hmass hsym r C hu hc hCK f t htpos).deriv]
    have hb := energy_le_norm_sq μ p hp hn hmass hsym r C hu hc hCK f t
    linarith

/-- Initial zero, nonnegativity and the actual energy derivative force zero energy for all time. -/
theorem energy_eq_zero (f : H) (t : ℝ) (ht : 0 ≤ t) :
    energy μ p hp hn hmass hsym r C hu hc hCK f t = 0 := by
  have he : energy μ p hp hn hmass hsym r C hu hc hCK f 0 = 0 := by
    simp only [energy, error_zero, map_zero, inner_zero_left, Complex.zero_re]
  have hle := antitoneOn_energy μ p hp hn hmass hsym r C hu hc hCK f le_rfl ht ht
  rw [he] at hle
  exact le_antisymm hle (energy_nonneg μ p hp hn hmass hsym r C hu hc hCK f t)

/-- Strict energy zero identifies the actual original and CFC range trajectories. -/
theorem evolution_resolvent_eq_candidateRange (f : H) (t : ℝ) (ht : 0 ≤ t) :
    P t (R f) = F t f := by
  apply sub_eq_zero.mp
  exact eq_zero_of_resolvent_energy μ p hp hn hmass hsym r C hu hc hCK
    (error μ p hp hn hmass hsym r C hu hc hCK f t)
    (energy_eq_zero μ p hp hn hmass hsym r C hu hc hCK f t ht)

/-- Dense actual resolvent range and continuity identify original heat with its CFC candidate. -/
theorem evolution_eq_candidate (t : ℝ) (ht : 0 ≤ t) : P t = Q t := by
  have hEq : (P t : H → H) = (Q t : H → H) := by
    apply Continuous.ext_on
      (HeatComplexEvolution.denseRange_resolvent μ p hp hn hmass hsym r C hu hc hCK)
      (P t).continuous (Q t).continuous
    intro u hu'
    obtain ⟨f, rfl⟩ := hu'
    rw [evolution_resolvent_eq_candidateRange μ p hp hn hmass hsym r C hu hc hCK f t ht,
      HeatResolventRangeCalculus.candidateRange_eq_right]
    rfl
  exact DFunLike.coe_injective hEq

/-- Exact original real heat compatibility with the reconstructed bounded-resolvent calculus. -/
theorem ofReal_evolution_eq_candidate (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    ofReal μ (HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f) = Q t (ofReal μ f) := by
  rw [← evolution_eq_candidate μ p hp hn hmass hsym r C hu hc hCK t ht,
    HeatComplexEvolution.evolution_ofReal]

end BCCK.HeatResolventReconstruction
