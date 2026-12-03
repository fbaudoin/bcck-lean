module

public import BCCK.HeatResolventRangeCalculus
public import PAM.PositivePowerInverse

/-! # Actual finite scalar measure on the original resolvent coordinate interval

The actual scalar spectral measure of the proved bounded complex resolvent is
pushed through its proved spectrum inclusion into [0,1]. Exact CFC norm moments
and the original real-line measure are preserved. No common unitary model or
unbounded-generator domain theorem is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BCCK.ResolventSpectralMeasure
open HeatResolventRangeCalculus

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
local notation "hR" => HeatResolventComplexification.isSelfAdjoint_operator
  μ p hp hn hmass hsym r C hu hc

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H →L[ℂ] H)
local instance : NormedAlgebra ℝ (H →L[ℂ] H) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }
local instance : StarModule ℝ (H →L[ℂ] H) where
  star_smul a T := by
    change star ((a : ℂ) • T) = (a : ℂ) • star T
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

/-- The actual continuous inclusion of the original resolvent spectrum in its proved interval. -/
def inclusion : C(spectrum ℝ R, Coordinate) :=
  ⟨fun ρ ↦ ⟨(ρ : ℝ), spectrum_subset_coordinate μ p hp hn hmass hsym r C hu hc hCK ρ.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Actual finite scalar measure of the original resolvent on [0,1], for each original L² vector. -/
def measure (u : H) : Measure Coordinate :=
  Measure.map (inclusion μ p hp hn hmass hsym r C hu hc hCK)
    (PAM.SelfAdjointSpectralMeasure.spectrumMeasure R hR u)

instance measure_finite (u : H) :
    IsFiniteMeasure (measure μ p hp hn hmass hsym r C hu hc hCK u) := by
  let : IsFiniteMeasure (PAM.SelfAdjointSpectralMeasure.spectrumMeasure R hR u) :=
    PAM.SelfAdjointSpectralMeasure.spectrumMeasure_finite R hR u
  exact Measure.isFiniteMeasure_map _ _

/-- The actual coordinate measure retains precisely the original vector's squared norm. -/
theorem measure_univ (u : H) :
    measure μ p hp hn hmass hsym r C hu hc hCK u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [measure, Measure.map_apply (inclusion μ p hp hn hmass hsym r C hu hc hCK).measurable
    MeasurableSet.univ, preimage_univ]
  exact PAM.SelfAdjointSpectralMeasure.spectrumMeasure_univ R hR u

/-- Continuous coordinate functions are genuinely integrable for this actual finite measure. -/
theorem integrable_continuous (u : H) (f : C(Coordinate, ℝ)) :
    Integrable f (measure μ p hp hn hmass hsym r C hu hc hCK u) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Exact norm-square spectral moment for the actual CFC of the original bounded resolvent. -/
theorem norm_calculus_apply_sq (u : H) (f : C(Coordinate, ℝ)) :
    ‖calculus μ p hp hn hmass hsym r C hu hc hCK f u‖ ^ 2 =
      ∫ ρ, (f ρ) ^ 2 ∂measure μ p hp hn hmass hsym r C hu hc hCK u := by
  rw [measure, integral_map (f := fun ρ : Coordinate ↦ (f ρ) ^ 2)
    (inclusion μ p hp hn hmass hsym r C hu hc hCK).measurable.aemeasurable
    (f.continuous.pow 2).aestronglyMeasurable]
  change ‖cfcHom hR (f.comp (inclusion μ p hp hn hmass hsym r C hu hc hCK)) u‖ ^ 2 = _
  exact PAM.PositivePowerInverse.norm_cfcHom_apply_sq R hR _ u

/-- Differences of actual CFC images have the exact squared scalar spectral distance. -/
theorem norm_calculus_sub_apply_sq (u : H) (f g : C(Coordinate, ℝ)) :
    ‖calculus μ p hp hn hmass hsym r C hu hc hCK f u -
      calculus μ p hp hn hmass hsym r C hu hc hCK g u‖ ^ 2 =
      ∫ ρ, (f ρ - g ρ) ^ 2 ∂measure μ p hp hn hmass hsym r C hu hc hCK u := by
  have he := norm_calculus_apply_sq μ p hp hn hmass hsym r C hu hc hCK u (f - g)
  simpa only [map_sub, sub_apply, ContinuousMap.sub_apply] using he

/-- Exact original quadratic spectral moment for every actual continuous coordinate function. -/
theorem integral_continuous (u : H) (f : C(Coordinate, ℝ)) :
    (∫ ρ, f ρ ∂measure μ p hp hn hmass hsym r C hu hc hCK u) =
      (inner ℂ u (calculus μ p hp hn hmass hsym r C hu hc hCK f u)).re := by
  rw [measure, integral_map
    (inclusion μ p hp hn hmass hsym r C hu hc hCK).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  exact PAM.SelfAdjointSpectralMeasure.integral_continuous R hR u
    (f.comp (inclusion μ p hp hn hmass hsym r C hu hc hCK))

/-- The actual coordinate measure pushes to the original real-line resolvent measure. -/
theorem map_coe_measure (u : H) :
    Measure.map (fun ρ : Coordinate ↦ (ρ : ℝ))
      (measure μ p hp hn hmass hsym r C hu hc hCK u) =
      HeatResolventComplexification.spectralMeasure μ p hp hn hmass hsym r C hu hc u := by
  rw [measure, Measure.map_map measurable_subtype_coe
    (inclusion μ p hp hn hmass hsym r C hu hc hCK).measurable]
  rfl

/-- Literal endpoint masses agree with the actual original real-line resolvent scalar measure. -/
theorem real_measure_singleton (u : H) (a : ℝ) :
    HeatResolventComplexification.spectralMeasure μ p hp hn hmass hsym r C hu hc u {a} =
      measure μ p hp hn hmass hsym r C hu hc hCK u {ρ | (ρ : ℝ) = a} := by
  rw [← map_coe_measure μ p hp hn hmass hsym r C hu hc hCK u,
    Measure.map_apply measurable_subtype_coe (measurableSet_singleton a)]
  rfl

end BCCK.ResolventSpectralMeasure
