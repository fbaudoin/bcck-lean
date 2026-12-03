module
public import BCCK.GasketRescaledMildCompetitor
public import BCCK.GasketCanonicalRieszDilation
public import BCCK.SpacetimeFiniteIntegralDilation

/-! # The actual white gasket mild equation under integer dilation -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketWhiteMildDilation

open GasketDilationSpace GasketConditionalSolutionDilation
open PhysicalIntegrandDilation GasketPhysicalIntegrandDilation

local instance : SigmaFinite GasketNormalizedMeasure.normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => GasketNormalizedMeasure.normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "hp" => GasketSourceHeatData.kernelProperties.measurable
local notation "hm" => GasketCanonicalSolutionDilation.mass_dilation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (n : ℤ)

local notation "a" => timeScale n
local notation "b" => massScale n
local notation "S" => dilation n
local notation "ha" => time_pos n
local notation "A" => clockScale a ha
local notation "J" => RieszNoiseDilation.whiteSpatial μ S b (mass_pos n) (hm n)
local notation "c" => b⁻¹ * Real.sqrt b

variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

local notation "D'" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)
local notation "Field" => WhiteMildCompetitor.Field μ p D
local notation "v" => GasketRescaledMildCompetitor.white n D
local notation "F" => WhiteMildCompetitor.integrand p

/-- The actual half-space of positive times gives the original white Hilbert profile identity. -/
theorem profiles (u : Field) (T : ℝ≥0) (x : Space) :
    let old := F u.value (A*T) (S x)
    let new := F (v u).value T x
    ∀ᵐ q : ℝ × Ω ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P,
      GivenWhiteScalarIntegral.raw μ D (A*T) old (u.membership (A*T) (S x))
        (A*q.1.toNNReal) q.2 =
      c • J (GivenWhiteScalarIntegral.raw μ D' T new ((v u).membership T x) q.1.toNNReal q.2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let old := F u.value (A*T) (S x)
  let new := F (v u).value T x
  let U := GivenWhiteScalarIntegral.raw μ D (A*T) old (u.membership (A*T) (S x))
  let V := GivenWhiteScalarIntegral.raw μ D' T new ((v u).membership T x)
  have hsec := GasketPhysicalIntegrandDilation.white n u.value T x D (u.membership (A*T) (S x))
  have hU := (clock_qmp a ha T (P := P)).ae_eq_comp
    (GivenWhiteScalarIntegral.raw_ae μ D (A*T) old (u.membership (A*T) (S x)))
  have hV := GivenWhiteScalarIntegral.raw_ae μ D' T new ((v u).membership T x)
  filter_upwards [hsec,hU,hV] with q hsec hU hV
  have ht : (a*q.1).toNNReal = A*q.1.toNNReal := by
    rw [Real.toNNReal_mul (le_of_lt ha)]
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ (le_of_lt ha))
  change U (a*q.1).toNNReal q.2 =
    GivenWhiteScalarIntegral.field μ D (A*T) old (u.membership (A*T) (S x)) (clock a q) at hU
  change V q.1.toNNReal q.2 =
    GivenWhiteScalarIntegral.field μ D' T new ((v u).membership T x) q at hV
  change GivenWhiteScalarIntegral.field μ D (A*T) old (u.membership (A*T) (S x)) (clock a q) =
    c • J (GivenWhiteScalarIntegral.field μ D' T new ((v u).membership T x) q) at hsec
  change U (A*q.1.toNNReal) q.2 = c • J (V q.1.toNNReal q.2)
  rw [← ht,hU,hV]
  exact hsec

/-- The actual white terminal integrals obey the same-sample dilation formula. -/
theorem terminal (u : Field) (T : ℝ≥0) (x : Space) :
    WhiteMildCompetitor.process μ p hp D basis u (A*T) (S x) (A*T) =ᵐ[P]
      fun ω ↦ (Real.sqrt a*c) * WhiteMildCompetitor.process μ p hp D' basis (v u) T x T ω := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let old := F u.value (A*T) (S x)
  let new := F (v u).value T x
  let hu := u.membership (A*T) (S x)
  let hv := (v u).membership T x
  let U := GivenWhiteScalarIntegral.raw μ D (A*T) old hu
  let V := GivenWhiteScalarIntegral.raw μ D' T new hv
  exact SpacetimeNoiseDilation.finite_process_of_profile D basis A (show 0 < A from ha) J U V T
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D (A*T) old hu)
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D' T new hv)
    (GivenWhiteScalarIntegral.adapted_raw μ D (A*T) old hu
      (WhiteMildCompetitor.measurable_integrand μ p hp D u (A*T) (S x))
      (WhiteMildCompetitor.adapted_integrand μ p D u (A*T) (S x)))
    (GivenWhiteScalarIntegral.adapted_raw μ D' T new hv
      (WhiteMildCompetitor.measurable_integrand μ p hp D' (v u) T x)
      (WhiteMildCompetitor.adapted_integrand μ p D' (v u) T x))
    (GivenWhiteScalarIntegral.memLp_raw μ D (A*T) old hu)
    (GivenWhiteScalarIntegral.memLp_raw μ D' T new hv) c (profiles n D u T x)

/-- The scaled stochastic summand has the literal white source coupling. -/
theorem weighted_terminal (β : ℝ) (u : Field) (T : ℝ≥0) (x : Space) :
    (fun ω ↦ β * WhiteMildCompetitor.process μ p hp D basis u (A*T) (S x) (A*T) ω) =ᵐ[P]
      fun ω ↦ intensity n 0 β * WhiteMildCompetitor.process μ p hp D' basis (v u) T x T ω := by
  filter_upwards [terminal n D basis u T x] with ω hs
  change WhiteMildCompetitor.process μ p hp D basis u (A*T) (S x) (A*T) ω =
    (Real.sqrt a*c) * WhiteMildCompetitor.process μ p hp D' basis (v u) T x T ω at hs
  rw [hs, ← mul_assoc, white_factor]

/-- The actual rescaled white field is a mild solution with the source coupling and initial profile. -/
def solution (f : Space → ℝ) (β : ℝ) (u : WhiteMildCompetitor.Solution μ p hp D basis f β) :
    WhiteMildCompetitor.Solution μ p hp D' basis (f ∘ S) (intensity n 0 β) where
  toField := v u.toField
  mild T x := by
    have hdet : HeatInitialProfile.value μ p f ((A*T : ℝ≥0):ℝ) (S x) =
        HeatInitialProfile.value μ p (f ∘ S) T x := by
      rcases eq_zero_or_pos T with rfl | hT
      · simp
      · exact GasketCanonicalRieszDilation.initial n f T (NNReal.coe_pos.mpr hT) x
    filter_upwards [u.mild (A*T) (S x),weighted_terminal n D basis β u.toField T x] with ω hu hs
    change u.value ((A*T,S x),ω) = _ at hu ⊢
    change β * WhiteMildCompetitor.process μ p hp D basis u.toField (A*T) (S x) (A*T) ω =
      intensity n 0 β * WhiteMildCompetitor.process μ p hp D' basis (v u.toField) T x T ω at hs
    rw [hu, hdet, hs]

end BCCK.GasketWhiteMildDilation
