module
public import BCCK.GasketColoredRawDilation
public import BCCK.GasketCanonicalRieszDilation
public import BCCK.SpacetimeFiniteIntegralDilation

/-! # The actual colored gasket mild equation under integer dilation -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketColoredMildDilation
open GasketDilationSpace GasketConditionalSolutionDilation
open PhysicalIntegrandDilation GasketPhysicalIntegrandDilation

local instance : SigmaFinite GasketNormalizedMeasure.normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => GasketNormalizedMeasure.normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "hp" => GasketSourceHeatData.kernelProperties.measurable
local notation "hm" => GasketCanonicalSolutionDilation.mass_dilation
local notation "hscale" => GasketCanonicalSolutionDilation.heat_dilation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (n : ℤ) (α : ℝ)
local notation "a" => timeScale n
local notation "b" => massScale n
local notation "S" => dilation n
local notation "ha" => time_pos n
local notation "hb" => mass_pos n
local notation "A" => clockScale a ha
local notation "J" => RieszNoiseDilation.spatial μ S a b ha hb (hm n) p hp (hscale n) α
local notation "H" => RieszSobolev.Sobolev μ α p hp
local notation "hK" => RieszKernel.measurable α p hp
local notation "c" => b⁻¹ * (Real.sqrt b * a^α)
variable {ι : Type*}

local notation "DilationOf[" D "]" =>
  IsonormalTimeTransport.data (P := P) D (SpacetimeNoiseDilation.isometry a ha J)
local notation "OriginalTerm[" D "]" => ColoredMildCompetitor.term (P := P) μ p hp α D
local notation "ScaledField[" D "]" => GasketRescaledMildCompetitor.colored (P := P) n α D
local notation "ScaledTerm[" D "]" => ColoredMildCompetitor.term (P := P) μ p hp α DilationOf[D]

/-- The original terminal colored scalar integrals satisfy the same-sample Itô dilation. -/
theorem terminal (D : IsonormalData.Data H Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (u : ColoredMildCompetitor.Field μ p hp α D) (T : ℝ≥0) (x : Space) :
    ColoredScalarTerms.value basis (OriginalTerm[D] u (A*T) (S x)) =ᵐ[P]
      fun ω ↦ (Real.sqrt a * c) * ColoredScalarTerms.value basis (ScaledTerm[D] (ScaledField[D] u) T x) ω := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let e : ColoredScalarTerms.Term μ hK D := OriginalTerm[D] u (A*T) (S x)
  let e' : ColoredScalarTerms.Term μ hK DilationOf[D] := ScaledTerm[D] (ScaledField[D] u) T x
  let U := GivenScalarIntegral.raw μ hK D (A*T) e.field e.membership
  let V := GivenScalarIntegral.raw μ hK DilationOf[D] T e'.field e'.membership
  have hclock := GasketColoredRawDilation.profiles n α D u T x
  exact SpacetimeNoiseDilation.finite_process_of_profile D basis A (show 0 < A from ha) J U V T
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D (A*T) e.field e.membership)
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK DilationOf[D] T e'.field e'.membership)
    (GivenScalarIntegral.adapted_raw μ hK D (A*T) e.field e.membership
      e.measurable_field e.admissible_field e.adapted_field)
    (GivenScalarIntegral.adapted_raw μ hK DilationOf[D] T e'.field e'.membership
      e'.measurable_field e'.admissible_field e'.adapted_field)
    (GivenScalarIntegral.memLp_raw μ hK D (A*T) e.field e.membership)
    (GivenScalarIntegral.memLp_raw μ hK DilationOf[D] T e'.field e'.membership) c hclock

/-- The scaled stochastic summand has the literal source coupling. -/
theorem weighted_terminal (D : IsonormalData.Data H Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (β : ℝ)
    (u : ColoredMildCompetitor.Field μ p hp α D) (T : ℝ≥0) (x : Space) :
    (fun ω ↦ β * ColoredScalarTerms.value basis (OriginalTerm[D] u (A*T) (S x)) ω) =ᵐ[P]
      fun ω ↦ intensity n α β * ColoredScalarTerms.value basis (ScaledTerm[D] (ScaledField[D] u) T x) ω := by
  filter_upwards [terminal n α D basis u T x] with ω hs
  change ColoredScalarTerms.value basis (OriginalTerm[D] u (A*T) (S x)) ω =
    (Real.sqrt a*c) * ColoredScalarTerms.value basis (ScaledTerm[D] (ScaledField[D] u) T x) ω at hs
  rw [hs, ← mul_assoc, colored_factor]

/-- The actual signed colored rescaled field satisfies the original equation
with the source coupling and pulled-back initial profile, on the same sample space. -/
def solution (D : IsonormalData.Data H Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (f : Space → ℝ) (β : ℝ)
    (u : ColoredMildCompetitor.Solution μ p hp α D basis f β) :
    ColoredMildCompetitor.Solution μ p hp α DilationOf[D] basis (f ∘ S) (intensity n α β) where
  toField := ScaledField[D] u.toField
  mild T x := by
    have hdet : HeatInitialProfile.value μ p f ((A*T : ℝ≥0) : ℝ) (S x) =
        HeatInitialProfile.value μ p (f ∘ S) T x := by
      rcases eq_zero_or_pos T with rfl | hT
      · simp
      · exact GasketCanonicalRieszDilation.initial n f T (NNReal.coe_pos.mpr hT) x
    filter_upwards [u.mild (A*T) (S x), weighted_terminal n α D basis β u.toField T x] with ω hu hs
    change u.value ((A*T,S x),ω) = _ at hu ⊢
    change β * ColoredScalarTerms.value basis (OriginalTerm[D] u.toField (A*T) (S x)) ω =
      intensity n α β * ColoredScalarTerms.value basis (ScaledTerm[D] (ScaledField[D] u.toField) T x) ω at hs
    rw [hu, hdet, hs]

end BCCK.GasketColoredMildDilation
