module
public import BCCK.GasketRescaledMildCompetitor

/-! # The actual colored finite-horizon Hilbert profiles under integer dilation -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketColoredRawDilation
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
local notation "DilationOf[" D "]" =>
  IsonormalTimeTransport.data (P := P) D (SpacetimeNoiseDilation.isometry a ha J)
local notation "OriginalTerm[" D "]" => ColoredMildCompetitor.term (P := P) μ p hp α D
local notation "ScaledField[" D "]" => GasketRescaledMildCompetitor.colored (P := P) n α D
local notation "ScaledTerm[" D "]" => ColoredMildCompetitor.term (P := P) μ p hp α DilationOf[D]

/-- The actual colored Hilbert coefficients agree after converting both real clocks to nonnegative time. -/
theorem profiles (D : IsonormalData.Data H Ω P) (u : ColoredMildCompetitor.Field μ p hp α D) (T : ℝ≥0) (x : Space) :
    let e : ColoredScalarTerms.Term μ hK D := OriginalTerm[D] u (A*T) (S x)
    let e' : ColoredScalarTerms.Term μ hK DilationOf[D] := ScaledTerm[D] (ScaledField[D] u) T x
    ∀ᵐ q : ℝ × Ω ∂(GivenScalarIntegral.timeMeasure T).prod P,
      GivenScalarIntegral.raw μ hK D (A*T) e.field e.membership (A*q.1.toNNReal) q.2 =
        c • J (GivenScalarIntegral.raw μ hK DilationOf[D] T e'.field e'.membership q.1.toNNReal q.2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let e : ColoredScalarTerms.Term μ hK D := OriginalTerm[D] u (A*T) (S x)
  let e' : ColoredScalarTerms.Term μ hK DilationOf[D] := ScaledTerm[D] (ScaledField[D] u) T x
  let U := GivenScalarIntegral.raw μ hK D (A*T) e.field e.membership
  let V := GivenScalarIntegral.raw μ hK DilationOf[D] T e'.field e'.membership
  have hsec := GasketPhysicalIntegrandDilation.colored n u.value T x α D u.measurable_value
    e.membership e.admissible_field
  have hU := (clock_qmp a ha T (P := P)).ae_eq_comp
    (GivenScalarIntegral.raw_ae μ hK D (A*T) e.field e.membership)
  have hV := GivenScalarIntegral.raw_ae μ hK DilationOf[D] T e'.field e'.membership
  filter_upwards [hsec,hU,hV] with q hsec hU hV
  have ht : (a*q.1).toNNReal = A*q.1.toNNReal := by
    rw [Real.toNNReal_mul (ha).le]
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ (ha).le)
  change U (a*q.1).toNNReal q.2 =
    GivenScalarIntegral.field μ hK D (A*T) e.field e.membership (clock a q) at hU
  change V q.1.toNNReal q.2 =
    GivenScalarIntegral.field μ hK DilationOf[D] T e'.field e'.membership q at hV
  change GivenScalarIntegral.field μ hK D (A*T) e.field e.membership (clock a q) =
    c • J (GivenScalarIntegral.field μ hK DilationOf[D] T e'.field e'.membership q) at hsec
  change U (A*q.1.toNNReal) q.2 = c • J (V q.1.toNNReal q.2)
  rw [← ht, hU, hV]
  exact hsec

end BCCK.GasketColoredRawDilation
