module
public import BCCK.RescaledMildCompetitor
public import BCCK.GasketPhysicalIntegrandDilation

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketRescaledMildCompetitor
open GasketDilationSpace GasketConditionalSolutionDilation
open PhysicalIntegrandDilation GasketPhysicalIntegrandDilation

local instance : SigmaFinite GasketNormalizedMeasure.normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => GasketNormalizedMeasure.normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "hp" => GasketSourceHeatData.kernelProperties.measurable
local notation "hm" => GasketCanonicalSolutionDilation.mass_dilation
local notation "hscale" => GasketCanonicalSolutionDilation.heat_dilation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (n : ℤ)

local notation "a" => timeScale n
local notation "b" => massScale n
local notation "S" => dilation n
local notation "ha" => time_pos n
local notation "hb" => mass_pos n
local notation "JW" => RieszNoiseDilation.whiteSpatial μ S b hb (hm n)

/-- White competitor after the exact gasket rescaling on the original sample space. -/
def white (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (u : WhiteMildCompetitor.Field μ p D) :
    WhiteMildCompetitor.Field μ p
      (IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha JW)) :=
  RescaledMildCompetitor.white S a ha b hb μ (hm n) p (hscale n) D u

@[simp]
theorem white_value (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (u : WhiteMildCompetitor.Field μ p D) (t : ℝ≥0) (x : Space) (ω : Ω) :
    (white n D u).value ((t,x),ω) = u.value ((clockScale a ha*t, S x),ω) := rfl

variable (α : ℝ)

local notation "HS" => RieszSobolev.Sobolev μ α p hp
local notation "JC" => RieszNoiseDilation.spatial μ S a b ha hb (hm n) p hp (hscale n) α

/-- Colored competitor after the exact gasket rescaling on the original sample space. -/
def colored (D : IsonormalData.Data HS Ω P) (u : ColoredMildCompetitor.Field μ p hp α D) :
    ColoredMildCompetitor.Field μ p hp α
      (IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha JC)) :=
  RescaledMildCompetitor.colored S a ha b hb μ (hm n) p hp (hscale n) α D u

@[simp]
theorem colored_value (D : IsonormalData.Data HS Ω P)
    (u : ColoredMildCompetitor.Field μ p hp α D) (t : ℝ≥0) (x : Space) (ω : Ω) :
    (colored n α D u).value ((t,x),ω) = u.value ((clockScale a ha*t, S x),ω) := rfl

end BCCK.GasketRescaledMildCompetitor
