module
public import BCCK.PhysicalIntegrandDilation
public import BCCK.SpacetimeNoiseClockEquivalence
public import BCCK.SpatialDilationSurjective

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RescaledMildCompetitor
open PhysicalIntegrandDilation

variable {X Ω H : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} [P.IsComplete]
  (S : X ≃ᵐ X) (a : ℝ) (ha : 0 < a)

local notation "A" => clockScale a ha

/-- The literal pulled-back scalar field is adapted to the transported noise at every time. -/
theorem adapted (D : IsonormalData.Data H Ω P) (J : H →ₗᵢ[ℝ] H)
    (hJ : Function.Surjective J) (u : (ℝ≥0 × X) × Ω → ℝ)
    (hu : ∀ x, Adapted D.filtration (fun t ω ↦ u ((t,x),ω))) (x : X) :
    Adapted (IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)).filtration
      (fun t ω ↦ rescaled S a ha u ((t,x),ω)) := by
  intro t
  have hEq : (IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)).filtration t =
      D.filtration (A*t) :=
    SpacetimeNoiseDilation.filtration_eq_scaled A (show 0 < A from ha) J D hJ t
  rw [hEq]
  exact hu (S x) (A*t)

variable (b : ℝ) (hb : 0 < b) (μ : Measure X) [SigmaFinite μ]
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)

local notation "JW" => RieszNoiseDilation.whiteSpatial μ S b hb hm
local notation "Transported[" D "," J "]" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry a ha J)

/-- The actual transformed white competitor field on the original probability space. -/
def white (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (u : WhiteMildCompetitor.Field μ p D) :
    WhiteMildCompetitor.Field μ p Transported[D,JW] where
  value := rescaled S a ha u.value
  measurable := measurable_rescaled S a ha u.value u.measurable
  adapted := adapted S a ha D JW (RieszNoiseDilation.whiteSpatial_surjective μ S b hb hm)
    u.value u.adapted
  membership T x := by
    let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    exact white_memLp S a b ha p hscale u.value T x μ hb hm (u.membership (A*T) (S x))

variable (α : ℝ)

local notation "JC" => RieszNoiseDilation.spatial μ S a b ha hb hm p hp hscale α
local notation "HS" => RieszSobolev.Sobolev μ α p hp

/-- The actual transformed colored competitor, including its signed-potential and admissibility clauses. -/
def colored (D : IsonormalData.Data HS Ω P) (u : ColoredMildCompetitor.Field μ p hp α D) :
    ColoredMildCompetitor.Field μ p hp α Transported[D,JC] where
  value := rescaled S a ha u.value
  measurable_value := measurable_rescaled S a ha u.value u.measurable_value
  adapted_value := adapted S a ha D JC
    (RieszNoiseDilation.spatial_surjective μ S a b ha hb hm p hp hscale α) u.value u.adapted_value
  membership T x := by
    let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    exact colored_memLp S a b ha p hscale u.value T x μ hb hm hp α u.measurable_value
      (u.membership (A*T) (S x))
  admissible T x := by
    let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    exact colored_admissible S a b ha p hscale u.value T x μ hb hm hp α u.measurable_value
      (u.admissible (A*T) (S x))

end BCCK.RescaledMildCompetitor
