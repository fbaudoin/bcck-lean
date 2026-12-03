module

public import BCCK.GivenTimeVolterraLinear
public import BCCK.GivenItoVolterraLinear
public import BCCK.FiniteHorizonScalarClassSum

/-! # The continuous adapted representative of a signed affine Volterra class -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenVolterraState

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Input" => GivenChronologicalCreation.Target D
local notation "J" => GivenTimeVolterra.process D
local notation "I" => GivenItoVolterra.process D basis
local notation "Cl" => FiniteHorizonScalarProcessL2.clip

def process (r : Scalar) (g : Input) (t : ℝ≥0) (ω : Ω) : ℝ :=
  1 + J r t ω + I g t ω

theorem continuous_path (r : Scalar) (g : Input) (ω : Ω) :
    Continuous (fun t ↦ process D basis r g t ω) :=
  (continuous_const.add (GivenTimeVolterra.continuous_path D r ω)).add
    (GivenItoVolterra.continuous_path D basis g ω)

theorem adapted (r : Scalar) (g : Input) :
    StronglyAdapted D.filtration (process D basis r g) :=
  fun t ↦ (stronglyMeasurable_const.add (GivenTimeVolterra.stronglyAdapted_process D r t)).add
    (GivenItoVolterra.stronglyAdapted_process D basis g t)

theorem clipped_eq (T : ℝ≥0) (f u r : Scalar) (g : Input)
    (hf : f.val =ᵐ[ν] Cl T (fun _ _ ↦ 1))
    (hu : u = f + GivenTimeVolterraLinear.operator D T r +
      GivenItoVolterraLinear.operator D basis T g) :
    u.val =ᵐ[ν] Cl T (process D basis r g) := by
  rw [hu]
  exact FiniteHorizonScalarClassSum.three P T f.val (GivenTimeVolterra.field D T r).val
    (GivenItoVolterra.field D basis T g).val (fun _ _ ↦ 1) (J r) (I g) hf
    (GivenTimeVolterra.field_ae D T r) (GivenItoVolterra.field_ae D basis T g)

theorem starts_one (r : Scalar) (g : Input) : process D basis r g 0 =ᵐ[P] fun _ ↦ 1 := by
  have hI := GivenItoVolterra.process_ae D basis g 0
  rw [PAM.HorizonStochasticIntegral.atTime_zero] at hI
  filter_upwards [hI.trans (Lp.coeFn_zero ℝ 2 P), GivenTimeVolterra.process_ae_all D r] with ω hi hj
  have h : J r 0 ω = 0 := by simpa using hj 0
  change I g 0 ω = 0 at hi
  simp only [process, h, hi, add_zero]

end BCCK.GivenVolterraState
