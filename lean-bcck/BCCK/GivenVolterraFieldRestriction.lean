module

public import BCCK.GivenTimeVolterraPrefix
public import BCCK.GivenItoVolterraPrefix
public import BCCK.GivenTimeVolterraLinear
public import BCCK.GivenItoVolterraLinear

/-! # Restricting the actual continuous drift and Itô outputs -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenVolterraFieldRestriction

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Input" => GivenChronologicalCreation.Target D
local notation "cut" => PAM.PredictableRestriction.horizon D.filtration P
local notation "window" t => Ioc (0:ℝ≥0) t ×ˢ (univ : Set Ω)
local notation "Cl" => FiniteHorizonScalarProcessL2.clip

omit [CompleteSpace H] in
theorem output_prefix (T S : ℝ≥0) (hST : S ≤ T) (f g : Scalar)
    (u v : ℝ≥0 → Ω → ℝ) (hu : f.val =ᵐ[ν] Cl T u) (hv : g.val =ᵐ[ν] Cl S v)
    (hav : ∀ᵐ ω ∂P, ∀ t ≤ S, u t ω = v t ω) :
    cut S f = g := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he : ∀ᵐ q : ℝ≥0 × Ω ∂ν, q.1 ≤ S → u q.1 q.2 = v q.1 q.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd (μ := PAM.HilbertStepEnergy.timeMeasure)
      |>.ae hav] with q hq
    exact hq q.1
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [PAM.PredictableRestriction.horizon_ae_eq D.filtration P S f, hu, hv, he]
    with q h₁ h₂ h₃ h₄
  change (cut S f).val q = g.val q
  rw [h₁, h₃]
  by_cases hq : q ∈ window S
  · have hqT : q ∈ window T := ⟨⟨hq.1.1, hq.1.2.trans hST⟩, hq.2⟩
    rw [indicator_of_mem hq, h₂, FiniteHorizonScalarProcessL2.clip,
      FiniteHorizonScalarProcessL2.clip, indicator_of_mem hq, indicator_of_mem hqT]
    exact h₄ hq.1.2
  · simp only [FiniteHorizonScalarProcessL2.clip, indicator_of_notMem hq]

omit [CompleteSpace H] in
theorem drift_truncate (T S : ℝ≥0) (hST : S ≤ T) (u : Scalar) :
    cut S (GivenTimeVolterraLinear.operator D T u) = GivenTimeVolterraLinear.operator D S u :=
  output_prefix D T S hST _ _ _ _ (GivenTimeVolterra.field_ae D T u)
    (GivenTimeVolterra.field_ae D S u) (ae_of_all _ (fun _ _ _ ↦ rfl))

theorem ito_truncate (T S : ℝ≥0) (hST : S ≤ T) (u : Input) :
    cut S (GivenItoVolterraLinear.operator D basis T u) =
      GivenItoVolterraLinear.operator D basis S u :=
  output_prefix D T S hST _ _ _ _ (GivenItoVolterra.field_ae D basis T u)
    (GivenItoVolterra.field_ae D basis S u) (ae_of_all _ (fun _ _ _ ↦ rfl))

omit [CompleteSpace H] in
theorem drift_input_prefix (T S : ℝ≥0) (hST : S ≤ T) (u v : Scalar)
    (huv : u.val =ᵐ[(ν).restrict (window S)] v.val) :
    cut S (GivenTimeVolterraLinear.operator D T u) =
      GivenTimeVolterraLinear.operator D S v :=
  output_prefix D T S hST _ _ _ _ (GivenTimeVolterra.field_ae D T u)
    (GivenTimeVolterra.field_ae D S v) (GivenTimeVolterraPrefix.process_congr D u v S huv)

theorem ito_input_prefix (T S : ℝ≥0) (hST : S ≤ T) (u v : Input)
    (huv : u.val =ᵐ[(ν).restrict (window S)] v.val) :
    cut S (GivenItoVolterraLinear.operator D basis T u) =
      GivenItoVolterraLinear.operator D basis S v :=
  output_prefix D T S hST _ _ _ _ (GivenItoVolterra.field_ae D basis T u)
    (GivenItoVolterra.field_ae D basis S v) (GivenItoVolterraPrefix.process_congr D basis u v S huv)

end BCCK.GivenVolterraFieldRestriction
