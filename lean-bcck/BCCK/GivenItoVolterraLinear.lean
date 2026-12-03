module

public import BCCK.GivenItoVolterra

/-! # Linearity of the bounded original Itô time primitive -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenItoVolterraLinear

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "Input" => GivenChronologicalCreation.Target D
local notation "Output" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "I" => GivenItoVolterra.process D basis
local notation "F" => GivenItoVolterra.field D basis
local notation "A" => PAM.HorizonStochasticIntegral.atTime G D.indexedNoise

theorem process_add (u v : Input) (t : ℝ≥0) :
    I (u + v) t =ᵐ[P] fun ω ↦ I u t ω + I v t ω := by
  have h := GivenItoVolterra.process_ae D basis (u + v) t
  rw [map_add, map_add] at h
  have hc := Lp.coeFn_add (A t ((E).symm u)) (A t ((E).symm v))
  have hp := (GivenItoVolterra.process_ae D basis u t).add
    (GivenItoVolterra.process_ae D basis v t)
  exact h.trans (hc.trans hp.symm)

theorem process_smul (c : ℝ) (u : Input) (t : ℝ≥0) :
    I (c • u) t =ᵐ[P] fun ω ↦ c • I u t ω := by
  have h := GivenItoVolterra.process_ae D basis (c • u) t
  rw [map_smul, map_smul] at h
  have hc := Lp.coeFn_smul c (A t ((E).symm u))
  have hp := (GivenItoVolterra.process_ae D basis u t).const_smul c
  exact h.trans (hc.trans hp.symm)

theorem field_add (T : ℝ≥0) (u v : Input) :
    F T (u + v) = F T u + F T v := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ha : ∀ᵐ q : ℝ≥0 × Ω ∂ν, I (u+v) q.1 q.2 = I u q.1 q.2 + I v q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (GivenItoVolterra.measurable_process D basis (u+v))
      ((GivenItoVolterra.measurable_process D basis u).add
        (GivenItoVolterra.measurable_process D basis v)))).2
      (ae_of_all _ (process_add D basis u v))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ha, GivenItoVolterra.field_ae D basis T (u+v),
    GivenItoVolterra.field_ae D basis T u, GivenItoVolterra.field_ae D basis T v,
    Lp.coeFn_add (F T u).val (F T v).val] with q hq h₀ h₁ h₂ h₃
  change (F T (u+v)).val q = ((F T u).val + (F T v).val) q
  simp only [h₀, h₃, Pi.add_apply, h₁, h₂, FiniteHorizonScalarProcessL2.clip]
  by_cases hi : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hi]
    exact hq
  · simp only [indicator_of_notMem hi, add_zero]

theorem field_smul (T : ℝ≥0) (c : ℝ) (u : Input) :
    F T (c • u) = c • F T u := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ha : ∀ᵐ q : ℝ≥0 × Ω ∂ν, I (c • u) q.1 q.2 = c • I u q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (GivenItoVolterra.measurable_process D basis (c • u))
      ((GivenItoVolterra.measurable_process D basis u).const_smul c))).2
      (ae_of_all _ (process_smul D basis c u))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ha, GivenItoVolterra.field_ae D basis T (c • u),
    GivenItoVolterra.field_ae D basis T u,
    Lp.coeFn_smul c (F T u).val] with q hq h₀ h₁ h₂
  change (F T (c • u)).val q = (c • (F T u).val) q
  simp only [h₀, h₂, Pi.smul_apply, h₁, FiniteHorizonScalarProcessL2.clip]
  by_cases hi : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hi]
    exact hq
  · simp only [indicator_of_notMem hi, smul_zero]

/-- The clipped original Itô primitive as an actual bounded predictable operator. -/
def operator (T : ℝ≥0) : Input →L[ℝ] Output :=
  ({ toFun := F T
     map_add' := field_add D basis T
     map_smul' := field_smul D basis T } : Input →ₗ[ℝ] Output).mkContinuous
    (Real.sqrt T) (GivenItoVolterra.norm_field D basis T)

theorem norm_operator_le (T : ℝ≥0) : ‖operator D basis T‖ ≤ Real.sqrt T :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end BCCK.GivenItoVolterraLinear
