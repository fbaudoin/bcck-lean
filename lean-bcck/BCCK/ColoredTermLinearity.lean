module
public import BCCK.ColoredScalarTerms

/-! # Genuine signed-potential linearity gives the original colored Itô sum -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.ColoredTermLinearity
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Term" => ColoredScalarTerms.Term μ hK D
local notation "Pot" => AdmissiblePotential.potential μ K

variable {μ hK D}

/-- Scalar input at original nonnegative time with its actual zero extension. -/
def observed (e : Term) (q : ℝ≥0 × Ω) : X → ℝ :=
  if 0 < q.1 ∧ q.1 ≤ e.horizon then (fun y ↦ e.field (((q.1 : ℝ),q.2),y)) else 0

/-- The signed potential of the observed spatial test is the original physical field. -/
theorem physical_eq (e : Term) (q : ℝ≥0 × Ω) (x : X) :
    ColoredScalarTerms.physical e (q,x) = Pot (observed e q) x := by
  by_cases h : 0 < q.1 ∧ q.1 ≤ e.horizon
  · simp only [ColoredScalarTerms.physical, ColoredScalarProduct.physical,
      WhiteScalarProduct.timeMap, AdmissibleJointFields.physical, observed, ite_eq_left h]
  · simp only [ColoredScalarTerms.physical,ColoredScalarProduct.physical,
      observed,ite_eq_right h,AdmissiblePotential.potential,Pi.zero_apply,mul_zero,integral_zero]

/-- The actual physical field is jointly measurable on the original product. -/
theorem measurable_physical (e : Term) : Measurable (ColoredScalarTerms.physical e) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const)
  · exact (AdmissibleJointFields.measurable_physical μ hK e.measurable_field).comp
      (WhiteScalarProduct.measurePreserving_timeMap μ P).measurable
  · exact measurable_const

/-- Full original admissibility holds for almost every actual windowed test. -/
theorem admissible_observed (e : Term) :
    ∀ᵐ q ∂ν, AdmissibleTests.Admissible μ K (observed e q) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [ColoredScalarProduct.ae_window P e.horizon e.admissible_field] with q hq
  by_cases h : 0 < q.1 ∧ q.1 ≤ e.horizon
  · simpa only [observed,ite_eq_left h] using hq h.2
  · rw [observed,ite_eq_right h]
    exact ⟨measurable_const,by simp⟩

/-- A pointwise scalar decomposition retains actual signed-potential linearity almost everywhere. -/
theorem physical_sub_eq_add_three (v w a b c : Term)
    (he : ∀ q y, observed v q y-observed w q y =
      observed a q y+observed b q y+observed c q y) :
    ∀ᵐ q ∂(ν).prod μ, ColoredScalarTerms.physical v q-ColoredScalarTerms.physical w q =
      ColoredScalarTerms.physical a q+ColoredScalarTerms.physical b q+ColoredScalarTerms.physical c q := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hM : MeasurableSet {q | ColoredScalarTerms.physical v q-ColoredScalarTerms.physical w q =
      ColoredScalarTerms.physical a q+ColoredScalarTerms.physical b q+ColoredScalarTerms.physical c q} :=
    measurableSet_eq_fun ((measurable_physical v).sub (measurable_physical w))
      (((measurable_physical a).add (measurable_physical b)).add (measurable_physical c))
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  filter_upwards [admissible_observed v,admissible_observed w,admissible_observed a,
    admissible_observed b,admissible_observed c] with q hv hw ha hb hc
  filter_upwards [AdmissiblePotential.integrable_row_ae μ hK hv,
    AdmissiblePotential.integrable_row_ae μ hK hw,AdmissiblePotential.integrable_row_ae μ hK ha,
    AdmissiblePotential.integrable_row_ae μ hK hb,AdmissiblePotential.integrable_row_ae μ hK hc]
    with z hv' hw' ha' hb' hc'
  simp only [physical_eq,AdmissiblePotential.potential]
  calc
    _ = ∫ y, (K z y).toReal * observed v q y - (K z y).toReal * observed w q y ∂μ :=
      (integral_sub hv' hw').symm
    _ = ∫ y, ((K z y).toReal * observed a q y + (K z y).toReal * observed b q y) +
        (K z y).toReal * observed c q y ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      dsimp only
      rw [← mul_sub, he q y, mul_add, mul_add]
    _ = (∫ y, (K z y).toReal * observed a q y + (K z y).toReal * observed b q y ∂μ) +
        ∫ y, (K z y).toReal * observed c q y ∂μ := by
      simpa only [Pi.add_apply] using integral_add (ha'.add hb') hc'
    _ = _ := by rw [integral_add ha' hb']

/-- The same scalar decomposition holds for the actual original colored stochastic integral. -/
theorem value_sub_eq_add_three (v w a b c : Term)
    (he : ∀ q y, observed v q y-observed w q y =
      observed a q y+observed b q y+observed c q y) :
    (fun ω ↦ ColoredScalarTerms.value basis v ω-ColoredScalarTerms.value basis w ω) =ᵐ[P]
      (fun ω ↦ ColoredScalarTerms.value basis a ω+ColoredScalarTerms.value basis b ω+
        ColoredScalarTerms.value basis c ω) :=
  ColoredScalarTerms.value_sub_eq_add_three basis v w a b c
    (physical_sub_eq_add_three v w a b c he)

end BCCK.ColoredTermLinearity
