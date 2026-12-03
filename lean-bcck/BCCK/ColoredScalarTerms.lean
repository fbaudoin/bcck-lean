module
public import BCCK.ColoredScalarProduct
public import BCCK.PhysicalTargetLinearity
public import BCCK.LocalWeightedColored

/-! # Original finite colored scalar terms and their actual stochastic decompositions -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.ColoredScalarTerms
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))

/-- A finite source colored scalar integrand with its exact original integration data. -/
structure Term where
  horizon : ℝ≥0
  field : (ℝ × Ω) × X → ℝ
  membership : MemLp (AdmissibleJointFields.physical μ (K := K) field) 2 (((GivenScalarIntegral.timeMeasure horizon).prod P).prod μ)
  measurable_field : Measurable field
  admissible_field : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure horizon).prod P,
    AdmissibleTests.Admissible μ K (fun y ↦ field (q,y))
  adapted_field : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure horizon, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ field ((s,ω),y)) P

variable {μ hK D}

/-- The actual terminal scalar process on the given noise. -/
def value (e : Term μ hK D) : Ω → ℝ :=
  GivenScalarIntegral.process μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field e.horizon

/-- The actual finite scalar predictable target on the given noise. -/
def target (e : Term μ hK D) : GivenChronologicalCreation.Target D :=
  ColoredScalarProduct.target μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field

/-- The literal original cutoff physical field. -/
def physical (e : Term μ hK D) : (ℝ≥0 × Ω) × X → ℝ :=
  ColoredScalarProduct.physical (K := K) μ e.horizon e.field

local notation "J" => HilbertFieldRealization.product (PAM.HilbertStepEnergy.timeMeasure.prod P) μ
  (AdmissibleJointFields.spatial μ hK)

/-- The target is the actual cutoff scalar field under the canonical real product map. -/
theorem target_ae (e : Term μ hK D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    J (target basis e).val =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ] physical e :=
  ColoredScalarProduct.product_ae μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field

/-- The actual scalar terminal process equals this same target integral almost surely. -/
theorem value_ae (e : Term μ hK D) :
    GivenChronologicalCreation.integral D basis (target basis e) =ᵐ[P] value basis e :=
  ColoredScalarProduct.integral_ae μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field

/-- Exact original cutoff fields give the same original scalar terminal process a.e. -/
theorem value_ae_of_physical_eq (e e' : Term μ hK D)
    (he : physical e =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ] physical e') :
    value basis e =ᵐ[P] value basis e' := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h := (target_ae basis e).trans
    (he.trans (target_ae basis e').symm)
  exact (value_ae basis e).symm.trans
    ((PhysicalTargetLinearity.integral_ae_of_eq D basis _ J _ _ h).trans (value_ae basis e'))

/-- Actual physical decomposition into three fields implies the corresponding original Itô decomposition. -/
theorem value_sub_eq_add_three (v w a b c : Term μ hK D)
    (he : ∀ᵐ q ∂(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ,
      physical v q - physical w q = physical a q + physical b q + physical c q) :
    (fun ω ↦ value basis v ω-value basis w ω) =ᵐ[P]
      (fun ω ↦ value basis a ω+value basis b ω+value basis c ω) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h : ∀ᵐ q ∂(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ,
      J (target basis v).val q - J (target basis w).val q =
        J (target basis a).val q + J (target basis b).val q + J (target basis c).val q := by
    filter_upwards [target_ae basis v,target_ae basis w,target_ae basis a,
      target_ae basis b,target_ae basis c,he] with q hv hw ha hb hc hq
    rw [hv,hw,ha,hb,hc]
    exact hq
  have hI := PhysicalTargetLinearity.integral_sub_eq_add_three D basis _ J _ _ _ _ _ h
  filter_upwards [hI,value_ae basis v,value_ae basis w,value_ae basis a,
    value_ae basis b,value_ae basis c] with ω hV hv hw ha hb hc
  simpa only [hv,hw,ha,hb,hc] using hV

end BCCK.ColoredScalarTerms
