module
public import BCCK.WhiteScalarProduct
public import BCCK.PhysicalTargetLinearity
public import BCCK.LocalWeightedWhite

/-! # Original finite white scalar terms and their actual stochastic decompositions -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.WhiteScalarTerms
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- A finite source white scalar integrand with its exact original integration data. -/
structure Term where
  horizon : ℝ≥0
  field : (ℝ × Ω) × X → ℝ
  membership : MemLp field 2 (((GivenWhiteScalarIntegral.timeMeasure horizon).prod P).prod μ)
  measurable_field : Measurable field
  adapted_field : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure horizon, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ field ((s,ω),y)) P

variable {μ D}

/-- The actual terminal scalar process on the given noise. -/
def value (e : Term μ D) : Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis e.horizon e.field e.membership
    e.measurable_field e.adapted_field e.horizon

/-- The actual finite scalar predictable target on the given noise. -/
def target (e : Term μ D) : GivenChronologicalCreation.Target D := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact WhiteScalarProduct.target μ P e.horizon e.field e.membership D basis
    e.measurable_field e.adapted_field

/-- The literal original cutoff physical field. -/
def physical (e : Term μ D) : (ℝ≥0 × Ω) × X → ℝ :=
  WhiteScalarProduct.physical e.horizon e.field

local notation "J" => (NestedL2Equivalence.equivalence (PAM.HilbertStepEnergy.timeMeasure.prod P) μ).toLinearIsometry

/-- The target is the actual cutoff scalar field under the canonical real product map. -/
theorem target_ae (e : Term μ D) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    J (target basis e).val =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ] physical e := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [target,WhiteScalarProduct.target_spatial]
  exact (WhiteScalarProduct.scalar_spatial μ P e.horizon e.field e.membership) ▸
    (MemLp.coeFn_toLp (WhiteScalarProduct.memLp_physical μ P e.horizon e.field e.membership))

/-- The actual scalar terminal process equals this same target integral almost surely. -/
theorem value_ae (e : Term μ D) :
    GivenChronologicalCreation.integral D basis (target basis e) =ᵐ[P] value basis e :=
  WhiteScalarProduct.integral_ae μ P e.horizon e.field e.membership D basis
    e.measurable_field e.adapted_field

/-- Exact original cutoff fields give the same original scalar terminal process a.e. -/
theorem value_ae_of_physical_eq (e e' : Term μ D)
    (he : physical e =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ] physical e') :
    value basis e =ᵐ[P] value basis e' := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h := (target_ae basis e).trans
    (he.trans (target_ae basis e').symm)
  exact (value_ae basis e).symm.trans
    ((PhysicalTargetLinearity.integral_ae_of_eq D basis _ J _ _ h).trans (value_ae basis e'))

/-- Actual physical decomposition into three fields implies the corresponding original Itô decomposition. -/
theorem value_sub_eq_add_three (v w a b c : Term μ D)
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

end BCCK.WhiteScalarTerms
