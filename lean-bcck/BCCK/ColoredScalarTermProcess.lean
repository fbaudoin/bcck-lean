module
public import BCCK.ColoredScalarTerms
public import BCCK.ScalarSkorohod
/-! # Actual original finite colored scalar processes, including horizon zero

A genuine original scalar term supplies the same original continuous Itô
process, martingale, second moment, covariance energy and adjoint divergence.
The empty horizon has an actually zero target and terminal value on the
original space. No kernel value at zero or finite total spatial measure is used.
-/
@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredScalarTermZero
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "J" => AdmissibleJointFields.spatial μ hK

/-- A genuinely empty original scalar horizon has an actual zero predictable target. -/
theorem target_zero (e : ColoredScalarTerms.Term μ hK D) (he : e.horizon = 0) :
    ColoredScalarTerms.target basis e = 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply Subtype.ext
  apply (HilbertFieldRealization.product ν μ J).injective
  change (HilbertFieldRealization.product ν μ J) (ColoredScalarTerms.target basis e).val =
    (HilbertFieldRealization.product ν μ J) (0 : Lp (AdmissibleJointFields.Hilbert μ hK) 2 ν)
  rw [map_zero]
  apply Lp.ext
  have h := ColoredScalarTerms.target_ae basis e
  filter_upwards [h,Lp.coeFn_zero ℝ 2 ((ν).prod μ)] with q hq h0
  have hn : ¬(0 < q.1.1 ∧ q.1.1 ≤ e.horizon) := by
    rw [he]
    exact fun h ↦ not_lt_of_ge h.2 h.1
  simp only [ColoredScalarTerms.physical,ColoredScalarProduct.physical,ite_eq_right hn] at hq
  exact hq.trans h0.symm

/-- The original scalar terminal process at an empty horizon vanishes a.e. -/
theorem value_zero (e : ColoredScalarTerms.Term μ hK D) (he : e.horizon = 0) :
    ColoredScalarTerms.value basis e =ᵐ[P] (fun _ ↦ 0) := by
  have h := ColoredScalarTerms.value_ae basis e
  rw [target_zero μ hK D basis e he,map_zero] at h
  exact h.symm.trans (Lp.coeFn_zero ℝ 2 P)
end BCCK.ColoredScalarTermZero

namespace BCCK.ColoredScalarTermProcess
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))

/-- The SAME original finite scalar process of the given actual scalar term. -/
def process (e : ColoredScalarTerms.Term μ hK D) : NNReal → Ω → ℝ :=
  GivenScalarIntegral.process μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field

/-- The actual scalar terminal value retains its original finite process. -/
theorem terminal_eq (e : ColoredScalarTerms.Term μ hK D) :
    process μ hK D basis e e.horizon = ColoredScalarTerms.value basis e := rfl

/-- The same original terminal scalar process genuinely belongs to original L²(P). -/
theorem memLp_terminal (e : ColoredScalarTerms.Term μ hK D) :
    MemLp (process μ hK D basis e e.horizon) 2 P :=
  (Lp.memLp (GivenChronologicalCreation.integral D basis (ColoredScalarTerms.target basis e))).ae_eq
    (ColoredScalarTerms.value_ae basis e)

/-- The original terminal square is genuinely integrable. -/
theorem integrable_sq_terminal (e : ColoredScalarTerms.Term μ hK D) :
    Integrable (fun ω ↦ process μ hK D basis e e.horizon ω ^ 2) P :=
  (memLp_terminal μ hK D basis e).integrable_sq

/-- Every selected original sample path of this finite scalar process is continuous. -/
theorem continuous_process (e : ColoredScalarTerms.Term μ hK D) (ω : Ω) :
    Continuous (fun t ↦ process μ hK D basis e t ω) :=
  GivenScalarIntegral.continuous_process μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field ω

/-- The same original finite scalar process is a martingale in the original completed past. -/
theorem martingale_process (e : ColoredScalarTerms.Term μ hK D) :
    Martingale (process μ hK D basis e) D.filtration P :=
  GivenScalarIntegral.martingale_process μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field

/-- The actual original signed covariance Itô energy holds up to the original horizon. -/
theorem process_energy (e : ColoredScalarTerms.Term μ hK D) (t : NNReal) (ht : t ≤ e.horizon) :
    (∫ ω, process μ hK D basis e t ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, ∫ z, e.field (q,y) * e.field (q,z) *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ
          ∂(GivenScalarIntegral.timeMeasure t).prod P :=
  GivenScalarIntegral.process_energy μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field t ht

/-- The genuine original adjoint divergence equals this same original finite scalar integral. -/
theorem divergence_ae (e : ColoredScalarTerms.Term μ hK D) :
    (GaussianDivergence.divergence D basis
      ⟨ScalarSkorohod.Colored.temporal μ hK D e.horizon e.field e.membership,
        ScalarSkorohod.Colored.mem_domain μ hK D basis e.horizon e.field e.membership
          e.measurable_field e.admissible_field e.adapted_field⟩).val =ᵐ[P]
      process μ hK D basis e e.horizon :=
  ScalarSkorohod.Colored.divergence_ae μ hK D basis e.horizon e.field e.membership
    e.measurable_field e.admissible_field e.adapted_field
end BCCK.ColoredScalarTermProcess
