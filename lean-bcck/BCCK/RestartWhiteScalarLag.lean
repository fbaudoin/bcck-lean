module
public import BCCK.RestartLagTarget
public import BCCK.WhiteScalarTerms
public import BCCK.SampleL2TimeSections

/-! The actual physical white scalar cutoff classes translate on the same sample. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartWhiteScalarLag

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (a : ℝ≥0)
    {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "m" => (ν).prod P
local notation "A" => Ioi a ×ˢ (univ : Set Ω)
local notation "hA" => measurableSet_Ioi.prod MeasurableSet.univ

private theorem sections (D₀ : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (e : WhiteScalarTerms.Term μ D₀) :
    letI : IsProbabilityMeasure P := D₀.gaussian.isProbabilityMeasure
    ∀ᵐ q ∂m, ∀ᵐ z ∂μ, (WhiteScalarTerms.target basis e).val q z =
      WhiteScalarTerms.physical e (q,z) := by
  let : IsProbabilityMeasure P := D₀.gaussian.isProbabilityMeasure
  let v := (WhiteScalarTerms.target basis e).val
  have h₁ := Measure.ae_ae_of_ae_prod (WhiteScalarTerms.target_ae basis e)
  have h₂ := NestedL2Sections.embedding_sections m μ v
  filter_upwards [h₁,h₂] with q h₁ h₂
  filter_upwards [h₁,h₂] with z h₁ h₂
  exact h₂.symm.trans h₁

/-- A literal scalar translation of both physical cutoff representatives gives
equality of their actual original completed predictable targets. -/
theorem target_eq (e : WhiteScalarTerms.Term μ D) (e' : WhiteScalarTerms.Term μ (D'))
    (h : ∀ q : (ℝ≥0 × Ω) × X,
      WhiteScalarTerms.physical e q = if a < q.1.1 then
        WhiteScalarTerms.physical e' ((q.1.1-a,q.1.2),q.2) else 0) :
    RestartLagTarget.shift D a (WhiteScalarTerms.target basis e') = WhiteScalarTerms.target basis e := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hE := (ae_restrict_iff' hA).mp
    ((RestartLagLp.preserving_product P a).quasiMeasurePreserving.ae
      (sections μ basis (D') e'))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [RestartLagTarget.shift_ae D a (WhiteScalarTerms.target basis e'),
      sections μ basis D e,hE] with q hS h0 hE
  rw [hS]
  apply Lp.ext
  by_cases hq : a < q.1
  · have hq' : q ∈ (A) := ⟨hq,mem_univ _⟩
    rw [indicator_of_mem hq']
    have h₁ := hE hq'
    filter_upwards [h₁,h0] with z h₁ h0
    rw [h₁,h0,h (q,z),ite_eq_left hq]
  · have hq' : q ∉ (A) := fun h ↦ hq h.1
    rw [indicator_of_notMem hq']
    filter_upwards [Lp.coeFn_zero ℝ 2 μ,h0] with z hZ h0
    rw [hZ,h0,h (q,z),ite_eq_right hq]
    rfl

end BCCK.RestartWhiteScalarLag
