module
public import BCCK.GivenScalarIntegral
public import BCCK.GivenWhiteScalarIntegral

/-! # Congruence of the actual original finite scalar integrals -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace BCCK.LocalScalarIntegralCongruence

/-- Timewise agreement of all sections gives agreement on the actual original nested product. -/
theorem product_ae {X Ω V : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure ℝ) (P : Measure Ω) (μ : Measure X) [SFinite P] [SFinite μ]
    {f g : (ℝ × Ω) × X → V} (he : ∀ᵐ t ∂ν, ∀ ω y, f ((t,ω),y) = g ((t,ω),y)) :
    f =ᵐ[(ν.prod P).prod μ] g := by
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := P)).ae he
  have h₂ := (Measure.quasiMeasurePreserving_fst (μ := ν.prod P) (ν := μ)).ae h₁
  exact h₂.mono (fun q h ↦ h q.1.2 q.2)

namespace Colored
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) {f g : (ℝ × Ω) × X → ℝ}
local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "ρ" => (((ν).prod P).prod μ)
local notation "F" => AdmissibleJointFields.physical μ (K := K) f
local notation "G" => AdmissibleJointFields.physical μ (K := K) g

omit [P.IsComplete] in
/-- Agreement of all original spatial tests gives the same actual signed potentials a.e. -/
theorem physical_ae [SFinite P] (he : ∀ᵐ t ∂ν, ∀ ω y, f ((t,ω),y) = g ((t,ω),y)) :
    F =ᵐ[ρ] G := by
  apply product_ae (ν) P μ
  filter_upwards [he] with s hs ω x
  have hfg : (fun y ↦ f ((s,ω),y)) = fun y ↦ g ((s,ω),y) := funext (hs ω)
  change AdmissiblePotential.potential μ K (fun y ↦ f ((s,ω),y)) x =
    AdmissiblePotential.potential μ K (fun y ↦ g ((s,ω),y)) x
  rw [hfg]

omit [P.IsComplete] in
/-- Original signed-potential representatives of the same class recover the same full Hilbert field. -/
theorem field_eq (hf : MemLp F 2 ρ) (hg : MemLp G 2 ρ) (he : F =ᵐ[ρ] G) :
    GivenScalarIntegral.field μ hK D T f hf = GivenScalarIntegral.field μ hK D T g hg := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  unfold GivenScalarIntegral.field AdmissibleJointFields.field
  congr 1
  exact Lp.ext (hf.coeFn_toLp.trans (he.trans hg.coeFn_toLp.symm))

variable
  (hf : MemLp (AdmissibleJointFields.physical μ (K := K) f) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ))
  (hg : MemLp (AdmissibleJointFields.physical μ (K := K) g) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ))
  (fm : Measurable f) (gm : Measurable g)
  (fd : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ K (fun y ↦ f (q,y)))
  (gd : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ K (fun y ↦ g (q,y)))
  (fa : ∀ᵐ t ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ f ((t,ω),y)) P)
  (ga : ∀ᵐ t ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ g ((t,ω),y)) P)

/-- Local congruence preserves the actual original colored process, including its chosen version. -/
theorem process_eq (he : F =ᵐ[ρ] G) :
    GivenScalarIntegral.process μ hK D basis T f hf fm fd fa =
      GivenScalarIntegral.process μ hK D basis T g hg gm gd ga := by
  have h := field_eq μ hK D T hf hg he
  have hr : GivenScalarIntegral.raw μ hK D T f hf = GivenScalarIntegral.raw μ hK D T g hg := by
    funext t ω
    exact congrArg (fun u : Lp (AdmissibleJointFields.Hilbert μ hK) 2 ((ν).prod P) ↦
      u ((t : ℝ),ω)) h
  unfold GivenScalarIntegral.process
  congr 1

end Colored

namespace White
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) {f g : (ℝ × Ω) × X → ℝ}
  (hf : MemLp f 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ))
  (hg : MemLp g 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ))
local notation "ν" => GivenWhiteScalarIntegral.timeMeasure T
local notation "ρ" => (((ν).prod P).prod μ)

omit [P.IsComplete] in
/-- Equal original scalar product classes determine equal original spatial Hilbert fields. -/
theorem field_eq (he : f =ᵐ[ρ] g) :
    GivenWhiteScalarIntegral.field μ D T f hf = GivenWhiteScalarIntegral.field μ D T g hg := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  unfold GivenWhiteScalarIntegral.field
  congr 1
  exact Lp.ext (hf.coeFn_toLp.trans (he.trans hg.coeFn_toLp.symm))

variable (fm : Measurable f) (gm : Measurable g)
  (fa : ∀ᵐ t ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ f ((t,ω),y)) P)
  (ga : ∀ᵐ t ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ g ((t,ω),y)) P)

/-- Local congruence preserves the actual original white process and its chosen version. -/
theorem process_eq (he : f =ᵐ[ρ] g) :
    GivenWhiteScalarIntegral.process μ D basis T f hf fm fa =
      GivenWhiteScalarIntegral.process μ D basis T g hg gm ga := by
  have h := field_eq μ D T hf hg he
  have hr : GivenWhiteScalarIntegral.raw μ D T f hf = GivenWhiteScalarIntegral.raw μ D T g hg := by
    funext t ω
    exact congrArg (fun u : Lp (Lp ℝ 2 μ) 2 ((ν).prod P) ↦ u ((t : ℝ),ω)) h
  unfold GivenWhiteScalarIntegral.process
  congr 1

end White

end BCCK.LocalScalarIntegralCongruence
