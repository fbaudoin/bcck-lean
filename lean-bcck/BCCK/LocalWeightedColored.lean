module
public import BCCK.HorizonScalarMoments
public import BCCK.WeightedColoredBracket
public import BCCK.LocalScalarIntegralCongruence

/-! # Source-window weighted colored moments on original time, space and samples -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.LocalWeightedColored

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
local notation "νT" => GivenScalarIntegral.timeMeasure T
local notation "V" => HorizonScalarMoments.field T U
local notation "vm" => HorizonScalarMoments.measurable_field T U hU
local notation "vp" => HorizonScalarMoments.integrable_moment T U p (zero_lt_two.trans_le hp) hi
local notation "vb" => HorizonScalarMoments.moment_le T U p M (zero_lt_two.trans_le hp) hM hb
local notation "va" => HorizonScalarMoments.adapted_field T U D μ ha
local notation "FG" => RandomCovarianceEnergy.temporalWeighted G U
local notation "FV" => RandomCovarianceEnergy.temporalWeighted G V
local notation "E" => AdmissibleJointFields.energy νT μ (K := K) G
local notation "PM" => fun f ↦ AdmissibleJointFields.physical μ (K := K) f
local notation "ρ" => (((νT).prod P).prod μ)

omit [MeasurableSpace X] [MeasurableSpace Ω] [SigmaFinite μ] [P.IsComplete] in
/-- On the source interval every original spatial test is literally the same test. -/
theorem local_sections : ∀ᵐ t ∂νT, ∀ ω y, FV ((t,ω),y) = FG ((t,ω),y) := by
  filter_upwards [HorizonScalarMoments.ae_field T U] with t ht ω y
  change G (t,y) * V ((t,ω),y) = G (t,y) * U ((t,ω),y)
  rw [ht ω y]

include D in
omit [P.IsComplete] in
/-- The same local spatial tests have identical original signed covariance potentials. -/
theorem local_ae : PM FV =ᵐ[ρ] PM FG := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact LocalScalarIntegralCongruence.Colored.physical_ae (K := K) μ T (local_sections T G U)

include D hK hG hU hp hM hi hb in
omit [P.IsComplete] in
/-- The finite source moment and energy bounds give actual original full colored test sections. -/
theorem membership (hfin : E < ∞) :
    (∀ᵐ q ∂(νT).prod P, AdmissibleTests.Admissible μ K (fun y ↦ FG (q,y))) ∧
      MemLp (PM FG) 2 ρ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨hadm,hLp⟩ := WeightedColoredBracket.membership μ hK D T G hG V vm p M hp vp vb hM hfin
  refine ⟨?_,hLp.ae_eq (local_ae μ hK D T G U)⟩
  have he := (Measure.quasiMeasurePreserving_fst (μ := νT) (ν := P)).ae (local_sections T G U)
  filter_upwards [he,hadm] with q hq hq'
  exact (funext (hq q.2)) ▸ hq'

local notation "origValue" => fun hfin ↦ GivenScalarIntegral.process μ hK D basis T FG
  (membership μ hK D T G hG U hU p M hp hM hi hb hfin).2
  (RandomCovarianceEnergy.measurable_temporalWeighted hG hU)
  (membership μ hK D T G hG U hU p M hp hM hi hb hfin).1
  (WeightedColoredBracket.adapted_weighted μ hK D T G U ha) T

/-- The original source-window weighted colored Itô integral has the full covariance-energy estimate. -/
theorem integral_moment (hfin : E < ∞) :
    Integrable (fun ω ↦ |(origValue) hfin ω| ^ p) P ∧
      (∫ ω, |(origValue) hfin ω| ^ p ∂P) ≤ GivenGridBracket.constant p * M * (E).toReal ^ (p/2) := by
  let v := WeightedColoredBracket.membership μ hK D T G hG V vm p M hp vp vb hM hfin
  let u := membership μ hK D T G hG U hU p M hp hM hi hb hfin
  have h := WeightedColoredBracket.integral_moment μ hK D basis T G hG V vm
    p M hp vp vb va hM hfin
  have he := LocalScalarIntegralCongruence.Colored.process_eq μ hK D basis T v.2 u.2
    (RandomCovarianceEnergy.measurable_temporalWeighted hG vm)
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU) v.1 u.1
    (WeightedColoredBracket.adapted_weighted μ hK D T G V va)
    (WeightedColoredBracket.adapted_weighted μ hK D T G U ha)
    (local_ae μ hK D T G U)
  simpa only [he] using h

/-- The squared Lp moment uses the original deterministic absolute covariance energy. -/
theorem integral_moment_root (hfin : E < ∞) :
    (∫ ω, |(origValue) hfin ω| ^ p ∂P) ^ (2/p) ≤
      GivenGridBracket.constant p ^ (2/p) * M ^ (2/p) * (E).toReal :=
  WeightedBracketMoments.moment_root_le (zero_lt_two.trans_le hp)
    (GivenGridBracket.constant_pos p hp).le hM ENNReal.toReal_nonneg
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_moment μ hK D basis T G hG U hU p M hp hM hi hb ha hfin).2

end BCCK.LocalWeightedColored
