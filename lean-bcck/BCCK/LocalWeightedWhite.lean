module
public import BCCK.HorizonScalarMoments
public import BCCK.WeightedWhiteBracket
public import BCCK.LocalScalarIntegralCongruence

/-! # Source-window weighted white moments on original time, space and samples -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.LocalWeightedWhite

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (G : ℝ × X → ℝ) (hG : Measurable G)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
local notation "ν" => GivenWhiteScalarIntegral.timeMeasure T
local notation "V" => HorizonScalarMoments.field T U
local notation "vm" => HorizonScalarMoments.measurable_field T U hU
local notation "vp" => HorizonScalarMoments.integrable_moment T U p (zero_lt_two.trans_le hp) hi
local notation "vb" => HorizonScalarMoments.moment_le T U p M (zero_lt_two.trans_le hp) hM hb
local notation "va" => HorizonScalarMoments.adapted_field T U D μ ha
local notation "FG" => RandomCovarianceEnergy.temporalWeighted G U
local notation "FV" => RandomCovarianceEnergy.temporalWeighted G V
local notation "weight" => fun z : ℝ × X ↦ G z ^ (2 : ℕ)

include D in
omit [P.IsComplete] in
/-- The actual local white coefficient is unchanged by the moment-window extension. -/
theorem local_ae : FV =ᵐ[(((ν).prod P).prod μ)] FG := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply LocalScalarIntegralCongruence.product_ae (ν) P μ
  filter_upwards [HorizonScalarMoments.ae_field T U] with t ht ω y
  change G (t,y) * V ((t,ω),y) = G (t,y) * U ((t,ω),y)
  rw [ht ω y]

include D hG hU hp hM hi hb in
omit [P.IsComplete] in
/-- The finite source moment and deterministic energy bounds give the genuine original white L² integrand. -/
theorem membership (hA : Integrable weight ((ν).prod μ)) :
    MemLp FG 2 (((ν).prod P).prod μ) :=
  (WeightedWhiteBracket.membership μ D T G hG V vm p M hp vp vb hA).ae_eq
    (local_ae μ D T G U)

local notation "integralValue" => fun hA ↦ GivenWhiteScalarIntegral.process μ D basis T FG
  (membership μ D T G hG U hU p M hp hM hi hb hA)
  (RandomCovarianceEnergy.measurable_temporalWeighted hG hU)
  (WeightedWhiteBracket.adapted_weighted μ D T G U ha) T

/-- The source local moment window suffices for the exact weighted white estimate. -/
theorem integral_moment (hA : Integrable weight ((ν).prod μ)) :
    Integrable (fun ω ↦ |(integralValue) hA ω| ^ p) P ∧
      (∫ ω, |(integralValue) hA ω| ^ p ∂P) ≤ GivenGridBracket.constant p * M *
        (∫ z, weight z ∂(ν).prod μ) ^ (p/2) := by
  have h := WeightedWhiteBracket.integral_moment μ D basis T G hG V vm
    p M hp vp vb va hA
  have he := LocalScalarIntegralCongruence.White.process_eq μ D basis T
    (WeightedWhiteBracket.membership μ D T G hG V vm p M hp vp vb hA)
    (membership μ D T G hG U hU p M hp hM hi hb hA)
    (RandomCovarianceEnergy.measurable_temporalWeighted hG vm)
    (RandomCovarianceEnergy.measurable_temporalWeighted hG hU)
    (WeightedWhiteBracket.adapted_weighted μ D T G V va)
    (WeightedWhiteBracket.adapted_weighted μ D T G U ha)
    (local_ae μ D T G U)
  simpa only [he] using h

/-- This is the source squared moment with only the original finite local moment bound. -/
theorem integral_moment_root (hA : Integrable weight ((ν).prod μ)) :
    (∫ ω, |(integralValue) hA ω| ^ p ∂P) ^ (2/p) ≤
      GivenGridBracket.constant p ^ (2/p) * M ^ (2/p) * (∫ z, weight z ∂(ν).prod μ) :=
  WeightedBracketMoments.moment_root_le (zero_lt_two.trans_le hp)
    (GivenGridBracket.constant_pos p hp).le hM (integral_nonneg (fun _ ↦ sq_nonneg _))
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_moment μ D basis T G hG U hU p M hp hM hi hb ha hA).2

end BCCK.LocalWeightedWhite
