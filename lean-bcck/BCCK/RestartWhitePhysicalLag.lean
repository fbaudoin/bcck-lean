module
public import BCCK.RestartWhiteScalarLag
public import BCCK.AdditiveHeatConvolution

/-! Literal translation of the original white heat integrand and its terminal cutoff. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartWhitePhysicalLag

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (p : ℝ → X → X → ℝ)
    (a T : ℝ≥0) (hAT : a ≤ T) (x : X)
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)

include hAT in
/-- The actual terminal physical coefficient translates at every sample and
point for a relative heat field which agrees with the original elapsed-time reading. -/
theorem physical_eq (e : WhiteScalarTerms.Term μ D) (e' : WhiteScalarTerms.Term μ (D'))
    (u v : (ℝ × Ω) × X → ℝ)
    (hu : ∀ t ≤ (a:ℝ), ∀ ω z, u ((t,ω),z) = 0)
    (hv : ∀ t ≥ (a:ℝ), ∀ ω z, u ((t,ω),z) = v ((t-(a:ℝ),ω),z))
    (he : e.horizon = T) (he' : e'.horizon = T-a)
    (h₁ : e.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) u)
    (h₂ : e'.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p (T-a : ℝ≥0) x) v) :
    ∀ q : (ℝ≥0 × Ω) × X,
      WhiteScalarTerms.physical e q = if a < q.1.1 then
        WhiteScalarTerms.physical e' ((q.1.1-a,q.1.2),q.2) else 0 := by
  rintro ⟨⟨s,ω⟩,z⟩
  by_cases hs : a < s
  · have hsR : (a:ℝ) < s := NNReal.coe_lt_coe.mpr hs
    have hst : ((s-a : ℝ≥0):ℝ) = (s:ℝ)-(a:ℝ) := NNReal.coe_sub hs.le
    have hT : ((T-a : ℝ≥0):ℝ) = (T:ℝ)-(a:ℝ) := NNReal.coe_sub hAT
    have hco : (s:ℝ)-(a:ℝ) ≤ (T:ℝ)-(a:ℝ) ↔ (s:ℝ) ≤ (T:ℝ) := sub_le_sub_iff_right _
    have hlag : (T:ℝ)-(a:ℝ) - ((s:ℝ)-(a:ℝ)) = (T:ℝ)-(s:ℝ) := by ring
    have hmem : (s:ℝ) ∈ Ioo 0 (T:ℝ) ↔
        (s:ℝ)-(a:ℝ) ∈ Ioo 0 ((T:ℝ)-(a:ℝ)) := by
      have h₀ : 0 < (s:ℝ) := a.property.trans_lt hsR
      have h₁ : 0 < (s:ℝ)-(a:ℝ) := sub_pos.mpr hsR
      simp only [mem_Ioo,h₀,h₁,true_and,sub_lt_sub_iff_right]
    simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,
      WhiteScalarProduct.cutoff,WhiteScalarProduct.timeMap,ite_eq_left hs,he,he',h₁,h₂,
      RandomCovarianceEnergy.temporalWeighted,AdditiveHeatConvolution.kernel,hst,hT,hco,
      ← hmem,hlag,hv s hsR.le ω z]
  · have hsR : (s:ℝ) ≤ a := NNReal.coe_le_coe.mpr (le_of_not_gt hs)
    have hsT : (s:ℝ) ≤ T := hsR.trans (NNReal.coe_le_coe.mpr hAT)
    simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical,
      WhiteScalarProduct.cutoff,WhiteScalarProduct.timeMap,ite_eq_right hs,he,h₁,
      ite_eq_left hsT,RandomCovarianceEnergy.temporalWeighted,hu s hsR ω z,mul_zero]

end BCCK.RestartWhitePhysicalLag
