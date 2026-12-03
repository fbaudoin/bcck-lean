module
public import BCCK.PredictableIntegralSupport
public import PAM.HorizonMartingale

/-! Original predictable past and late parts with their exact conditional stochastic integrals. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.OriginalRestartCutoff

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "F" => PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "I" => GivenChronologicalCreation.integral D basis

/-- Restriction on the genuine original predictable space. -/
def past (s : ℝ≥0) : GivenChronologicalCreation.Target D →L[ℝ]
    GivenChronologicalCreation.Target D :=
  PAM.PredictableRestriction.horizon D.filtration P s

omit [CompleteSpace H] in
theorem past_ae (s : ℝ≥0) (u : GivenChronologicalCreation.Target D) :
    (past D s u).val =ᵐ[ν] (Ioc (0 : ℝ≥0) s ×ˢ (univ : Set Ω)).indicator u.val :=
  PAM.PredictableRestriction.horizon_ae_eq D.filtration P s u

/-- The genuine late portion is the original predictable class vanishing on the past. -/
def late (s : ℝ≥0) : GivenChronologicalCreation.Target D →L[ℝ]
    GivenChronologicalCreation.Target D := ContinuousLinearMap.id ℝ (GivenChronologicalCreation.Target D) - past D s

omit [CompleteSpace H] in
theorem late_ae (s : ℝ≥0) (u : GivenChronologicalCreation.Target D) :
    (late D s u).val =ᵐ[ν]
      (fun q ↦ if q ∈ Ioc (0 : ℝ≥0) s ×ˢ (univ : Set Ω) then 0 else u.val q) := by
  have hv := Lp.coeFn_sub u.val (past D s u).val
  filter_upwards [hv,past_ae D s u] with q hv hp
  change (u.val - (past D s u).val) q = _
  rw [hv]
  change u.val q - (past D s u).val q = _
  rw [hp]
  split
  · rename_i hq
    rw [indicator_of_mem hq,sub_self]
  · rename_i hq
    rw [indicator_of_notMem hq,sub_zero]

/-- The actual completed past integral is the conditional expectation of the full
source integral for a genuinely terminally supported predictable target. -/
theorem condExp_past (u : GivenChronologicalCreation.Target D)
    (s t : ℝ≥0) (hs : s ≤ t)
    (hu : (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    P[(I u : Ω → ℝ) | D.filtration s] =ᵐ[P] I (past D s u) := by
  let f := (E).symm u
  have h := PAM.HorizonMartingale.condExp_atTime G N hs f
  rw [← IsonormalFiltration.filtration_eq D basis] at h
  have ht : PAM.HorizonStochasticIntegral.atTime G N t f = I u := by
    change PAM.FullPredictableIntegral.integral G N (PAM.PredictableRestriction.horizon F P t f) = _
    rw [PredictableIntegralSupport.generic_horizon_eq D basis t u hu]
    rfl
  have hpa : E (PAM.PredictableRestriction.horizon F P s f) = past D s u := by
    apply Subtype.ext
    apply Lp.ext
    have hf := GivenChronologicalCreation.predictableEquivalence_ae D basis f
    have hv := GivenChronologicalCreation.predictableEquivalence_ae D basis
      (PAM.PredictableRestriction.horizon F P s f)
    have hh := PAM.PredictableRestriction.horizon_ae_eq F P s f
    have hfu : (E f).val = u.val := congrArg Subtype.val ((E).apply_symm_apply u)
    rw [hfu] at hf
    filter_upwards [hf,hv,hh,past_ae D s u] with q hf hv hh hp
    rw [hv,hh,hp]
    by_cases hq : q ∈ Ioc (0 : ℝ≥0) s ×ˢ (univ : Set Ω)
    · rw [indicator_of_mem hq,indicator_of_mem hq]
      exact hf.symm
    · rw [indicator_of_notMem hq,indicator_of_notMem hq,(SE).map_zero]
  have hsa : PAM.HorizonStochasticIntegral.atTime G N s f = I (past D s u) := by
    rw [← hpa]
    change PAM.FullPredictableIntegral.integral G N (PAM.PredictableRestriction.horizon F P s f) =
      PAM.FullPredictableIntegral.integral G N ((E).symm (E (PAM.PredictableRestriction.horizon F P s f)))
    rw [(E).symm_apply_apply]
  rwa [ht,hsa] at h

/-- The original late integral is the full integral minus its original conditional mean. -/
theorem conditional_decomposition (u : GivenChronologicalCreation.Target D)
    (s t : ℝ≥0) (hs : s ≤ t)
    (hu : (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    (I u : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ P[(I u : Ω → ℝ) | D.filtration s] ω + I (late D s u) ω) := by
  have hl : I (late D s u) = I u - I (past D s u) := (I).map_sub _ _
  filter_upwards [condExp_past D basis u s t hs hu,
    Lp.coeFn_sub (I u) (I (past D s u))] with ω h hL
  rw [h,hl,hL]
  change (I u) ω = (I (past D s u)) ω + ((I u) ω - (I (past D s u)) ω)
  ring

end BCCK.OriginalRestartCutoff
