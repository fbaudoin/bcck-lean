module
public import BCCK.TimeWeightedWhiteHeatEnergy
public import BCCK.GivenRandomRieszHeatConvolution
public import BCCK.WhiteScalarTerms
public import BCCK.SourceHeatKernelProperties

/-! # Finite time-dependent recurrence RHS gives the original white integral -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.TimeWeightedWhiteFiniteTerm

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C*t^(-r))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (x : X) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (M : ℝ → ℝ)
  (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
    (∫⁻ ω, ENNReal.ofReal (U ((s,ω),y)^2) ∂P) ≤ ENNReal.ofReal (M s))

local notation "ν" => GivenWhiteScalarIntegral.timeMeasure T
local notation "G" => AdditiveHeatConvolution.kernel p T x
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U
local notation "B" => ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (M s) *
  ENNReal.ofReal ((C * 2^(-r)) * (T-s)^(-r))

include heat hu hU hsecond D in
omit [P.IsComplete] in
theorem energy_le :
    (∫⁻ q, ENNReal.ofReal ((Φ q)^2) ∂(((ν).prod P).prod μ)) ≤ B := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hle : ((ν).prod P).prod μ ≤ (TemporalNoise.timeMeasure.prod P).prod μ :=
    Measure.prod_mono (Measure.prod_mono (GivenRandomRieszHeatConvolution.local_le T) le_rfl) le_rfl
  exact (lintegral_mono' hle le_rfl).trans
    (TimeWeightedWhiteHeatEnergy.energy_le P μ p heat.measurable heat.symmetric
      heat.chapman r C hu T x U hU M hsecond)

include heat hu hU hsecond D in
/-- The finite right hand side gives original L² membership and the finite integral of the same adapted field. -/
theorem exists_term
    (ha : ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
    (hfin : B < ⊤) :
    ∃ e : WhiteScalarTerms.Term (P := P) μ D, e.horizon = T ∧ e.field = Φ ∧
      ENNReal.ofReal (∫ ω, WhiteScalarTerms.value basis e ω ^ 2 ∂P) ≤ B := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hm := RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p heat.measurable T x) hU
  have hE := energy_le μ p heat r C hu D T x U hU M hsecond
  have huL : MemLp Φ 2 (((ν).prod P).prod μ) := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    have hI := integrable_toReal_of_lintegral_ne_top ((hm.pow_const 2).ennreal_ofReal).aemeasurable
      (hE.trans_lt hfin).ne
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hI
  let e : WhiteScalarTerms.Term (P := P) μ D :=
    ⟨T,Φ,huL,hm,ha.mono fun s hs ↦ hs.mono fun y hy ↦ hy.const_mul (G (s,y))⟩
  refine ⟨e,rfl,rfl,?_⟩
  have hs := GivenWhiteScalarIntegral.process_energy μ D basis T Φ huL hm e.adapted_field T le_rfl
  change (∫ ω, WhiteScalarTerms.value basis e ω^2 ∂P) = _ at hs
  rw [hs, ← integral_prod _ huL.integrable_sq, ofReal_integral_eq_lintegral_ofReal (by simpa using huL.integrable_sq)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hE

end BCCK.TimeWeightedWhiteFiniteTerm
