module
public import BCCK.TimeWeightedHeatEnergy
public import BCCK.GivenRandomRieszHeatConvolution
public import BCCK.ColoredScalarTermProcess
public import BCCK.SourceHeatKernelProperties

/-! # The finite time-dependent recurrence RHS gives the original colored integral -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.TimeWeightedColoredFiniteTerm

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (T : ℝ≥0) (x : X) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (M : ℝ → ℝ) (hM : ∀ s, 0 ≤ M s)
  (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
    (∫⁻ ω, ENNReal.ofReal (U ((s,ω),y)^2) ∂P) ≤ ENNReal.ofReal (M s))

local notation "hK" => RieszKernel.measurable γ p heat.measurable
local notation "RK" => RieszKernel.kernel γ p
local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "G" => AdditiveHeatConvolution.kernel p T x
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U
local notation "B" => ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (M s) *
  ENNReal.ofReal (HeatExponentialEnergy.coefficient γ r C * (T-s)^(2*γ-r))

include hu hγ hγr hC hU hM hsecond D in
omit [P.IsComplete] in
theorem energy_le :
    AdmissibleJointFields.energy ((ν).prod P) μ (K := RK) Φ ≤ B := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hle : (ν).prod P ≤ TemporalNoise.timeMeasure.prod P :=
    Measure.prod_mono (GivenRandomRieszHeatConvolution.local_le T) le_rfl
  exact (lintegral_mono' hle le_rfl).trans
    (TimeWeightedHeatEnergy.energy_le P μ p heat.measurable heat.nonneg heat.mass heat.symmetric
      heat.chapman r C hu γ hγ hγr hC T x U hU M hM hsecond)

include hu hγ hγr hC hU hM hsecond D in
omit [P.IsComplete] in
theorem membership (hfin : B < ⊤) :
    (∀ᵐ q ∂(ν).prod P, AdmissibleTests.Admissible μ RK (fun y ↦ Φ (q,y))) ∧
    MemLp (AdmissibleJointFields.physical μ (K := RK) Φ) 2 (((ν).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact JointCovarianceEnergy.membership_of_energy μ hK ((ν).prod P)
    (RandomCovarianceEnergy.measurable_temporalWeighted (AdditiveHeatConvolution.measurable_kernel p
      heat.measurable T x) hU)
    ((energy_le μ p heat r C hu γ hγ hγr hC D T x U hU M hM hsecond).trans_lt hfin)

include hu hγ hγr hC hU hM hsecond D in
/-- The finite right hand side gives the original finite stochastic integral of the same adapted field. -/
theorem exists_term
    (ha : ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)
    (hfin : B < ⊤) :
    ∃ e : ColoredScalarTerms.Term (P := P) μ (K := RK) hK D, e.horizon = T ∧ e.field = Φ ∧
      ENNReal.ofReal (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) ≤ B := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have m := membership μ p heat r C hu γ hγ hγr hC D T x U hU M hM hsecond hfin
  have hm := RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p heat.measurable T x) hU
  have ha' : ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s,ω),y)) P :=
    ha.mono fun s hs ↦ hs.mono fun y hy ↦ hy.const_mul (G (s,y))
  let e : ColoredScalarTerms.Term (P := P) μ (K := RK) hK D := ⟨T,Φ,m.2,hm,m.1,ha'⟩
  refine ⟨e,rfl,rfl,?_⟩
  have h := ColoredScalarTermProcess.process_energy μ hK D basis e e.horizon le_rfl
  change (∫ ω, ColoredScalarTerms.value basis e ω ^ 2 ∂P) =
    ∫ q : ℝ × Ω, ∫ y, ∫ z, Φ (q,y) * Φ (q,z) *
      (AdmissibleTests.covariance μ RK y z).toReal ∂μ ∂μ ∂(ν).prod P at h
  rw [h, ← AdmissibleJointFields.inner_fields ((ν).prod P) μ hK m.2 m.2 m.1 m.1,
    real_inner_self_eq_norm_sq]
  exact (JointCovarianceNormBound.field_norm_sq_le ((ν).prod P) μ hK Φ hm m.2 m.1).trans
    (energy_le μ p heat r C hu γ hγ hγr hC D T x U hU M hM hsecond)

end BCCK.TimeWeightedColoredFiniteTerm
