module
public import BCCK.ColoredChaosAdapted
public import BCCK.ColoredChaosMomentRate
public import BCCK.LocalWeightedTerms
public import BCCK.GivenRandomRieszHeatConvolution

/-! # Genuine scalar Itô convolution of the actual original colored heat-chaos field -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
namespace BCCK.ColoredChaosConvolution

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, k t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable)))

local notation "RK" => RieszKernel.kernel γ k
local notation "MeasK" => RieszKernel.measurable γ k heat.measurable
local notation "F" => ColoredChaosJointField.field μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- The literal original joint field in the scalar convolution's coordinate order. -/
def coefficient (q : (ℝ × Ω) × X) : ℝ := F ((q.1.1,q.2),q.1.2)
local notation "U" => coefficient μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- The literal colored coefficient is jointly measurable on the original time/sample/space. -/
theorem measurable_coefficient : Measurable U :=
  (ColoredChaosJointField.measurable_field μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis).comp
    (by fun_prop)

/-- The actual fixed-parameter coefficient agrees with the original positive-time chaos sum. -/
theorem coefficient_ae (s : ℝ) (hs : 0 < s) (y : X) :
    (fun ω ↦ U ((s,ω),y)) =ᵐ[P]
      ColoredSourceChaosSum.value μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs y :=
  ColoredChaosJointField.field_ae μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs y

/-- All real absolute moments at least two are integrable and uniformly bounded on the source window. -/
theorem finite_window (T : ℝ≥0) (p : ℝ) (hp : 2 ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc (0:ℝ) T, ∀ y : X,
      Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P ∧
      (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M := by
  obtain ⟨M,hM⟩ := ColoredChaosMomentRate.finite_time_moments μ k heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis p hp T
  let ρ := ColoredChaosHigherMoments.critical γ r C β p+1
  have hρ : ColoredChaosHigherMoments.critical γ r C β p < ρ := by dsimp [ρ]; linarith
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro s hs y
  let sn : ℝ≥0 := ⟨s,hs.1.le⟩
  have hi := (ColoredChaosMomentRate.moment_le_exp μ k heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis p hp ρ hρ sn hs.1 y).1
  have he : (fun ω ↦ |U ((s,ω),y)|^p) =ᵐ[P]
      (fun ω ↦ |ColoredSourceChaosSum.value μ k heat r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis s hs.1 y ω|^p) := (coefficient_ae μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs.1 y).mono
    (fun ω h ↦ congrArg (fun a : ℝ ↦ |a|^p) h)
  have hh := hM sn (NNReal.coe_pos.mp hs.1) (NNReal.coe_le_coe.mp hs.2) y
  have hv := hh.trans (le_max_left M 0)
  unfold ColoredChaosMomentRate.moment at hv
  rw [dite_eq_left (show 0 < (sn:ℝ) from hs.1)] at hv
  exact ⟨hi.congr (Filter.EventuallyEq.symm he),(integral_congr_ae he).le.trans hv⟩

/-- The actual colored coefficient is adapted in the literal original finite time window. -/
theorem adapted_coefficient (T : ℝ≥0) :
    ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Eventually.of_forall (fun y ↦
    (ColoredChaosAdapted.field_measurable_at μ k heat r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs.1 y).aestronglyMeasurable)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Ω] [P.IsComplete] in
include heat hu hγ hγr hC hD in
/-- The original finite terminal heat weight has finite full Riesz energy, including zero. -/
theorem energy_finite (T : ℝ≥0) (x : X) :
    AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := RK)
      (AdditiveHeatConvolution.kernel k T x) < ∞ := by
  by_cases ht : 0 < (T:ℝ)
  · exact (lintegral_mono' (GivenRandomRieszHeatConvolution.local_le T) le_rfl).trans_lt
      (AdditiveHeatConvolution.energy_kernel_lt_top μ k heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C hu γ hγ hγr hC hD T ht x)
  · have hT : T = 0 := by exact_mod_cast le_antisymm (le_of_not_gt ht) T.coe_nonneg
    subst T
    simp [AdmissibleJointFields.energy,GivenScalarIntegral.timeMeasure]

/-- The selected local bound is finite and has the same original field everywhere on the window. -/
def windowBound (T : ℝ≥0) : ℝ :=
  Classical.choose (finite_window μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T 2 le_rfl)
local notation "B" => windowBound μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- The genuine selected terminal stochastic term for the same original colored chaos field. -/
def term (T : ℝ≥0) (x : X) : ColoredScalarTerms.Term μ (K := RK) MeasK D :=
  let h := Classical.choose_spec
    (finite_window μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T 2 le_rfl)
  LocalWeightedTerms.Colored.term μ (K := RK) MeasK D T
    (AdditiveHeatConvolution.kernel k T x) (AdditiveHeatConvolution.measurable_kernel k heat.measurable T x)
    U (measurable_coefficient μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis)
    2 (B T) le_rfl h.1 (fun s hs y ↦ (h.2 s hs y).1) (fun s hs y ↦ (h.2 s hs y).2)
    (adapted_coefficient μ k heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T)
    (energy_finite μ k heat r C hu γ hγ hγr hC hD T x)

end BCCK.ColoredChaosConvolution
