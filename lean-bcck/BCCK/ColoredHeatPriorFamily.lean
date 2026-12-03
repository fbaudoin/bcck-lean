module
public import BCCK.ColoredHeatChronology
public import BCCK.ColoredChaosJointField
public import BCCK.ChronologicalScalarKernel
public import BCCK.ChronologicalRecovery
/-! # Genuine all-order original colored chronological priors

The literal scalar initial heat profile and the original positive-order
chronological heat tensors form one all-order family. Its ordered integrals
are exactly the original source chaos coefficients. Actual coefficient
measurability and bounds give measurable, integrable weighted prior families;
no physical convolution identity is supplied as a premise.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatPriorFamily
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "v₀" => HeatInitialProfile.value μ p u₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β

/-- The genuine original chronological prior, including scalar order zero. -/
def kernels (s : ℝ) (hs : 0 < s) (y : X) :
    (n : ℕ) → GivenChronologicalCreation.Kernel D basis n
  | 0 => ChronologicalScalarKernel.scalarKernel D basis (v₀ s y)
  | n+1 => ColoredHeatChronology.orderedKernel μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs y

local notation "Prior" => kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Every original prior integrates to its exact original source coefficient. -/
theorem kernels_integral (s : ℝ) (hs : 0 < s) (y : X) (n : ℕ) :
    GivenChronologicalCreation.orderedIntegral D basis n (Prior s hs y n) =
      HilbertWienerTransport.integral D basis n (Kers s hs y n) := by
  cases n with
  | zero =>
    exact (ChronologicalScalarKernel.ordered_scalar D basis (v₀ s y)).trans
      (HilbertWienerTransport.integral_zero D basis (v₀ s y)).symm
  | succ n =>
    exact (GivenChronologicalCreation.integral_lift D basis n (Prior s hs y (n+1))).symm.trans
      ((ColoredHeatChronology.integral_lift_source μ p k.measurable k.nonneg k.mass
        k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs y).trans
        (MultipleWienerIntegral.integral_symmetric D basis (n+1)
          (Kers s hs y (n+1))))

/-- The original completed prior family is strongly measurable in its actual parameters. -/
theorem stronglyMeasurable_kernels (n : ℕ) : StronglyMeasurable
    (fun a : ColoredChaosJointField.Parameter X ↦ Prior a.val.1 a.property a.val.2 n) := by
  apply ChronologicalRecovery.stronglyMeasurable_of_ordered D basis n
  have h := ColoredChaosJointField.stronglyMeasurable_term μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n
  simpa only [kernels_integral] using h

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Original source energies bound every actual chronological prior. -/
theorem norm_kernels_sq_le (ρ : ℝ) (hρ : 0 < ρ)
    (s : ℝ) (hs : 0 < s) (y : X) (n : ℕ) :
    ‖Prior s hs y n‖ ^ 2 ≤ (lpNorm u₀ ∞ μ) ^ 2 *
      (ColoredHeatChainEnergy.lagConstant γ r C ρ β) ^ n * Real.exp (ρ * s) := by
  have h := ColoredSourceChaosSum.norm_integral_sq_le μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ρ hρ s hs y n
  rw [← kernels_integral μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs y n,
    (GivenChronologicalCreation.orderedIntegral D basis n).norm_map] at h
  exact h

/-- Every integrable scalar spatial weight gives a genuine Bochner-integrable prior curve. -/
theorem integrable_weighted (s : ℝ) (hs : 0 < s) (n : ℕ)
    (w : X → ℝ) (hw : Integrable w μ) :
    Integrable (fun y ↦ w y • Prior s hs y n) μ := by
  have hm := (stronglyMeasurable_kernels μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n).comp_measurable
      (show Measurable (fun y : X ↦ (⟨(s,y),hs⟩ : ColoredChaosJointField.Parameter X)) by
        fun_prop)
  apply hw.smul_bdd (Real.sqrt ((lpNorm u₀ ∞ μ) ^ 2 *
    (ColoredHeatChainEnergy.lagConstant γ r C 1 β) ^ n * Real.exp s)) hm.aestronglyMeasurable
  apply ae_of_all
  intro y
  have h := Real.sqrt_le_sqrt
    (norm_kernels_sq_le μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
      1 zero_lt_one s hs y n)
  simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), one_mul] using h

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual ordered integral retains the literal weighted original coefficient integral. -/
theorem ordered_integral_weighted (s : ℝ) (hs : 0 < s) (n : ℕ) (w : X → ℝ) :
    GivenChronologicalCreation.orderedIntegral D basis n (∫ y, w y • Prior s hs y n ∂μ) =
      ∫ y, w y • HilbertWienerTransport.integral D basis n (Kers s hs y n) ∂μ := by
  have h := (GivenChronologicalCreation.orderedIntegral D basis n).integral_comp_comm (μ := μ)
    (fun y ↦ w y • Prior s hs y n)
  simpa only [map_smul, kernels_integral] using h.symm

end BCCK.ColoredHeatPriorFamily
