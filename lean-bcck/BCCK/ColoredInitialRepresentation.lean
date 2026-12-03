module
public import BCCK.ColoredInitialTensor
public import BCCK.ColoredInitialSeries
public import BCCK.FundamentalColoredMean
public import BCCK.ColoredChaosJointField
public import BCCK.ProbabilityL2BochnerSections

/-! # Original colored bounded-data readout from the endpoint field -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredInitialRepresentation
open PAM.OrderedWienerTensor
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)
local notation "TN" => TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "I" => FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "V" => FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "O" => ColoredOrderedNorm.ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu
local notation "K" => ColoredSourceChaosSum.kernels μ p heat r C ub γ hγ h2γr hC.le hD f hf hb β
local notation "U" => ColoredSourceChaosSum.value μ p heat r C ub γ hγ h2γr hC.le hD f hf hb β D basis
local notation "F" => ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD f hf hb β D basis
local notation "Z" => FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Spatial integration of the endpoint mean gives exactly the original initial heat term. -/
theorem integral_zero (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y • I 0 T hT x y ∂μ) = HilbertWienerTransport.integral D basis 0 (K T hT x 0) := by
  let L := PAM.OrderedWienerFull.constant D.indexedNoise
  have he (y : X) : I 0 T hT x y = L (p T x y) := by
    unfold FundamentalColoredWiener.term
    rw [FundamentalColoredMean.kernel_zero μ p heat β r dw c C hc hC
      γ hγ h2γr hD hu T hT x y, HilbertWienerTransport.integral_zero]
  have hL (y : X) : f y • I 0 T hT x y = L (p T x y * f y) := by
    rw [he, mul_comm, ← smul_eq_mul, map_smul]
  simp_rw [hL]
  rw [L.integral_comp_comm (fun y ↦ p T x y * f y)]
  rw [ColoredSourceChaosSum.kernels, HilbertWienerTransport.integral_zero]
  congr 1
  simp [HeatInitialProfile.value, hT, HeatSpatialSmoothing.average]

include hdw hl in
/-- The generated colored Wiener coefficient is the endpoint-integral coefficient. -/
theorem integral_succ (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y • I (n+1) T hT x y ∂μ) = HilbertWienerTransport.integral D basis (n+1) (K T hT x (n+1)) := by
  let L := MultipleWienerIntegral.integral D basis (n+1)
  have hI := ColoredInitialTensor.integrable_ordered μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu f hf hb (n+1) T hT x
  have hS := ColoredInitialTensor.integral_ordered_signed μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu f hf hb (n+1) T hT x
  let J := HilbertWienerTransport.integral D basis (n+1)
  let S := HilbertSymmetrization.projection TN (n+1)
  have he (y : X) : I (n+1) T hT x y = L (O (n+1) T hT x y) := by
    change I (n+1) T hT x y = J (S (O (n+1) T hT x y))
    rw [FundamentalColoredWiener.term]
    apply congrArg J
    apply Subtype.ext
    rw [HilbertSymmetrization.coe_projection]
    unfold FundamentalColoredTensor.kernel ColoredOrderedNorm.ordered
    rfl
  calc
    _ = ∫ y, f y • L (O (n+1) T hT x y) ∂μ := by simp_rw [he]
    _ = L (∫ y, f y • O (n+1) T hT x y ∂μ) := by
      rw [← L.integral_comp_comm hI]
      simp only [map_smul]
    _ = L (ColoredHeatTensor.tensor μ p heat.measurable heat.nonneg heat.mass heat.symmetric
      heat.chapman r C ub γ hγ h2γr hC.le hD f hf hb β (n+1) T hT x) := congrArg L hS
    _ = _ := by
      have hav := ColoredHeatKernelSymmetry.kernel_eq_average μ p heat.measurable heat.nonneg
        heat.mass heat.symmetric heat.chapman r C ub γ hγ h2γr hC.le hD f hf hb β n T hT x
      change J (S _) = J (K T hT x (n+1))
      apply congrArg J
      apply Subtype.ext
      rw [HilbertSymmetrization.coe_projection]
      exact hav.symm

include hdw hl in
/-- The actual positive-order bounded-data solution equals the spatial endpoint
integral on the original noise space. -/
theorem value_eq_integral (T : ℝ) (hT : 0 < T) (x : X) :
    U T hT x = ∫ y, f y • V T hT x y ∂μ := by
  have h₁ := ColoredSourceChaosSum.hasSum_value μ p heat r C ub γ hγ h2γr hC.le hD
    f hf hb β D basis T hT x
  have h₂ := ColoredInitialSeries.hasSum_integral μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis f hf hb T hT x
  have hCoef (n : ℕ) : (∫ y, f y • I n T hT x y ∂μ) =
      HilbertWienerTransport.integral D basis n (K T hT x n) := by
    cases n with
    | zero => exact integral_zero μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis f hf hb T hT x
    | succ n =>
      exact integral_succ μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis f hf hb n T hT x
  exact h₁.unique (by simpa only [hCoef] using h₂)

/-- The spatial endpoint representation holds for the actual jointly measurable scalar fields. -/
theorem field_representation (T : ℝ) (hT : 0 < T) (x : X) :
    (∀ᵐ ω ∂P, Integrable (fun y ↦ f y * Z (⟨(T,(x,y)),hT⟩,ω)) μ) ∧
      (fun ω ↦ F ((T,x),ω)) =ᵐ[P]
        (fun ω ↦ ∫ y, f y * Z (⟨(T,(x,y)),hT⟩,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let G : X → Lp ℝ 2 P := fun y ↦ f y • V T hT x y
  let g : X × Ω → ℝ := fun q ↦ f q.1 * Z (⟨(T,(x,q.1)),hT⟩,q.2)
  have hG := ColoredInitialSeries.integrable_value μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis f hf hb T hT x
  have hg : Measurable g :=
    (hf.comp measurable_fst).mul ((FundamentalColoredJoint.measurable_field μ p heat β
      r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis).comp (by fun_prop))
  have hrep : ∀ᵐ y ∂μ, (G y : Ω → ℝ) =ᵐ[P] (fun ω ↦ g (y,ω)) := by
    apply Filter.Eventually.of_forall
    intro y
    have hz := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis (⟨(T,(x,y)),hT⟩ : FundamentalWhiteJoint.Parameter X)
    filter_upwards [Lp.coeFn_smul (f y) (V T hT x y),hz] with ω hsm hzω
    exact hsm.trans (congrArg (f y * ·) hzω.symm)
  have hSec := ProbabilityL2BochnerSections.sections_integrable μ P G g hG hg hrep
  have hScalar := ProbabilityL2BochnerSections.integral_ae μ P G g hG hg hrep
  have hClass := value_eq_integral μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    f hf hb T hT x
  have hF := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD
    f hf hb β D basis T hT x
  exact ⟨hSec,hF.trans ((Filter.EventuallyEq.of_eq
    (congrArg (fun v : Lp ℝ 2 P ↦ (v : Ω → ℝ)) hClass)).trans hScalar)⟩

end BCCK.ColoredInitialRepresentation
