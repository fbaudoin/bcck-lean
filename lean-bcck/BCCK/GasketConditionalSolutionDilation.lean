module
public import BCCK.WhiteSolutionDilation
public import BCCK.ColoredSolutionDilation
public import BCCK.GasketSetCorollaries
public import BCCK.GasketNoiseFactors

/-! # Gasket solution scaling under the exact measured heat identity -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketConditionalSolutionDilation
open GasketDilationSpace GasketSetCorollaries

local notation "X" => GasketDilationSpace.Space

/-- The explicit original effective coupling for either noise at every integer dilation. -/
def intensity (n : ℤ) (α β : ℝ) : ℝ := β * (((5:ℝ)^(1+2*α)/3)^((n:ℝ)/2))

theorem intensity_pos (n : ℤ) (α β : ℝ) (hβ : 0 < β) : 0 < intensity n α β :=
  mul_pos hβ (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) _)

def timeScale (n : ℤ) : ℝ := (5:ℝ)^n
def massScale (n : ℤ) : ℝ := (3:ℝ)^n

private theorem time_pos (n : ℤ) : 0 < timeScale n := zpow_pos (by norm_num) _
theorem mass_pos (n : ℤ) : 0 < massScale n := zpow_pos (by norm_num) _

theorem white_intensity (n : ℤ) (β : ℝ) :
    Real.sqrt (timeScale n * massScale n) * (β*(massScale n)⁻¹) = intensity n 0 β := by
  unfold intensity timeScale massScale
  rw [Real.sqrt_mul (zpow_nonneg (by norm_num : (0:ℝ) ≤ 5) n), ← GasketNoiseFactors.coupling]
  rw [Real.rpow_zero,mul_one]
  ring

theorem colored_intensity (n : ℤ) (α β : ℝ) :
    Real.sqrt (timeScale n) * Real.sqrt (massScale n) * (timeScale n)^α * (β*(massScale n)⁻¹) = intensity n α β := by
  unfold intensity timeScale massScale
  rw [← GasketNoiseFactors.coupling]
  ring

def euclideanMeasure (c : ℝ≥0∞) : Measure X := c • μH[hausdorffExponent]

theorem euclidean_measure_dilation (n : ℤ) (c : ℝ≥0∞) :
    euclideanMeasure c = ENNReal.ofReal (massScale n) • (euclideanMeasure c).map (dilation n) :=
  euclidean_hausdorff_map n c

variable (μ : Measure X) [SigmaFinite μ]
  (hMass : ∀ n : ℤ, μ = ENNReal.ofReal (massScale n) • μ.map (dilation n))
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (hheat : ∀ (n : ℤ) t, 0 < t → ∀ x y : X,
    p (timeScale n * t) (dilation n x) (dilation n y) = (massScale n)⁻¹ * p t x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r)) (hC : 0 ≤ C)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

section White
variable (hr : r < 1) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "F" => WhiteChaosJointField.field μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ hu t ht x x) hr hC

include hMass hheat in
/-- Integer gasket dilations give the exact white joint solution law under the measured heat identity. -/
theorem white_field (n : ℤ) (β : ℝ) (f : X → ℝ) (hf : Measurable f) (hfBound : MemLp f ∞ μ)
    {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ F (intensity n 0 β) (f ∘ dilation n) (hf.comp (dilation n).measurable)
        (WhiteHeatKernelDilation.memLp_profile μ (dilation n) (massScale n) (mass_pos n)
          (hMass n) f hfBound) D basis ((t i,x i),ω))
      (fun ω i ↦ F β f hf hfBound D basis ((timeScale n*t i,dilation n (x i)),ω)) P P := by
  rw [← white_intensity]
  exact WhiteSolutionDilation.joint_field_law μ (dilation n) (timeScale n) (massScale n) (time_pos n) (mass_pos n)
    (hMass n) p (hheat n) heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C (fun t ht x ↦ hu t ht x x) hr hC β f hf hfBound D basis t ht x

include hMass hheat in
/-- Normalization by the original diffusion time gives the exact white rate scaling. -/
theorem white_rate (Λ : ℝ → ℝ) (q : ℝ)
    (hΛ : ∀ β > 0, ∀ x,
      Tendsto (fun t ↦ Real.log (∫ ω, F β (fun _ ↦ 1) measurable_const
        (memLp_top_const 1) D basis ((t,x),ω)^q ∂P)/t) atTop (nhds (Λ β)))
    (x : X) (n : ℤ) (β : ℝ) (hβ : 0 < β) :
    Λ (intensity n 0 β) = timeScale n * Λ β := by
  have h := WhiteSolutionDilation.rate μ (dilation n) (timeScale n) (massScale n) (time_pos n) (mass_pos n)
    (hMass n) p (hheat n) heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C (fun t ht x ↦ hu t ht x x) hr hC β (fun _ ↦ 1) measurable_const
    (memLp_top_const 1) D basis q (Λ β) (Λ (intensity n 0 β)) x (hΛ β hβ (dilation n x))
  apply h
  rw [white_intensity]
  exact hΛ _ (intensity_pos n 0 β hβ) x

end White

section Colored
variable (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
variable (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "F" => ColoredChaosJointField.field μ p heat r C hu γ hγ hγr hC hD

include hMass hheat in
/-- Integer gasket dilations give the exact colored joint solution law under the measured heat identity. -/
theorem colored_field (n : ℤ) (β : ℝ) (f : X → ℝ) (hf : Measurable f) (hfBound : MemLp f ∞ μ)
    {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ F (f ∘ dilation n) (hf.comp (dilation n).measurable)
        (WhiteHeatKernelDilation.memLp_profile μ (dilation n) (massScale n) (mass_pos n)
          (hMass n) f hfBound) (intensity n γ β) D basis ((t i,x i),ω))
      (fun ω i ↦ F f hf hfBound β D basis ((timeScale n*t i,dilation n (x i)),ω)) P P := by
  rw [← colored_intensity]
  exact ColoredSolutionDilation.joint_field_law μ (dilation n) (timeScale n) (massScale n) (time_pos n) (mass_pos n)
    (hMass n) p (hheat n) heat r C hu γ hγ hγr hC hD β f hf hfBound
    D basis t ht x

include hMass hheat in
/-- Normalization by the original diffusion time gives the exact colored rate scaling. -/
theorem colored_rate (Λ : ℝ → ℝ) (q : ℝ)
    (hΛ : ∀ β > 0, ∀ x,
      Tendsto (fun t ↦ Real.log (∫ ω, F (fun _ ↦ 1) measurable_const
        (memLp_top_const 1) β D basis ((t,x),ω)^q ∂P)/t) atTop (nhds (Λ β)))
    (x : X) (n : ℤ) (β : ℝ) (hβ : 0 < β) :
    Λ (intensity n γ β) = timeScale n * Λ β := by
  have h := ColoredSolutionDilation.rate μ (dilation n) (timeScale n) (massScale n) (time_pos n) (mass_pos n)
    (hMass n) p (hheat n) heat r C hu γ hγ hγr hC hD
     β (fun _ ↦ 1) measurable_const (memLp_top_const 1) D basis q
    (Λ β) (Λ (intensity n γ β)) x (hΛ β hβ (dilation n x))
  apply h
  rw [colored_intensity]
  exact hΛ _ (intensity_pos n γ β hβ) x

end Colored

end BCCK.GasketConditionalSolutionDilation
