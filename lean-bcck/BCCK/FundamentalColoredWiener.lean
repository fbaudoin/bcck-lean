module
public import BCCK.FundamentalColoredNorm
public import BCCK.HilbertWienerTransport

/-! # All-degree moment control of the actual original colored endpoint integrals -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredWiener

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "wexp" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale wexp (c/2) C
local notation "B" => HeatProfileDilation.constant r wexp (c/2) c C
local notation "Cσ" => C*σ^(-r)
local notation "pp" => (fun t ↦ p (σ*t))

local notation "S" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "L" => ColoredHeatChainEnergy.lagConstant γ r Cσ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis :
    HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

def term (n : ℕ) (t : ℝ) (ht : 0<t) (x y : X) : Lp ℝ 2 P :=
  HilbertWienerTransport.integral D basis n (K n t ht x y)

include hdw hl in
theorem norm_sq_le (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ‖term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis n T hT x y‖^2 ≤
      (Cσ*(C*B)*T^(-r)*Real.exp (-(c/2*(dist x y^dw/T)^wexp)))^2 *
        ((C*B)^2*(σ^γ)^2*(2*2^(2*r)*L ρ β))^n * Real.exp (ρ*T) := by
  rw [term,HilbertWienerTransport.norm_integral_sq]
  exact FundamentalColoredNorm.factorial_norm_sq_le μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu ρ hρ n T hT x y

end BCCK.FundamentalColoredWiener
