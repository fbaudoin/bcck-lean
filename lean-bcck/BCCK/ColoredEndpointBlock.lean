module
public import BCCK.CovarianceWienerShift
public import BCCK.FundamentalColoredTensor

/-! # Exact original colored endpoint coefficient products at a fixed shared point

The actual original heat endpoint tests are in the full finite-absolute-covariance class.
Their strict chronology proves the earlier raw support. The literal block test appends
the earlier coefficient and a strictly shifted later test. Its Wiener integral is the
product of the original early coefficient and the actual shifted-original-noise late
coefficient, on the same sample law, in every degree including zero.

Canonical-typed kernel aliases are definitionally the original source kernels; separate
projection/original equality lemmas make those conversions explicit. The larger checking
budget is local to the final concrete source application, not a project or module setting.
No spatial integral or all-degree flow identity is asserted here.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredEndpointBlock
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hRK)
local notation "H" => TemporalNoise.Space Base
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hu heat.symmetric heat.chapman γ hγ h2γr
local notation "Cover" => RieszProductCutoffs.eventually_mem_cutoff μ
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut Cover
local notation "Ord" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC hD hu
local notation "Kern" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC hD hu

omit [SigmaFinite μ] [MeasurableSpace X] in
/-- The raw original heat tape vanishes outside its strict earlier time window. -/
theorem raw_before (n : ℕ) (a : ℝ) (x y : X) (t : Fin n → ℝ)
    (ht : t ∉ TemporalWindowTensor.window (Iio a) n) (z : Fin n → X) :
    FundamentalColoredTensor.raw p β n a x y (t,z) = 0 := by
  unfold FundamentalColoredTensor.raw ColoredHeatChainMeasure.separatedChain
  rw [← FundamentalKernel.ordered_eq_chain]
  classical
  unfold FundamentalKernel.ordered
  apply ite_eq_right
  intro hc
  exact ht (fun i ↦ (hc.2 i).2)

/-- The original symmetric source kernel with the canonical covariance type made explicit. -/
def kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) : SymmetricPower H n :=
  Kern n T hT x y

/-- The actual ordered joint test gives exactly the original symmetric source coefficient. -/
theorem projection_eq_kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    HilbertSymmetrization.projection H n (V n (Ord n T hT x y)) =
      kernel μ p heat β γ r C hγ h2γr hC hD hu n T hT x y := rfl

/-- The canonical-typed alias is the original source kernel, with no new realization. -/
theorem kernel_eq_original (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    kernel μ p heat β γ r C hγ h2γr hC hD hu n T hT x y = Kern n T hT x y := rfl

/-- Actual full joint admissibility of the literal early/strict-lag endpoint block product. -/
def blockTest (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    CovarianceTemporalTests.TestSpace μ hRK (n+m) :=
  CovarianceTemporalAppend.test μ hRK n m (Ord n a ha z y)
    (CovarianceTemporalShift.test μ hRK a ha.le m (Ord m (T-a) (sub_pos.mpr haT) x z))

set_option maxHeartbeats 2400000 in
/-- Exact source coefficient product on the original sample law, at each fixed shared point.
The inferred proposition keeps the literal block-test vector and both original kernels. -/
abbrev integral_ae {Y Ξ : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (q : ℝ → Y → Y → ℝ) (hq : SourceHeatKernelProperties.Properties ν q)
    (b δ d A : ℝ) (hδ : 0 < δ) (h2δd : 2*δ < d) (hA : 0 ≤ A)
    (hDelta : 0 < 1+2*δ-d) (hU : ∀ t > 0, ∀ x y, q t x y ≤ A*t^(-d))
    [MeasurableSpace Ξ] {R : Measure Ξ} [R.IsComplete]
    (N : IsonormalData.Data (SobolevCompletion.Hilbert
      (AdmissiblePotential.transform ν (RieszKernel.measurable δ q hq.measurable))) Ξ R)
    {κ : Type*} (B : HilbertBasis κ ℝ
      (TemporalNoise.Space (SobolevCompletion.Hilbert
        (AdmissiblePotential.transform ν (RieszKernel.measurable δ q hq.measurable)))))
    (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : Y) :=
  let hk := RieszKernel.measurable δ q hq.measurable
  let cut := RieszProductCutoffs.admissible_cutoff ν q hq.measurable hq.nonneg
    hq.mass d A hU hq.symmetric hq.chapman δ hδ h2δd
  let f := FundamentalColoredTensor.orderedTest ν q b hq.measurable hq.nonneg
    hq.mass hq.symmetric hq.chapman δ d A hδ h2δd hA hDelta hU n a ha z y
  let g := FundamentalColoredTensor.orderedTest ν q b hq.measurable hq.nonneg
    hq.mass hq.symmetric hq.chapman δ d A hδ h2δd hA hDelta hU
      m (T-a) (sub_pos.mpr haT) x z
  let F := kernel ν q hq b δ d A hδ h2δd hA hDelta hU n a ha z y
  let G := kernel ν q hq b δ d A hδ h2δd hA hDelta hU
    m (T-a) (sub_pos.mpr haT) x z
  CovarianceWienerShift.integral_ae (Y := Y) (Ω := Ξ) (Q := R) (ι := κ)
    (K := RieszKernel.kernel δ q) ν hk (spanningSets ν) (measurableSet_spanningSets ν)
    cut (RieszProductCutoffs.eventually_mem_cutoff ν) N B a ha.le n m f g F G
      (projection_eq_kernel ν q hq b δ d A hδ h2δd hA hDelta hU n a ha z y)
      (projection_eq_kernel ν q hq b δ d A hδ h2δd hA hDelta hU
        m (T-a) (sub_pos.mpr haT) x z)
      (raw_before q b n a z y)
end BCCK.ColoredEndpointBlock
