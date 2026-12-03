module

public import BCCK.FlatWhitePower
public import BCCK.WhiteMildSecondMoment

/-! # Exact second moment of the original flat-data white field -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FlatWhiteSecondMoment

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C*t^(-r)) (hr : r < 1) (hC : 0 ≤ C)
  (β : ℝ) {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (u : WhiteMildCompetitor.Solution μ p k.measurable D basis (fun _ ↦ 1) β)
  (a A : ℝ) (ha : 0 < a) (hA : 0 ≤ A)
  (hdiag : ∀ t > 0, ∀ x, p (2*t) x x = A*t^(a-1))

local notation "f" => (fun _ : X ↦ (1:ℝ))
local notation "hfb" => (memLp_top_const (μ := μ) (1:ℝ))
local notation "v₀" => HeatInitialProfile.value μ p f
local notation "z" => (β^2*A*Real.Gamma a)

include k in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Ω] [SigmaFinite μ] in
theorem flat_initial (t : ℝ) (ht : 0 < t) (x : X) : v₀ t x = 1 := by
  rw [HeatInitialProfile.value, ite_eq_left ht, HeatSpatialSmoothing.average]
  simpa only [mul_one] using k.mass t ht x

include hu hr hC ha hA hdiag in
/-- Every original mild solution with flat data has the gamma-normalized
second moment series when its doubled-time heat diagonal is a power. -/
theorem hasSum (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x : X) :
    HasSum (fun n ↦ FlatWhitePower.coefficient a z n T)
      (∫ ω, u.value ((T,x),ω)^2 ∂Q) := by
  have hs := WhiteMildSecondMoment.hasSum_secondMoment μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu hr hC β f measurable_const hfb D basis u T hT x
  refine hs.congr_fun ?_
  intro n
  symm
  cases n with
  | zero =>
    rw [← HilbertWienerTransport.norm_integral_sq D basis 0, WhiteSourceChaosSum.kernels,
      HilbertWienerTransport.integral_zero, LinearIsometry.norm_map, Real.norm_eq_abs, sq_abs,
      flat_initial μ p k T hT x]
    simp [FlatWhitePower.coefficient, Real.Gamma_one]
  | succ n =>
    change ((n+1).factorial:ℝ) *
      ‖(WhiteHeatKernelSource.kernelTensor μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu hr hC β f measurable_const hfb n T hT x).val‖^2 = _
    rw [WhiteSourceChaosEnergy.factorial_norm_kernel_sq μ p k.measurable k.nonneg k.mass
        k.symmetric k.chapman r C hu hr hC β f measurable_const hfb n T hT x,
      WhiteSourceChaosEnergy.norm_ordered_sq μ p k.measurable k.nonneg k.mass
        k.symmetric k.chapman r C hu hr hC β f measurable_const hfb n T hT x]
    let G := fun w ↦ WhiteHeatChainRecursion.chain p v₀ β (n+1) w T x ^ 2
    have hinitial := HeatInitialProfile.measurable_value μ p k.measurable f measurable_const
    have hi : Integrable G (WhiteHeatChainMeasure.tuple μ (n+1)) := by
      apply (WhiteHeatChainEnergy.memLp_chain μ p v₀ β k.measurable hinitial
        k.symmetric k.chapman r C hu hr hC 1 1 one_pos zero_le_one ?_ (n+1) T hT x).integrable_sq
      intro t ht y
      rw [flat_initial μ p k t ht y, one_pow]
    have h := FlatWhitePower.energy_eq μ p v₀ β k.measurable hinitial k.symmetric k.chapman
      (flat_initial μ p k) a A ha hA hdiag (n+1) T hT x
    change (∫⁻ w, ENNReal.ofReal (G w) ∂WhiteHeatChainMeasure.tuple μ (n+1)) = _ at h
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)] at h
    have hh := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _)),
      ENNReal.toReal_ofReal (FlatWhitePower.coefficient_nonneg a z ha
        (mul_nonneg (mul_nonneg (sq_nonneg β) hA) (Real.Gamma_pos_of_pos ha).le)
        (n+1) T T.coe_nonneg)] at hh
    exact hh

end BCCK.FlatWhiteSecondMoment
