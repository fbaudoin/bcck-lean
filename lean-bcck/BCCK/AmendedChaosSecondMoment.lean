module

public import BCCK.AmendedTheoremA

/-! # The exact positive-color second moment for the amended mild class -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000

namespace BCCK.AmendedTheoremA

private theorem chaos_norm_sq_eq {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (K : (n : ℕ) → HilbertWienerTransport.Kernel H n) (V : Lp ℝ 2 P)
    (hV : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (K n)) V)
    (a : ℝ) (h0 : K 0 = PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) a) :
    ‖V‖ ^ 2 = a ^ 2 + ∑' n : ℕ, ((n + 1).factorial : ℝ) * ‖K (n + 1)‖ ^ 2 := by
  have h := HilbertWienerTransport.hasSum_energy D basis K V hV
  have hz : (Nat.factorial 0 : ℝ) * ‖K 0‖ ^ 2 = a ^ 2 := by
    rw [← HilbertWienerTransport.norm_integral_sq D basis 0, h0,
      HilbertWienerTransport.integral_zero, LinearIsometry.norm_map, Real.norm_eq_abs, sq_abs]
  exact h.tsum_eq.symm.trans (h.summable.tsum_eq_zero_add.trans
    (congrArg (fun c : ℝ ↦ c + ∑' n : ℕ, ((n + 1).factorial : ℝ) * ‖K (n + 1)‖ ^ 2) hz))

namespace Colored

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
  (u : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
  (huBounded : ColoredBoundedUniqueness.Bounded μ p k γ u₀ β D basis u)

local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β

include huBounded in
/-- The literal original factorial energy series equals the actual mild solution's second moment. -/
theorem hasSum_secondMoment (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : X) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ) * ‖K (t : ℝ) ht x n‖ ^ 2)
      (∫ ω, u.value ((t, x), ω) ^ 2 ∂P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hs := ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis t ht x
  have he := HilbertWienerTransport.hasSum_energy D basis (K t ht x) _ hs
  have hae := ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β t ht x D basis u huBounded
  rw [ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _ hae]
  exact he

include huBounded in
/-- The exact identity separates the deterministic heat mean from the positive chaos orders. -/
theorem secondMoment_eq (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : X) :
    (∫ ω, u.value ((t, x), ω) ^ 2 ∂P) =
      (HeatInitialProfile.value μ p u₀ (t : ℝ) x) ^ 2 +
        ∑' n : ℕ, ((n + 1).factorial : ℝ) * ‖K (t : ℝ) ht x (n + 1)‖ ^ 2 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hae := ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β t ht x D basis u huBounded
  rw [ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _ hae]
  exact chaos_norm_sq_eq D basis (K t ht x) _
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
    (HeatInitialProfile.value μ p u₀ t x) rfl

/-- A bound on the positive chaos energy controls the full constructed colored field on the same window. -/
theorem moment_bound_of_positive_energy (T : ℝ≥0) (M : ℝ)
    (hM : ∀ t : ℝ≥0, ∀ ht : 0 < (t : ℝ), t ≤ T → ∀ x,
      (∑' n : ℕ, ((n + 1).factorial : ℝ) * ‖K (t : ℝ) ht x (n + 1)‖ ^ 2) ≤ M) :
    ∀ t : ℝ≥0, 0 < (t : ℝ) → t ≤ T → ∀ x,
      (∫ ω, (ColoredCompetitorConstruction.constructed μ p k r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis).value ((t, x), ω) ^ 2 ∂P) ≤ (lpNorm u₀ ∞ μ) ^ 2 + M := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  intro t ht htT x
  have hae := ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x
  have hv := chaos_norm_sq_eq D basis (K t ht x) _
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
    (HeatInitialProfile.value μ p u₀ t x) rfl
  change (∫ ω, ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
    D basis (((t : ℝ), x), ω) ^ 2 ∂P) ≤ _
  rw [ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _ hae, hv]
  exact add_le_add (HeatInitialProfile.square_value_le μ p k.nonneg k.mass u₀ hb t ht x)
    (hM t ht htT x)

end Colored

namespace White

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (hr : r < 1)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hu hr hC β u₀ h₀ hb
local notation "S" => WhiteMildWellposedness.constructed μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hu hr hC β u₀ h₀ hb D basis

/-- A bound on the positive chaos energy controls the full constructed white field on the same window. -/
theorem moment_bound_of_positive_energy (T : ℝ≥0) (M : ℝ)
    (hM : ∀ t : ℝ≥0, ∀ ht : 0 < (t : ℝ), t ≤ T → ∀ x,
      (∑' n : ℕ, ((n + 1).factorial : ℝ) * ‖K (t : ℝ) ht x (n + 1)‖ ^ 2) ≤ M) :
    ∀ t : ℝ≥0, 0 < (t : ℝ) → t ≤ T → ∀ x,
      (∫ ω, (S).value ((t, x), ω) ^ 2 ∂P) ≤ (lpNorm u₀ ∞ μ) ^ 2 + M := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  intro t ht htT x
  have hae := WhiteMildCompetitor.noiseValue_ae μ p k.measurable D basis u₀ β S t x
  have hNoise := WhiteMildChaosCoefficients.noiseValue_eq μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu hr hC β u₀ h₀ hb D basis S t ht x
  have hv := chaos_norm_sq_eq D basis (K t ht x) _
    (WhiteSourceChaosSum.hasSum_value μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
      r C hu hr hC β u₀ h₀ hb D basis t ht x) (HeatInitialProfile.value μ p u₀ t x) rfl
  have he := ColoredBoundedUniqueness.integral_sq_eq_norm_sq _ _ hae.symm
  rw [he, hNoise, hv]
  exact add_le_add (HeatInitialProfile.square_value_le μ p k.nonneg k.mass u₀ hb t ht x)
    (hM t ht htT x)

end White
end BCCK.AmendedTheoremA
