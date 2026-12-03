module
public import BCCK.AmendedTheoremA
public import BCCK.ColoredChaosMomentRate
public import BCCK.WhiteChaosMomentRate

/-! # Finite-time moments in Theorem A, amended class

For every real `q ≥ 2` and `T > 0`, every solution in the class of the revised
Definition `def:mild-PAM-solution` satisfies
`sup_{(t,x) ∈ (0,T] × X} E[|u(t,x)|^q] < ∞`.
Positive order: transferred from the chaos sum through
`AmendedTheoremA.Colored.ae_eq_chaos`. Order zero: the existing bound
`WhiteChaosMomentRate.finite_time_moments` already applies to every original
white mild solution.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace BCCK.AmendedTheoremAMoments
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {ν : Measure Ω} [ν.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

include hC hu hγ hγr hD h₀ hb in
/-- Positive order: finite moments of every real order `q ≥ 2`, uniformly on `(0,T] × X`,
for every solution in the amended class. -/
theorem colored_finite_time_moments
    (s : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β)
    (hs : ColoredBoundedUniqueness.Bounded μ p k γ u₀ β D basis s)
    (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X,
      ∫ ω, |s.value ((t,x),ω)| ^ q ∂ν ≤ B := by
  obtain ⟨B, hB⟩ := ColoredChaosMomentRate.finite_time_moments μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis q hq T
  refine ⟨B, fun t ht htT x ↦ ?_⟩
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have h := hB t ht htT x
  rw [ColoredChaosMomentRate.moment, dite_eq_left htr] at h
  have he := AmendedTheoremA.Colored.ae_eq_chaos μ p k r C hC hu γ hγ hγr hD u₀ h₀ hb β
    t htr x D basis s hs
  calc ∫ ω, |s.value ((t,x),ω)| ^ q ∂ν
      = ∫ ω, |ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
          (t : ℝ) htr x ω| ^ q ∂ν :=
        integral_congr_ae (he.mono fun ω h ↦ by simp only [h])
    _ ≤ B := h

end BCCK.AmendedTheoremAMoments
