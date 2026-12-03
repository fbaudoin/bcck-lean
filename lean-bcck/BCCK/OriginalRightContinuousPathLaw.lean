module
public import BCCK.OriginalHeatPathLaw
public import BCCK.RightContinuousDyadicRead

/-! # Original right-continuous Hunt processes have the actual continuous heat law -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
noncomputable section

namespace BCCK.OriginalRightContinuousPathLaw
open DyadicGridLaw

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]
  [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (D : SourceHeatKernelProperties.TransitionData μ p A)
  (ha : Adapted D.filtration D.path)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

local notation "T" => HeatProbabilityTransition.transition μ p k

include ha hp hdw hc hC hl hu in
/-- The measurable continuous read agrees simultaneously with the original
trajectories and has exactly the constructed path law from the same start. -/
theorem given_path_law (x : X) (hstart : ∀ᵐ ω ∂D.law x, D.path 0 ω = x)
    (hR : ∀ᵐ ω ∂D.law x, ∀ t, ContinuousWithinAt (fun s ↦ D.path s ω) (Ici t) t) :
    ∃ read : A → C(ℝ≥0, X), Measurable read ∧
      (∀ᵐ ω ∂D.law x, ∀ t, read ω t = D.path t ω) ∧
      (D.law x).map read = SourceHeatPathLaw.law μ p k hp r dw c C hdw hc hC hl hu x := by
  let : IsProbabilityMeasure (D.law x) := D.probability x
  have hgrid (n : ℕ) :
      (D.law x).map (fun ω j ↦ D.path (clock n j) ω) = gridLaw T x n := by
    have hz : ∀ᵐ ω ∂D.law x, D.path (clock n 0) ω = x := by
      simpa only [clock, Nat.cast_zero, zero_mul] using hstart
    exact ObservedMarkovGrid.map_grid (D.law x) (T (mesh n)) (fun j ↦ D.path (clock n j))
      (fun j ↦ D.measurable_path (clock n j)) x hz (OriginalHeatPathLaw.step μ p k D ha x n)
  obtain ⟨L, hL⟩ := SourceHeatTransitionMoments.row_second_scale μ p k r dw c C hdw hc hC hl hu
  obtain ⟨read, hr, he⟩ := RightContinuousDyadicRead.exists_read (D.law x) D.path T
    (HeatProbabilityTransition.transition_zero μ p k) (HeatProbabilityTransition.compose μ p k)
    x D.measurable_path hgrid hR (by linarith : 0 < 2*dw) (by norm_num : (1:ℝ) < 2) L
    (fun n y ↦ hL (mesh n) (mesh_pos n) y)
  exact ⟨read, hr, he, OriginalHeatPathLaw.law_eq μ p k D ha hp r dw c C hdw hc hC hl hu
    x hstart read hr (fun t ↦ he.mono fun _ h ↦ h t)⟩

end BCCK.OriginalRightContinuousPathLaw
