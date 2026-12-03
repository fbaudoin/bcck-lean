module

public import BCCK.CompletedHeatStrongMarkov

/-! # Actual joint positive-time continuity of original transition averages

Scheffe's normalized-density argument works on positive-time/start-point pairs.
The literal original starting laws identify the average with the original heat
integral, without global spatial L¹ assumptions on the bounded state observable.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace BCCK.HeatTransitionJointContinuity
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]

/-- Original bounded Borel transition averages are jointly continuous for u>0 and original y. -/
theorem continuous_average (μ : Measure X) (p : ℝ → X → X → ℝ)
    (P : X → Measure Ω) [∀ y, IsProbabilityMeasure (P y)] (B : ℝ≥0 → Ω → X)
    (hB : ∀ u, Measurable (B u))
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ u > 0, ∀ y z, 0 ≤ p u y z)
    (hlaw : ∀ u : ℝ≥0, 0 < u → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B u ⁻¹' A) = ∫ z in A, p u y z ∂μ)
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) :
    Continuous (fun q : Set.Ioi (0 : ℝ≥0) × X ↦ ∫ η, f (B q.1 η) ∂P q.2) := by
  let K : (Set.Ioi (0 : ℝ≥0) × X) → X → ℝ := fun q z ↦ p q.1 q.2 z
  have hm : ∀ q, ∫ z, K q z ∂μ = 1 := by
    intro q
    exact HeatTransitionExpectation.row_mass μ (P q.2) (B q.1) (p q.1) q.2
      (hlaw q.1 q.1.property q.2)
  have hi : ∀ q, Integrable (K q) μ := HeatStrongFeller.integrable_rows μ K hm
  have hkn : ∀ q z, 0 ≤ K q z := fun q z ↦ hn q.1 q.1.property q.2 z
  have hc (z : X) : Continuous (fun q : Set.Ioi (0 : ℝ≥0) × X ↦ K q z) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have ho : IsOpen {a : ℝ × (X × X) | 0 < a.1} :=
      isOpen_lt continuous_const continuous_fst
    have hq : ((q.1 : ℝ≥0) : ℝ) > 0 := q.1.property
    have hm' : Continuous (fun a : Set.Ioi (0 : ℝ≥0) × X ↦
        (((a.1 : ℝ≥0) : ℝ), (a.2, z))) := by fun_prop
    exact (hp.continuousAt (ho.mem_nhds hq)).comp hm'.continuousAt
  have he : (fun q : Set.Ioi (0 : ℝ≥0) × X ↦ ∫ η, f (B q.1 η) ∂P q.2) =
      (fun q ↦ ∫ z, K q z * f z ∂μ) := by
    funext q
    have hK : Continuous (fun a : X × X ↦ p q.1 a.1 a.2) := by
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p
        (show 0 < ((q.1 : ℝ≥0) : ℝ) from q.1.property)] using
          PositiveTimeHeat.continuous_slice p hp q.1 q.1.property
    exact HeatTransitionExpectation.expectation μ (P q.2) (B q.1) (hB q.1) (p q.1)
      hK.measurable (hn q.1 q.1.property) q.2 (hlaw q.1 q.1.property q.2) f hf
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro q
  exact HeatStrongFeller.continuousAt_bounded_integral μ K hi hkn hm q
    (fun z ↦ (hc z).continuousAt) f hf C hb

end BCCK.HeatTransitionJointContinuity
