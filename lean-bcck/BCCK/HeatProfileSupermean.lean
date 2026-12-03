module
public import BCCK.BallExitSupermean
public import BCCK.HeatBoundedProfileSemigroup

/-! Actual bounded heat profiles satisfy killed-law supermean comparisons.
Composition and positive-time strong Feller continuity are proved kernel results;
the only bounds supplied are the ordinary values on the lateral cylinder boundary. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.HeatProfileSupermean
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The actual original heat profile, not a postulated caloric function, obeys both
killed supermean inequalities on each cylinder with its literal boundary bounds. -/
theorem comparison (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
    (heat : SourceHeatKernelProperties.Properties μ p)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ)
    (x z : X) (R : ℝ) (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hstart : ∀ᵐ ω ∂P x, dist (B 0 ω) z < R)
    (g : X → ℝ) (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y)
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ y, ‖g y‖ ≤ C)
    (ξ : ℝ) (hξ : 0 < ξ) (h : ℝ≥0) (hh : 0 < h) (m M : ℝ)
    (hregion : ∀ s ∈ Icc ξ (ξ+h), ∀ y, dist y z = R →
      m ≤ HeatInitialProfile.value μ p g s y ∧ HeatInitialProfile.value μ p g s y ≤ M) :
    (∫ y, (HeatInitialProfile.value μ p g ξ y - m) ∂BallKilledLaw.law (P x) B z R h) ≤
        HeatInitialProfile.value μ p g (ξ+h) x - m ∧
      (∫ y, (M - HeatInitialProfile.value μ p g ξ y) ∂BallKilledLaw.law (P x) B z R h) ≤
        M - HeatInitialProfile.value μ p g (ξ+h) x := by
  let f := HeatInitialProfile.value μ p g ξ
  have hsf := HeatStrongFeller.positive_time μ p hp heat.nonneg heat.mass ξ hξ g hg C hgb
  have hfc : Continuous f := by
    change Continuous (fun y ↦ f y)
    simpa only [f, HeatInitialProfile.value, ite_eq_left hξ, HeatSpatialSmoothing.average]
      using hsf.1
  have hfb : ∀ y, ‖f y‖ ≤ C := by
    simpa only [f, HeatInitialProfile.value, ite_eq_left hξ, HeatSpatialSmoothing.average]
      using hsf.2
  have he (s : ℝ≥0) (hs : 0 < s) (y : X) :
      (∫ η, f (B s η) ∂P y) = HeatInitialProfile.value μ p g (ξ+s) y := by
    have hK : Measurable (Function.uncurry (p s)) := by
      change Measurable (fun q : X × X ↦ p s q.1 q.2)
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show (0 : ℝ) < s from hs)]
        using (PositiveTimeHeat.continuous_slice p hp s hs).measurable
    have hex := HeatTransitionExpectation.expectation μ (P y) (B s)
      ((hadapt s).mono (ℱ.le s) le_rfl) (p s) hK (heat.nonneg s hs) y
      (hlaw s hs y) f hfc.measurable
    have hc := HeatBoundedProfileSemigroup.compose μ p heat g hg C hgn hgb
      (s : ℝ) ξ hs hξ y
    rw [HeatInitialProfile.value, ite_eq_left (show (0 : ℝ) < s from hs),
      HeatSpatialSmoothing.average] at hc
    exact hex.trans (by simpa only [add_comm ξ (s : ℝ)] using hc)
  have hlat : ∀ s : ℝ≥0, 0 < s → s ≤ h → ∀ y, dist y z = R →
      m ≤ (∫ η, f (B s η) ∂P y) ∧ (∫ η, f (B s η) ∂P y) ≤ M := by
    intro s hs hsh y hy
    rw [he s hs y]
    have hsh' : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsh
    exact hregion _ ⟨le_add_of_nonneg_right s.coe_nonneg, add_le_add le_rfl hsh'⟩ y hy
  have hhor : ∀ y, dist y z = R → m ≤ f y ∧ f y ≤ M :=
    fun y hy ↦ hregion ξ ⟨le_rfl, le_add_of_nonneg_right h.coe_nonneg⟩ y hy
  have hcmp := BallExitSupermean.comparison P ℱ B hadapt hsmp x z R hc hstart h
    f hfc C hC hfb μ p hp heat.nonneg hlaw m M hlat hhor
  rw [he h hh x] at hcmp
  exact hcmp

end BCCK.HeatProfileSupermean
