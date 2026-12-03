module

public import BCCK.CollarPairingLimit
public import BCCK.ProjectedL2Symmetry
public import BCCK.SourceBallKilledC0
public import BCCK.SubGaussianKernelBounds

/-! # Actual original killed L² symmetry from heat, paths and collars

The prescribed positive-time heat extension derives global measurable input
without changing a positive-time value. Original transition densities supply
mass one, and existing source proofs supply the actual initial state and finite
ball mass. The genuine finite-collar/path pairing theorem therefore applies to
the SAME original killed laws. Existing true L² test representatives, both
projection absorptions and actual finite-ball test density prove selfadjointness
of the SAME all-nonnegative-time killed evolution. Zero remains its actual ball
projection. No killed symmetry or canonical Dirichlet part-form is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.SourceBallKilledSymmetry
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)


local notation "κ" =>
  SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R
local notation "E" =>
  SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R
local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) measurableSet_ball
local notation "V" => SourceBallKilledC0.test μ p P B r dw c C hdw hcv hCv hlaw hlower z R
local notation "p₀" => PositiveTimeHeat.zeroExtend p


include hp in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
theorem continuousOn_extension :
    ContinuousOn (fun q : ℝ × (X × X) ↦ p₀ q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
  apply hp.congr
  intro q hq
  exact PositiveTimeHeat.zeroExtend_of_pos p hq _ _

include hcv hlower in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] mΩ [SFinite μ] in
theorem nonneg_extension : ∀ t > 0, ∀ x y, 0 ≤ p₀ t x y := by
  intro t ht x y
  rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
  exact SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower t ht x y

include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
theorem mass_extension : ∀ t > 0, ∀ x, (∫ y, p₀ t x y ∂μ) = 1 := by
  intro t ht x
  have he := SourceBallKilledL2.row_mass μ p P B hlaw t.toNNReal
    (Real.toNNReal_pos.mpr ht) x
  simpa only [Real.coe_toNNReal t ht.le, PositiveTimeHeat.zeroExtend_of_pos p ht] using he

include hcv hCv hupper in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] mΩ [SFinite μ] in
theorem upper_extension : ∀ t > 0, ∀ x y, p₀ t x y ≤ C * t ^ (-r) := by
  intro t ht x y
  rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
  exact SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper t ht x y

include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] [∀ x, IsProbabilityMeasure (P x)] in
theorem law_extension : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B t ⁻¹' A) = ∫ y in A, p₀ t x y ∂μ := by
  intro t ht x A hA
  simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht)] using hlaw t ht x A hA

include hsym in
/-- Actual source killed-law pairings from original heat symmetry, true finite collars and both DCTs. -/
theorem observable_pairing (t : ℝ≥0) (ht : 0 < t) (g f : X →ᵇ ℝ) :
    (∫ x in Metric.ball z R, f x * (∫ y, g y ∂κ t x) ∂μ) =
      ∫ x in Metric.ball z R, g x * (∫ y, f y ∂κ t x) ∂μ := by
  have he := CollarPairingLimit.killed_pairing μ p₀ (PositiveTimeHeat.measurable p hp)
    (nonneg_extension p r dw c C hcv hlower) (mass_extension μ p P B hlaw)
    (PositiveTimeHeat.symmetric p hsym) r C (upper_extension p r dw c C hcv hCv hupper)
    P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) (continuousOn_extension p hp) (law_extension μ p P B hlaw) z R
    (SourceBallKilledC0.ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne
    ℱ hadapt hsmp
    (SourceBallKilledSemigroup.startsAt μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper)
    hc t ht g f
  simpa only [CollarPairingLimit.killedAverage, SourceBallKilledSemigroup.kernel_apply] using he

/-- The existing true L² representative of the source killed action supplies literal test pairings. -/
theorem inner_test_action (g f : X →ᵇ ℝ) (t : ℝ≥0) :
    inner ℝ (V f) (E t (V g)) =
      ∫ x in Metric.ball z R, f x * (∫ y, g y ∂κ t x) ∂μ := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [SourceBallKilledC0.test_ae μ p P B r dw c C hdw hcv hCv hlaw hlower z R f,
    SourceBallKilledC0.test_action μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R g t] with x hx hy
  rw [hx, hy]
  by_cases hxb : x ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb]
  · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb, zero_mul]

theorem inner_evolution (t : ℝ≥0) (u v : Lp ℝ 2 μ) :
    inner ℝ (E t u) v = inner ℝ u (E t v) := by
  by_cases ht : 0 < t
  · apply ProjectedL2Symmetry.inner_of_tests μ (Metric.ball z R) measurableSet_ball
      (SourceBallKilledC0.ball_lt_top μ p P B r dw c C hdw hcv hCv hlaw hlower z R).ne (E t)
    · rw [SourceBallKilledEvolution.evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R ht]
      exact SourceBallKilledEvolution.left_projection μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R t ht
    · rw [SourceBallKilledEvolution.evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R ht]
      exact SourceBallKilledEvolution.right_projection μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R t ht
    · intro g f
      change inner ℝ (E t (V g)) (V f) = inner ℝ (V g) (E t (V f))
      rw [real_inner_comm, inner_test_action, inner_test_action]
      exact observable_pairing μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R t ht g f
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    subst t
    rw [SourceBallKilledEvolution.evolution_zero]
    exact L2SetProjection.inner_comm μ (Metric.ball z R) measurableSet_ball u v

theorem isSelfAdjoint_evolution (t : ℝ≥0) : IsSelfAdjoint (E t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t)

end BCCK.SourceBallKilledSymmetry
