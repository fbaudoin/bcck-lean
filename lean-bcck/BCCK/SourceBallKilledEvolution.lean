module

public import BCCK.SourceBallKilledL2
public import BCCK.L2SetProjection
/-! # The actual all-time killed L² operator family with its correct zero projection

At positive times this is the genuine original killed-row contraction. At zero
it is literal ball multiplication. Actual kernel support and CK prove projection
absorption and operator composition at all nonnegative times. Every operator has
the actual killed-row integral as its AE representative. No K0 absolute
continuity, ambient identity at zero, killed symmetry or C0 assertion is made.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace BCCK.SourceBallKilledEvolution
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
local notation "A" =>
  SourceBallKilledL2.operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R
local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) Metric.isOpen_ball.measurableSet

omit [SFinite μ] in
theorem kernel_zero_outside (t : ℝ≥0) (x : X) (hx : x ∉ Metric.ball z R) : κ t x = 0 := by
  have he := congrArg (fun k : Kernel X X ↦ k x)
    (SourceBallKilledSemigroup.chapman μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R 0 t)
  simp only [zero_add, Kernel.comp_apply] at he
  rw [SourceBallKilledSemigroup.zero μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R x, ite_eq_right hx, Measure.bind_zero_left] at he
  exact he

def evolution (t : ℝ≥0) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := if ht : 0 < t then A t ht else Q

local notation "E" =>
  evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem evolution_of_pos {t : ℝ≥0} (ht : 0 < t) : E t = A t ht := by
  simp only [evolution, dite_eq_left ht]

@[simp] theorem evolution_zero : E 0 = Q := by
  simp only [evolution, lt_self_iff_false, dite_false]

theorem norm_evolution_le (t : ℝ≥0) : ‖E t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R ht]
    exact SourceBallKilledL2.norm_operator_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht
  · simp only [evolution, dite_eq_right ht]
    exact L2SetProjection.norm_operator_le μ (Metric.ball z R) Metric.isOpen_ball.measurableSet

theorem evolution_ae (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    (E t f : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, f y ∂κ t x := by
  by_cases ht : 0 < t
  · rw [evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R ht]
    exact SourceBallKilledL2.operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht f
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    subst t
    rw [evolution_zero]
    filter_upwards [L2SetProjection.operator_ae μ (Metric.ball z R)
      Metric.isOpen_ball.measurableSet f] with x hx
    rw [hx, SourceBallKilledSemigroup.zero μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R x]
    by_cases hxS : x ∈ Metric.ball z R <;>
      simp only [Set.indicator_apply, hxS, ite_true, ite_false, integral_dirac,
        integral_zero_measure]

theorem right_projection (t : ℝ≥0) (ht : 0 < t) : (A t ht).comp Q = A t ht := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [SourceBallKilledL2.operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht (Q f),
    SourceBallKilledL2.operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht f] with x hx hy
  change (A t ht (Q f) : X → ℝ) x = (A t ht f : X → ℝ) x
  rw [hx, hy]
  apply integral_congr_ae
  have hrep := (SourceBallKilledL2.row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R t ht x).ae_eq
    (L2SetProjection.operator_ae μ (Metric.ball z R) Metric.isOpen_ball.measurableSet f)
  have hball : ∀ᵐ y ∂κ t x, y ∈ Metric.ball z R := by
    rw [ae_iff]
    exact BallKilledLaw.outside_eq_zero (P x) ℱ B hadapt z R t
  filter_upwards [hrep, hball] with y hrep hyball
  rw [hrep, Set.indicator_of_mem hyball]

theorem left_projection (t : ℝ≥0) (ht : 0 < t) : (Q).comp (A t ht) = A t ht := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [L2SetProjection.operator_ae μ (Metric.ball z R)
      Metric.isOpen_ball.measurableSet (A t ht f),
    SourceBallKilledL2.operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht f] with x hx hy
  change (Q (A t ht f) : X → ℝ) x = (A t ht f : X → ℝ) x
  rw [hx]
  by_cases hxS : x ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hxS]
  · rw [Set.indicator_of_notMem hxS, hy,
      kernel_zero_outside μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp z R t x hxS, integral_zero_measure]

theorem evolution_comp (t s : ℝ≥0) : (E t).comp (E s) = E (t + s) := by
  by_cases ht : 0 < t
  · by_cases hs : 0 < s
    · simp only [evolution, dite_eq_left ht, dite_eq_left hs, dite_eq_left (add_pos ht hs)]
      exact SourceBallKilledL2.operator_comp μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R t s ht hs
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) (zero_le : 0 ≤ s)
      subst s
      rw [add_zero, evolution_zero, evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R ht]
      exact right_projection μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R t ht
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    subst t
    rw [zero_add, evolution_zero]
    by_cases hs : 0 < s
    · rw [evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R hs]
      exact left_projection μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R s hs
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) (zero_le : 0 ≤ s)
      subst s
      rw [evolution_zero]
      exact L2SetProjection.idempotent μ (Metric.ball z R) Metric.isOpen_ball.measurableSet

end BCCK.SourceBallKilledEvolution
