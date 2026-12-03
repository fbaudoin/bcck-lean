module
public import BCCK.SourceBallKilledSemigroup
public import Mathlib.Probability.Kernel.MeasurableIntegral
/-!
# Actual bounded Borel averages of the original killed kernels

Measurability follows from the genuine original measurable kernel. Its derived
subprobability mass bounds every bounded signed observable. The actual original
path-law Chapman–Kolmogorov identity gives literal integral composition.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceBallKilledAverage
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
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

local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp

/-- The literal original killed-law average, with its actual zero-time ball projection. -/
def value (z : X) (R : ℝ) (t : ℝ≥0) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, f y ∂κ z R t x

local notation "V" => value μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp

/-- Every Borel observable has a Borel killed average. -/
theorem measurable_value (z : X) (R : ℝ) (t : ℝ≥0) (f : X → ℝ) (hf : Measurable f) :
    Measurable (V z R t f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

/-- Actual killed subprobability mass gives the original uniform bound. -/
theorem norm_value_le (z : X) (R : ℝ) (t : ℝ≥0) (f : X → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : X) :
    ‖V z R t f x‖ ≤ M := by
  have hmass := SourceBallKilledSemigroup.mass_le_one μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z R t x
  have hm : (κ z R t x).real univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
  exact (norm_integral_le_of_norm_le_const (μ := κ z R t x) (Eventually.of_forall hb)).trans
    ((mul_le_mul_of_nonneg_left hm hM).trans_eq (mul_one M))

/-- The genuine original killed CK identity composes bounded Borel averages. -/
theorem compose (z : X) (R : ℝ) (T h : ℝ≥0) (hh : 0 < h)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    (x : X) : V z R (T+h) f x = V z R T (V z R h f) x :=
  BallKilledChapmanKolmogorov.integral μ p P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl)
    hp (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower) hlaw ℱ hadapt hsmp hc
    z R h hh f hf M hM hb x T
end BCCK.SourceBallKilledAverage
