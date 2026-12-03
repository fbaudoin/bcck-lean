module

public import BCCK.DyadicCollarIntegral
public import BCCK.UniformCollarPath

/-! # Genuine symmetry of original path-killed law pairings

Actual original finite state SMP supplies the finite path expectations. Positive
uniform grids and endpoint collars yield genuine symmetric L² pairings. The two
path-law DCTs and two finite-ball pairing DCTs pass first to fixed-collar inner
limits and then to actual path-killed measures. Starting-point measurability is
derived from continuous finite averages. No killed symmetry or measurable
starting-law kernel is assumed. The explicit B₀=x and finite-ball contracts are
discharged from original source data in the separate source adapter.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.CollarPairingLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hpcont : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (z : X) (R : ℝ) (m : ℕ) (hball : μ (Metric.ball z R) ≠ ∞)


  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (h0 : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (h : ℝ≥0) (hh : 0 < h)

local notation "χ" k => BallSurvivalCutoff.observable z R k
local notation "L" n => UniformCollarPath.increments h hh n
local notation "V" => L2ProjectedTests.test μ (Metric.ball z R) measurableSet_ball hball

def finiteAverage (g : X →ᵇ ℝ) (k n : ℕ) (x : X) : ℝ :=
  ∫ ω, DyadicCollarIntegral.finiteValue B z R h g k n ω ∂P x

def innerAverage (g : X →ᵇ ℝ) (k : ℕ) (x : X) : ℝ :=
  ∫ ω, DyadicCollarIntegral.innerValue B z R h g k ω ∂P x

include hB hpcont hn hlaw hadapt hsmp h0 hh in
omit [SFinite μ] in
theorem finiteAverage_eq_backward (g : X →ᵇ ℝ) (k n : ℕ) (x : X) :
    finiteAverage P B z R h g k n x =
      FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R k g (L n) x := by
  rw [FiniteCollarPath.backward_eq_expectation z R k μ p hn P B hB hpcont hlaw
    ℱ hadapt hsmp g (L n) (UniformCollarPath.increments_ne_nil h hh n) x]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h0 x] with ω hω
  rw [DyadicCollarIntegral.finiteValue, hω,
    UniformCollarPath.sample_increments z R k B g h hh n 0 ω]
  simp only [DenseCollarGridLimit.product, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (BallSurvivalCutoff.nonneg z R k _), zero_add, mul_assoc]
  rfl

include hB hpcont hn hlaw hadapt hsmp h0 hh in
omit [SFinite μ] in
theorem continuous_finiteAverage (g : X →ᵇ ℝ) (k n : ℕ) :
    Continuous (finiteAverage P B z R h g k n) := by
  have he : finiteAverage P B z R h g k n =
      FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R k g (L n) := by
    funext x
    exact finiteAverage_eq_backward μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh g k n x
  rw [he]
  exact BoundedContinuousFunction.continuous _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_finiteAverage_le (g : X →ᵇ ℝ) (k n : ℕ) (x : X) :
    ‖finiteAverage P B z R h g k n x‖ ≤ ‖g‖ := by
  simpa only [finiteAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x)
      (Eventually.of_forall (DyadicCollarIntegral.norm_finiteValue_le B z R h g k n))

include hB in
omit [SecondCountableTopology X] in
theorem tendsto_innerAverage (g : X →ᵇ ℝ) (k : ℕ) (x : X) :
    Tendsto (fun n ↦ finiteAverage P B z R h g k n x) atTop
      (𝓝 (innerAverage P B z R h g k x)) :=
  DyadicCollarIntegral.tendsto_inner_integral B hB z R h (P x) g k

include hB hpcont hn hlaw hadapt hsmp h0 hh in
omit [SFinite μ] in
theorem measurable_innerAverage (g : X →ᵇ ℝ) (k : ℕ) :
    Measurable (innerAverage P B z R h g k) :=
  measurable_of_tendsto_metrizable
    (fun n ↦ (continuous_finiteAverage μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh g k n).measurable)
    (tendsto_pi_nhds.mpr (tendsto_innerAverage P B hB z R h g k))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_innerAverage_le (g : X →ᵇ ℝ) (k : ℕ) (x : X) :
    ‖innerAverage P B z R h g k x‖ ≤ ‖g‖ := by
  simpa only [innerAverage, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P x)
      (Eventually.of_forall (DyadicCollarIntegral.norm_innerValue_le B z R h g k))

include hball in
omit [SFinite μ] in
theorem inner_test_backwardClass (g f : X →ᵇ ℝ) (k : ℕ)
    (A : List {s : ℝ≥0 // 0 < s}) :
    inner ℝ (V f) (FiniteCollarExpectation.backwardClass μ p hn P B hB hpcont hlaw z R k hball g A) =
      ∫ x in Metric.ball z R, f x * FiniteCollarExpectation.backward μ p hn P B hB hpcont hlaw z R k g A x ∂μ := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [L2ProjectedTests.test_ae μ (Metric.ball z R) measurableSet_ball hball f,
    FiniteCollarExpectation.backwardClass_ae μ p hn P B hB hpcont hlaw z R k hball g A] with x hx hy
  rw [hx, hy]
  by_cases hxb : x ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb]
  · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb, zero_mul]

include hp hn hmass hsym hu hB hpcont hlaw hadapt hsmp h0 hball hh in
theorem finite_pairing (g f : X →ᵇ ℝ) (k n : ℕ) :
    (∫ x in Metric.ball z R, f x * finiteAverage P B z R h g k n x ∂μ) =
      ∫ x in Metric.ball z R, g x * finiteAverage P B z R h f k n x ∂μ := by
  have he := FiniteCollarExpectation.inner_backwardClass_reverse μ p hp hn hmass hsym r C hu
    P B hB hpcont hlaw z R k hball g f (L n)
  rw [UniformCollarPath.reverse_increments, real_inner_comm,
    inner_test_backwardClass μ p hn P B hB hpcont hlaw z R hball,
    inner_test_backwardClass μ p hn P B hB hpcont hlaw z R hball] at he
  simpa only [finiteAverage_eq_backward μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh] using he

include hB hpcont hn hlaw hadapt hsmp h0 hball hh in
omit [SFinite μ] in
theorem tendsto_pair_inner (g f : X →ᵇ ℝ) (k : ℕ) :
    Tendsto (fun n ↦ ∫ x in Metric.ball z R, f x * finiteAverage P B z R h g k n x ∂μ)
      atTop (𝓝 (∫ x in Metric.ball z R, f x * innerAverage P B z R h g k x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict (Metric.ball z R)) := isFiniteMeasure_restrict.mpr hball
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖ * ‖g‖)
  · intro n
    exact (f.continuous.measurable.mul
      (continuous_finiteAverage μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh g k n).measurable).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (norm_finiteAverage_le P B z R h g k n x)
      (norm_nonneg _) (norm_nonneg _)
  · exact Eventually.of_forall (fun x ↦ tendsto_const_nhds.mul (tendsto_innerAverage P B hB z R h g k x))

include hp hn hmass hsym hu hB hpcont hlaw hadapt hsmp h0 hball hh in
theorem inner_pairing (g f : X →ᵇ ℝ) (k : ℕ) :
    (∫ x in Metric.ball z R, f x * innerAverage P B z R h g k x ∂μ) =
      ∫ x in Metric.ball z R, g x * innerAverage P B z R h f k x ∂μ := by
  have hL := tendsto_pair_inner μ p hn P B hB hpcont hlaw z R hball ℱ hadapt hsmp h0 h hh g f k
  have hR := tendsto_pair_inner μ p hn P B hB hpcont hlaw z R hball ℱ hadapt hsmp h0 h hh f g k
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun n ↦
    (finite_pairing μ p hp hn hmass hsym r C hu P B hB hpcont hlaw z R hball
      ℱ hadapt hsmp h0 h hh g f k n).symm)))

def killedAverage (g : X →ᵇ ℝ) (x : X) : ℝ :=
  ∫ y, g y ∂BallKilledLaw.law (P x) B z R h

include hB hadapt hc hh in
omit [SecondCountableTopology X] in
theorem tendsto_killedAverage (g : X →ᵇ ℝ) (x : X) :
    Tendsto (fun k ↦ innerAverage P B z R h g k x) atTop (𝓝 (killedAverage P B z R h g x)) :=
  DyadicCollarIntegral.tendsto_killed_integral B hB z R h hh (P x) ℱ hadapt (hc x) g

include hB hpcont hn hlaw hadapt hsmp h0 hc hh in
omit [SFinite μ] in
theorem measurable_killedAverage (g : X →ᵇ ℝ) : Measurable (killedAverage P B z R h g) :=
  measurable_of_tendsto_metrizable
    (measurable_innerAverage μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh g)
    (tendsto_pi_nhds.mpr (tendsto_killedAverage P B hB z R ℱ hadapt hc h hh g))

include hB hadapt hc hh in
omit [SecondCountableTopology X] in
theorem norm_killedAverage_le (g : X →ᵇ ℝ) (x : X) : ‖killedAverage P B z R h g x‖ ≤ ‖g‖ :=
  le_of_tendsto (tendsto_killedAverage P B hB z R ℱ hadapt hc h hh g x).norm
    (Eventually.of_forall (fun k ↦ norm_innerAverage_le P B z R h g k x))

include hB hpcont hn hlaw hadapt hsmp h0 hc hball hh in
omit [SFinite μ] in
theorem tendsto_pair_killed (g f : X →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ x in Metric.ball z R, f x * innerAverage P B z R h g k x ∂μ)
      atTop (𝓝 (∫ x in Metric.ball z R, f x * killedAverage P B z R h g x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict (Metric.ball z R)) := isFiniteMeasure_restrict.mpr hball
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖ * ‖g‖)
  · intro k
    exact (f.continuous.measurable.mul
      (measurable_innerAverage μ p hn P B hB hpcont hlaw z R ℱ hadapt hsmp h0 h hh g k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (norm_innerAverage_le P B z R h g k x)
      (norm_nonneg _) (norm_nonneg _)
  · exact Eventually.of_forall (fun x ↦ tendsto_const_nhds.mul
      (tendsto_killedAverage P B hB z R ℱ hadapt hc h hh g x))

include hp hn hmass hsym hu hB hpcont hlaw hadapt hsmp h0 hc hball hh in
/-- ORIGINAL path-killed law pairings are symmetric, derived from true finite collars and both limits. -/
theorem killed_pairing (g f : X →ᵇ ℝ) :
    (∫ x in Metric.ball z R, f x * killedAverage P B z R h g x ∂μ) =
      ∫ x in Metric.ball z R, g x * killedAverage P B z R h f x ∂μ := by
  have hL := tendsto_pair_killed μ p hn P B hB hpcont hlaw z R hball ℱ hadapt hsmp h0 hc h hh g f
  have hR := tendsto_pair_killed μ p hn P B hB hpcont hlaw z R hball ℱ hadapt hsmp h0 hc h hh f g
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun k ↦
    (inner_pairing μ p hp hn hmass hsym r C hu P B hB hpcont hlaw z R hball
      ℱ hadapt hsmp h0 h hh g f k).symm)))

end BCCK.CollarPairingLimit
