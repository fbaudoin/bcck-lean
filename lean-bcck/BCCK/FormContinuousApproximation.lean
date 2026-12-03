module
public import BCCK.OriginalAbsoluteCapacityTest
public import BCCK.FormCapacityTail
public import BCCK.FormCapacityMeasure
/-! # Fast continuous form sequences have capacity-zero exceptional limsups

Actual absolute tests and norm-summable differences yield small open tail covers.
The resulting limsup has zero variational capacity and zero original measure.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalAbsoluteCapacityTest
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s
local notation "test" => levelTest μ p hp hn hmass hsym r C hu s
def scale (n : ℕ) : ℝ := (1/2)^n

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

variable (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s) (f : ℕ → X → ℝ)
  (hf : ∀ n, Continuous (f n))
  (hrep : ∀ n, (OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s (v n) : X → ℝ) =ᵐ[μ] f n)
  (hfast : Summable (fun n ↦ (scale n)⁻¹ * ‖v n-v (n+1)‖))

def family (n : ℕ) : F := test (v n-v (n+1)) (scale n)
local notation "tests" => family μ p hp hn hmass hsym r C hu s v

def bad (n : ℕ) : Set X := {x | scale n < |f n x-f (n+1) x|}

include hf in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem bad_open (n : ℕ) : IsOpen (bad f n) :=
  isOpen_lt continuous_const ((hf n).sub (hf (n+1))).abs

include hrep in
theorem diff_rep (n : ℕ) :
    (j (v n-v (n+1)) : X → ℝ) =ᵐ[μ] fun x ↦ f n x-f (n+1) x := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (j (v n)) (j (v (n+1))),hrep n,hrep (n+1)] with x hx hy hz
  rw [hx]
  change (j (v n) : X → ℝ) x - (j (v (n+1)) : X → ℝ) x = _
  rw [hy,hz]

include hfast in
theorem family_summable : Summable (fun n ↦ ‖tests n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_levelTest_le μ p hp hn hmass hsym r C hu s
      (v n-v (n+1)) (scale n) (scale_pos n)) hfast

theorem family_nonneg (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ (j (tests n) : X → ℝ) x :=
  levelTest_nonneg μ p hp hn hmass hsym r C hu s (v n-v (n+1)) (scale n)

include hf hrep in
theorem family_admissible (n : ℕ) :
    ∀ᵐ x ∂μ.restrict (bad f n), 1 ≤ (j (tests n) : X → ℝ) x :=
  levelTest_admissible μ p hp hn hmass hsym r C hu s (v n-v (n+1))
    (fun x ↦ f n x-f (n+1) x) ((hf n).sub (hf (n+1)))
    (diff_rep μ p hp hn hmass hsym r C hu s v f hrep n) (scale n) (scale_pos n)

include hf hrep hfast in
theorem capacity_bad_limsup_zero :
    OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s (⋂ m, ⋃ n, bad f (n+m)) = 0 :=
  FormCapacityTail.capacity_limsup_zero μ j (bad f) (bad_open f hf) tests
    (family_summable μ p hp hn hmass hsym r C hu s v hfast)
    (family_nonneg μ p hp hn hmass hsym r C hu s v)
    (family_admissible μ p hp hn hmass hsym r C hu s v f hf hrep)

include hf hrep hfast in
theorem measure_bad_limsup_zero : μ (⋂ m, ⋃ n, bad f (n+m)) = 0 :=
  OriginalCapacityMeasure.measure_zero_of_capacity_zero μ p hp hn hmass hsym r C hu s _
    (capacity_bad_limsup_zero μ p hp hn hmass hsym r C hu s v f hf hrep hfast)
end BCCK.OriginalAbsoluteCapacityTest
