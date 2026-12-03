module

public import PAM.PicardLiteralChronological
public import PAM.PicardLiteralWienerLimits
public import PAM.OrderedWienerCausalCompatibility

/-!
# Actual predictable creation for the completed literal heat kernels

The deterministically constructed chronological lift is used in the original
predictable creation map. This gives its genuine Itô integral and deterministic
row compatibility. Identifying that row with the time/spatial heat-chain prefix
recursion is a further slicing theorem, not a hypothesis of this construction.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace PAM.PicardLiteralCreation

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The independently constructed literal completed kernel, integrated by the
original ordered Wiener map, is the full multiple integral of its symmetric tensor. -/
theorem integral_completed_succ (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerCompletion.integral G N (n + 1)
        (PicardLiteralChronological.completed G N β L hL hd f (n + 1) t x) =
      OrderedWienerFull.integral G N (n + 1)
        (PicardLiteralTensor.symmetric G N β f (n + 1) t x) := by
  rw [← PicardLiteralChronological.symmetricTensor_completed G N β L hL hd f (n + 1) t x]
  exact (OrderedWienerFull.integral_symmetricTensor G N (n + 1) (Nat.succ_pos n) _).symm

/-- A genuine predictable integrand constructed for the actual literal heat kernel. -/
def predictable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) : ElementaryPredictableLp.Target G N :=
  OrderedWienerCreation.lift G N n
    (PicardLiteralChronological.completed G N β L hL hd f (n + 1) t x)

/-- Randomizing the actual deterministic last row gives this precise predictable
class. No causal membership or row compatibility is supplied as an assumption. -/
theorem product_realize_completed (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerCoefficient.product G N n (OrderedWienerRows.realize G N n
      (PicardLiteralChronological.completed G N β L hL hd f (n + 1) t x)) =
        (predictable G N β L hL hd f n t x).val :=
  OrderedWienerCausalCompatibility.product_realize G N n _

/-- The actual Itô integral of the constructed predictable last row is the full
multiple integral of the literal symmetric heat kernel, with its original factorial. -/
theorem integral_predictable (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    FullPredictableIntegral.integral G N (predictable G N β L hL hd f n t x) =
      OrderedWienerFull.integral G N (n + 1)
        (PicardLiteralTensor.symmetric G N β f (n + 1) t x) :=
  (OrderedWienerCreation.integral_lift G N n _).trans
    (integral_completed_succ G N β L hL hd f n t x)

omit [μ.IsComplete] in
/-- The deterministic chronological lift is strongly continuous in terminal time,
proved through its isometric tensor realization rather than assumed of the lift. -/
theorem continuous_completed (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (x : V) :
    Continuous (fun t ↦ PicardLiteralChronological.completed G N β L hL hd f n t x) := by
  apply (OrderedWienerCompletion.tensor G N n).isometry.comp_continuous_iff.mp
  simpa only [Function.comp_def, PicardLiteralChronological.tensor_completed] using
    PicardLiteralContinuity.continuous_ordered G N β L hL hd f n x

/-- The actual predictable last-row classes have strong time continuity; their
stochastic integrals therefore admit the corresponding justified L² time limits. -/
theorem continuous_predictable (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (x : V) :
    Continuous (fun t ↦ predictable G N β L hL hd f n t x) :=
  (OrderedWienerCreation.lift G N n).continuous.comp
    (continuous_completed G N β L hL hd f (n + 1) x)

omit [μ.IsComplete] in
/-- Continuity of the original graph heat weight used in the concrete last slot. -/
theorem continuous_heatWeight (β : ℝ) (t : ℝ≥0) (x y : V) :
    Continuous (fun s : ℝ≥0 ↦ β * G.heatTransitionKernel ((t : ℝ) - s) x y) :=
  continuous_const.mul ((G.continuous_heatTransitionKernel x y).comp
    (continuous_const.sub NNReal.continuous_coe))

/-- A concrete one-site heat-weighted chronological kernel, constructed from the
actual literal prefix after proving its time continuity and deterministic past membership.
Equality of its spatial sum with the next literal kernel needs the further row comparison. -/
def heatComponent (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x y : V) :
    OrderedWienerCompletion.Domain G N (n + 1) :=
  OrderedWienerCausal.weightedKernel G N n t y
    (fun s ↦ β * G.heatTransitionKernel ((t : ℝ) - s) x y)
    (continuous_heatWeight G β t x y)
    (fun s ↦ PicardLiteralChronological.completed G N β L hL hd f n s y)
    (continuous_completed G N β L hL hd f n y)
    (fun s ↦ PicardLiteralChronological.completed_mem_past G N β L hL hd f n s y)

/-- Its literal deterministic last-time row, before random coefficient realization. -/
def heatRow (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x y : V) :
    Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  OrderedWienerCausal.continuousRow G N n t y
    (fun s ↦ (β * G.heatTransitionKernel ((t : ℝ) - s) x y) •
      PicardLiteralChronological.completed G N β L hL hd f n s y)
    ((continuous_heatWeight G β t x y).smul
      (continuous_completed G N β L hL hd f n y))

omit [μ.IsComplete] in
/-- Concrete heat-weighted literal prefixes have precisely the constructed last row. -/
theorem realize_heatComponent (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x y : V) :
    OrderedWienerRows.realize G N n (heatComponent G N β L hL hd f n t x y) =
      heatRow G N β L hL hd f n t x y :=
  OrderedWienerCausal.realize_weightedKernel G N n t y _ _ _ _ _

/-- The actual heat-weighted prefix row gives a genuine predictable integrand and
its original Itô integral. All past and continuity prerequisites are discharged. -/
theorem exists_heat_predictable (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x y : V) :
    ∃ u : ElementaryPredictableLp.Target G N,
      u.val = OrderedWienerCoefficient.product G N n (heatRow G N β L hL hd f n t x y) ∧
      FullPredictableIntegral.integral G N u = OrderedWienerCompletion.integral G N (n + 1)
        (heatComponent G N β L hL hd f n t x y) :=
  OrderedWienerCausalCompatibility.exists_weighted_predictable G N n t y _ _ _ _ _

end PAM.PicardLiteralCreation
