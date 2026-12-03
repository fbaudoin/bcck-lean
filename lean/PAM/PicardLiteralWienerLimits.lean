module

public import PAM.PicardLiteralSymmetric
public import PAM.PicardLiteralContinuity
public import PAM.OrderedWienerFull

/-!
# Stochastic spatial limits of the actual literal heat tensors

The full multiple Wiener integral is continuous on the standard symmetric tensor
power. The already proved absolute spatial convergence therefore survives
symmetrization and stochastic integration, at every order. These limits use the
literal deterministic heat kernels, not preimages of Picard random variables.
Identifying their values with the Picard recursion is a separate causal step.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PicardLiteralWienerLimits

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original normalized average, taking values in the complete symmetric domain. -/
def symmetrize (n : ℕ) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n →L[ℝ]
      OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n :=
  (OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n).codRestrict _
    (fun h ↦ OrderedWienerTensor.average_mem _ h)

/-- Actual stochastic integration after exactly one normalized deterministic average. -/
def integrate (n : ℕ) :
    OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n →L[ℝ] Lp ℝ 2 μ :=
  (OrderedWienerFull.integral G N n).comp (symmetrize G N n)

/-- The constructed stochastic value is the multiple integral of the independently
constructed literal symmetric heat tensor. -/
theorem integrate_ordered (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    integrate G N n (PicardLiteralTensor.ordered G N β f n t x) =
      OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n t x) := rfl

omit [μ.IsComplete] in
/-- Absolute original-coordinate convergence survives the normalized symmetric average. -/
theorem hasSum_symmetric_coordinate (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦
      symmetrize G N n (PicardLiteralTensor.coordinate G N β f n t x y))
      (PicardLiteralTensor.symmetric G N β f n t x) :=
  (symmetrize G N n).hasSum (PicardLiteralTensor.hasSum_coordinate G N β L hL hd f n t x)

/-- The actual literal multiple integral is the unconditional L² limit of its
finite original-coordinate stochastic integrals. No stochastic Fubini premise is used. -/
theorem hasSum_integrate_coordinate (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦
      integrate G N n (PicardLiteralTensor.coordinate G N β f n t x y))
      (OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n t x)) :=
  (integrate G N n).hasSum (PicardLiteralTensor.hasSum_coordinate G N β L hL hd f n t x)

/-- These stochastic spatial limits are absolutely convergent in probability L²,
with arbitrary vertex type and the original signed covariance Hilbert norm. -/
theorem summable_norm_integrate_coordinate (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    Summable (fun y : Fin n → V ↦
      ‖integrate G N n (PicardLiteralTensor.coordinate G N β f n t x y)‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun y ↦ (integrate G N n).le_opNorm _)
  exact (PicardLiteralTensor.summable_norm_coordinate G N β L hL hd f n t x).mul_left _

/-- The manuscript's finite extended diagonal hypothesis suffices for the actual
stochastic spatial limit; no stronger real covariance bound is introduced. -/
theorem hasSum_integrate_coordinate_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦
      integrate G N n (PicardLiteralTensor.coordinate G N β f n t x y))
      (OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N β f n t x)) :=
  hasSum_integrate_coordinate G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n t x

/-- Stochastic integration transports actual tensor approximation limits; the
limit is fixed by the literal kernel rather than chosen as a stochastic preimage. -/
theorem tendsto_integrate {ι : Type*} {l : Filter ι} (n : ℕ)
    (h : ι → OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n)
    (β : ℝ) (f : G.Bounded) (t : ℝ≥0) (x : V)
    (hh : Filter.Tendsto h l (𝓝 (PicardLiteralTensor.ordered G N β f n t x))) :
    Filter.Tendsto (fun i ↦ integrate G N n (h i)) l
      (𝓝 (OrderedWienerFull.integral G N n
        (PicardLiteralTensor.symmetric G N β f n t x))) :=
  ((integrate G N n).continuous.tendsto _).comp hh

/-- The actual multiple integral of the literal heat tensor is strongly continuous
in terminal time. This is a justified stochastic limit, before Picard identification. -/
theorem continuous_integral_symmetric (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded) (n : ℕ) (x : V) :
    Continuous (fun t ↦ OrderedWienerFull.integral G N n
      (PicardLiteralTensor.symmetric G N β f n t x)) :=
  (integrate G N n).continuous.comp
    (PicardLiteralContinuity.continuous_ordered G N β L hL hd f n x)

/-- Finite extended diagonal control is the only graph covariance input for
strong time continuity of the actual literal multiple integrals. -/
theorem continuous_integral_symmetric_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (x : V) :
    Continuous (fun t ↦ OrderedWienerFull.integral G N n
      (PicardLiteralTensor.symmetric G N β f n t x)) :=
  continuous_integral_symmetric G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n x

/-- Exact normalization of the stochastic approximation error, in the inherited
symmetric tensor norm. This is an isometry identity, not a literal chaos estimate. -/
theorem norm_integrate_sub_sq (n : ℕ)
    (h k : OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n) :
    ‖integrate G N n h - integrate G N n k‖ ^ 2 =
      (Nat.factorial n : ℝ) * ‖symmetrize G N n (h - k)‖ ^ 2 := by
  rw [← map_sub]
  exact OrderedWienerFull.norm_integral_sq G N n _

end PAM.PicardLiteralWienerLimits
