module

public import BCCK.GivenWickSeries
public import BCCK.SourceWienerCentering

/-! # The compensated Gaussian paired with an actual Wiener expansion -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GivenGaussianChaosPairing

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "T" => TemporalNoise.Space H
local notation "J" => HilbertWienerTransport.integral D basis
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "Diag" => PAM.WienerDiagonalTensor.diagonal T

/-- Different orders vanish, and the Wick reciprocal factorial cancels the
multiple-integral factorial on the single surviving order. -/
theorem inner_integral (v : T) (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    inner ℝ (J n f) (W v) = inner ℝ f (Diag n v) := by
  have h := (innerSL ℝ (J n f)).hasSum (GivenWickSeries.hasSum_term D basis v)
  have he (m : ℕ) : inner ℝ (J n f) (GivenWickSeries.term D basis v m) =
      if m = n then inner ℝ f (Diag n v) else 0 := by
    rw [GivenWickSeries.term, real_inner_smul_right]
    by_cases hmn : m = n
    · subst m
      rw [ite_eq_left rfl, HilbertWienerTransport.inner_integral, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero n)), one_mul]
    · rw [ite_eq_right hmn, HilbertWienerTransport.inner_integral_of_ne D basis n m (Ne.symm hmn),
        mul_zero]
  change HasSum (fun m ↦ inner ℝ (J n f) (GivenWickSeries.term D basis v m)) _ at h
  rw [funext he] at h
  exact h.unique (hasSum_ite_eq n (inner ℝ f (Diag n v)))

/-- The original probability pairing is the convergent series of the exact
completed tensor pairings. -/
theorem hasSum_pair (v : T) (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ J n (f n)) F) :
    HasSum (fun n ↦ inner ℝ (f n) (Diag n v))
      (∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry v ω ∂P) := by
  have hp := (innerSL ℝ (W v)).hasSum hs
  change HasSum (fun n ↦ inner ℝ (W v) (J n (f n))) (inner ℝ (W v) F) at hp
  have heng : (∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry v ω ∂P) =
      inner ℝ (W v) F := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [PAM.WickCylinderProjection.value_ae D.isometry (GivenWickAverage.law D) v]
      with ω hω
    rw [hω, mul_comm]
  have he (n : ℕ) : inner ℝ (W v) (J n (f n)) = inner ℝ (f n) (Diag n v) :=
    (real_inner_comm _ _).trans (inner_integral D basis v n (f n))
  rwa [funext he, ← heng] at hp

/-- The zero-order pairing is the integral of the original random variable.
The remaining convergent series is the paper's sum over positive orders. -/
theorem hasSum_positive (v : T) (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ J n (f n)) F) :
    HasSum (fun n ↦ inner ℝ (f (n + 1)) (Diag (n + 1) v))
      ((∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry v ω ∂P) -
        ∫ ω, F ω ∂P) := by
  have hzero : inner ℝ (f 0) (Diag 0 v) = ∫ ω, F ω ∂P := by
    have hf := SourceWienerCentering.scalarKernel_coefficient (f 0)
    rw [PAM.WienerDiagonalTensor.diagonal_zero, ← hf, HilbertWienerTransport.scalarKernel_smul]
    let e : HilbertWienerTransport.Kernel H 0 := PAM.OrderedWienerFull.scalarKernel T 1
    change inner ℝ (SourceWienerCentering.coefficient (f 0) • e) e = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hunit : ‖PAM.OrderedWienerFull.scalarKernel T 1‖ = 1 := by
      change ‖UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
        (E := PAM.OrderedWienerTensor.Power T 0) (ULift.up (1 : ℝ))‖ = 1
      rw [LinearIsometry.norm_map]
      change ‖(1 : ℝ)‖ = 1
      exact norm_one
    rw [hunit, one_pow, mul_one]
    exact SourceWienerCentering.coefficient_eq_expectation D basis f F hs
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_pair D basis v f F hs)
  simpa only [Finset.sum_range_one, hzero] using h

/-- The compensated original noise pairs with the original expansion as its
mean plus the sum of exact positive-order Hilbert pairings. -/
theorem integral_eq (v : T) (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ J n (f n)) F) :
    (∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry v ω ∂P)
      = (∫ ω, F ω ∂P) + ∑' n, inner ℝ (f (n + 1)) (Diag (n + 1) v) := by
  have h := (hasSum_positive D basis v f F hs).tsum_eq
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

end BCCK.GivenGaussianChaosPairing
