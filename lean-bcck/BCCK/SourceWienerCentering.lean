module

public import BCCK.SourceWienerExpansion

/-! # The literal source mean term and positive-order Wiener expansion

Order zero is identified with the actual original expectation by continuity
of the L² expectation functional and centering of every positive order.
The resulting expansion and uniqueness use only the original all-W source
information, with no ambient randomness assumption.
-/

@[expose] public section
open MeasureTheory
open scoped Topology
noncomputable section
namespace BCCK.SourceWienerCentering
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "N" => D.indexedNoise
local notation "I" => HilbertWienerTransport.integral D basis

/-- Actual scalar coefficient of an arbitrary original zeroth symmetric tensor. -/
def coefficient (f : HilbertWienerTransport.Kernel H 0) : ℝ :=
  PAM.OrderedWienerFull.scalar T f.val

omit [CompleteSpace H] in
/-- Every zeroth tensor is its actual scalar coefficient, not an additional scalar subspace. -/
theorem scalarKernel_coefficient (f : HilbertWienerTransport.Kernel H 0) :
    PAM.OrderedWienerFull.scalarKernel T (coefficient f) = f := by
  apply Subtype.ext
  apply (PAM.OrderedWienerFull.scalar T).injective
  exact PAM.OrderedWienerFull.scalar_coe T (coefficient f)

/-- The actual zeroth integral is the scalar constant of its original tensor coefficient. -/
theorem integral_zero (f : HilbertWienerTransport.Kernel H 0) :
    I 0 f = PAM.OrderedWienerFull.constant N (coefficient f) := by
  calc
    I 0 f = I 0 (PAM.OrderedWienerFull.scalarKernel T (coefficient f)) :=
      congrArg (I 0) (scalarKernel_coefficient f).symm
    _ = _ := HilbertWienerTransport.integral_zero D basis (coefficient f)

/-- Original expectation of a zeroth integral is exactly its scalar coefficient. -/
theorem expectation_zero (f : HilbertWienerTransport.Kernel H 0) :
    PAM.OrderedWienerFull.expectation N (I 0 f) = coefficient f := by
  have : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [integral_zero, PAM.OrderedWienerFull.expectation_eq_integral,
    integral_congr_ae (PAM.OrderedWienerFull.constant_ae_eq N (coefficient f)),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Every actual positive symmetric chaos is orthogonal to all original scalar constants. -/
theorem inner_constant_positive (c : ℝ) (n : ℕ) (hn : 0 < n)
    (f : HilbertWienerTransport.Kernel H n) :
    inner ℝ (PAM.OrderedWienerFull.constant N c) (I n f) = 0 :=
  PAM.OrderedWienerFull.inner_constant_integral (HilbertNoisePresentation.unitMass (H := H))
    N c n hn (HilbertWienerTransport.kernelEquivalence D basis n f)

/-- Actual L² convergence identifies the zeroth coefficient with literal original E[F]. -/
theorem coefficient_eq_expectation (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ I n (f n)) F) :
    coefficient (f 0) = ∫ ω, F ω ∂P := by
  have h := (PAM.OrderedWienerFull.expectation N).hasSum hs
  have he (n : ℕ) : PAM.OrderedWienerFull.expectation N (I n (f n)) =
      if n = 0 then coefficient (f 0) else 0 := by
    cases n with
    | zero => simpa using expectation_zero D basis (f 0)
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), PAM.OrderedWienerFull.expectation_eq_integral]
      exact HilbertWienerTransport.integral_mean_zero D basis (n + 1) (Nat.succ_pos n) (f (n + 1))
  have h' : HasSum (fun n : ℕ ↦ if n = 0 then coefficient (f 0) else 0)
      (PAM.OrderedWienerFull.expectation N F) := by
    change HasSum (fun n ↦ PAM.OrderedWienerFull.expectation N (I n (f n))) _ at h
    rw [show (fun n ↦ PAM.OrderedWienerFull.expectation N (I n (f n))) =
      (fun n ↦ if n = 0 then coefficient (f 0) else 0) from funext he] at h
    exact h
  exact (h'.unique (hasSum_ite_eq 0 (coefficient (f 0)))).symm.trans
    (PAM.OrderedWienerFull.expectation_eq_integral N F)

/-- The original order-zero random variable is exactly the constant original expectation. -/
theorem integral_zero_eq_expectation (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ I n (f n)) F) :
    I 0 (f 0) = PAM.OrderedWienerFull.constant N (∫ ω, F ω ∂P) := by
  rw [integral_zero, coefficient_eq_expectation D basis f F hs]

/-- Removing the true source mean term leaves the actual positive-order convergent series. -/
theorem hasSum_positive (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ I n (f n)) F) :
    HasSum (fun n ↦ I (n + 1) (f (n + 1)))
      (F - PAM.OrderedWienerFull.constant N (∫ ω, F ω ∂P)) := by
  have h := (hasSum_nat_add_iff' 1).mpr hs
  simpa only [Finset.sum_range_one, integral_zero_eq_expectation D basis f F hs] using h

/-- Literal original F=E[F]+sum of positive-order actual integrals, in original L². -/
theorem eq_expectation_add_tsum (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (F : Lp ℝ 2 P) (hs : HasSum (fun n ↦ I n (f n)) F) :
    F = PAM.OrderedWienerFull.constant N (∫ ω, F ω ∂P) + ∑' n, I (n + 1) (f (n + 1)) := by
  have h := (hasSum_positive D basis f F hs).tsum_eq
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

/-- The source's unique symmetric positive-order kernels, with its literal E[F] mean term. -/
theorem existsUnique_positive (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D] F P) :
    ∃! f : (n : ℕ) → HilbertWienerTransport.Kernel H (n + 1),
      HasSum (fun n ↦ I (n + 1) (f n))
        (F - PAM.OrderedWienerFull.constant N (∫ ω, F ω ∂P)) := by
  obtain ⟨g, hg, huniq⟩ := SourceWienerExpansion.existsUnique_expansion D basis F hF
  refine ⟨(fun n ↦ g (n + 1)), hasSum_positive D basis g F hg, ?_⟩
  intro f hf
  let g' : (n : ℕ) → HilbertWienerTransport.Kernel H n
    | 0 => PAM.OrderedWienerFull.scalarKernel T (∫ ω, F ω ∂P)
    | n + 1 => f n
  have hfull : HasSum (fun n ↦ I n (g' n)) F := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one, g', HilbertWienerTransport.integral_zero] using hf
  have he := huniq g' hfull
  funext n
  exact congrFun he (n + 1)

end BCCK.SourceWienerCentering
