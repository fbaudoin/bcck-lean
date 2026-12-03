module

public import BCCK.HilbertWienerTransport
public import BCCK.HilbertSymmetrization

/-! # Original all-tensor multiple Wiener integrals with exact factorial energy

The constructed symmetric integrals are composed with the literal 1/n!
permutation average. Their original probability space and noise are retained.
-/

@[expose] public section
open MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace BCCK.MultipleWienerIntegral
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- The actual multiple Wiener integral on every original completed tensor kernel. -/
def integral (n : ℕ) : HilbertPower T n →L[ℝ] Lp ℝ 2 P :=
  (HilbertWienerTransport.integral D basis n).comp (HilbertSymmetrization.projection T n)

/-- Original symmetric tensors retain the same constructed integral exactly. -/
theorem integral_symmetric (n : ℕ) (f : SymmetricPower T n) :
    integral D basis n f = HilbertWienerTransport.integral D basis n f := by
  change HilbertWienerTransport.integral D basis n (HilbertSymmetrization.projection T n f) = _
  rw [HilbertSymmetrization.projection_symmetric]

/-- The actual integral depends only on the literal factorial-normalized symmetrization. -/
theorem integral_average (n : ℕ) (f : HilbertPower T n) :
    integral D basis n (average T n f) = integral D basis n f := by
  change HilbertWienerTransport.integral D basis n (HilbertSymmetrization.projection T n (average T n f)) = _
  rw [HilbertSymmetrization.projection_average]
  rfl

/-- Exact source n! energy for every original completed tensor. -/
theorem norm_integral_sq (n : ℕ) (f : HilbertPower T n) :
    ‖integral D basis n f‖ ^ 2 = (n.factorial : ℝ) * ‖average T n f‖ ^ 2 :=
  HilbertWienerTransport.norm_integral_sq D basis n (HilbertSymmetrization.projection T n f)

/-- The full original tensor norm bounds the actual factorial energy. -/
theorem norm_integral_sq_le (n : ℕ) (f : HilbertPower T n) :
    ‖integral D basis n f‖ ^ 2 ≤ (n.factorial : ℝ) * ‖f‖ ^ 2 := by
  rw [norm_integral_sq]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (HilbertSymmetrization.norm_average_le T n f))
    (Nat.cast_nonneg _)

/-- Every positive-order actual integral is centered on the SAME original probability space. -/
theorem integral_mean_zero (n : ℕ) (hn : 0 < n) (f : HilbertPower T n) :
    (∫ ω, integral D basis n f ω ∂P) = 0 :=
  HilbertWienerTransport.integral_mean_zero D basis n hn (HilbertSymmetrization.projection T n f)

/-- Actual different orders are orthogonal without imposing symmetry on the original tensors. -/
theorem inner_integral_of_ne (m n : ℕ) (hmn : m ≠ n) (f : HilbertPower T m) (g : HilbertPower T n) :
    inner ℝ (integral D basis m f) (integral D basis n g) = 0 :=
  HilbertWienerTransport.inner_integral_of_ne D basis m n hmn
    (HilbertSymmetrization.projection T m f) (HilbertSymmetrization.projection T n g)

/-- The actual second moment is precisely the original scalar L² squared norm. -/
theorem variance_eq_norm_sq (n : ℕ) (f : HilbertPower T n) :
    (∫ ω, integral D basis n f ω ^ 2 ∂P) = ‖integral D basis n f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ ↦ pow_two _)

/-- Literal original expectation is exactly n! times the symmetrized kernel energy. -/
theorem variance (n : ℕ) (f : HilbertPower T n) :
    (∫ ω, integral D basis n f ω ^ 2 ∂P) = (n.factorial : ℝ) * ‖average T n f‖ ^ 2 := by
  rw [variance_eq_norm_sq, norm_integral_sq]

/-- The source multiple-integral isometry inequality on the full original tensor Hilbert space. -/
theorem variance_le (n : ℕ) (f : HilbertPower T n) :
    (∫ ω, integral D basis n f ω ^ 2 ∂P) ≤ (n.factorial : ℝ) * ‖f‖ ^ 2 := by
  rw [variance_eq_norm_sq]
  exact norm_integral_sq_le D basis n f

/-- Actual first integrals retain the literal given raw W observable. -/
theorem first_ae (f : T) :
    integral D basis 1 (PAM.OrderedWienerCompatibility.firstTensor T f : HilbertPower T 1) =ᵐ[P] D.W f := by
  rw [integral_symmetric]
  exact HilbertWienerTransport.integral_firstTensor_ae D basis f

end BCCK.MultipleWienerIntegral
