module
public import BCCK.HilbertWienerTransport
public import PAM.OrthogonalDampingSymmetry
/-! # Conserved original expectation under actual Gaussian chaos damping

The actual same-noise spectral operator fixes the degree-zero constant. Its
proved Hilbert symmetry therefore conserves expectation even for ambient L²
variables carrying unrelated randomness. Nonzero nonnegative inputs retain a
strictly positive expectation. This alone does not prove pointwise positivity
preservation or improvement of the full infinite-dimensional operator.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GaussianDampingMean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise

/-- The actual spectral damping fixes the actual scalar constant on original Ω/P. -/
theorem damping_one (s : ℝ≥0) :
    PAM.WienerDamping.damping G N s (PAM.OrderedWienerFull.constant N 1) =
      PAM.OrderedWienerFull.constant N 1 := by
  rw [← PAM.OrderedWienerFull.integral_scalarKernel G N 1, PAM.WienerDamping.damping_integral]
  simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_smul]

/-- Actual damping conserves the original expectation, even with unrelated ambient randomness. -/
theorem integral_damping (s : ℝ≥0) (F : Lp ℝ 2 P) :
    (∫ ω, PAM.WienerDamping.damping G N s F ω ∂P) = ∫ ω, F ω ∂P := by
  let e := PAM.OrderedWienerFull.constant N 1
  have hinner (z : Lp ℝ 2 P) : inner ℝ z e = ∫ ω, z ω ∂P := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [PAM.OrderedWienerFull.constant_ae_eq N 1] with ω hω
    rw [show e ω = 1 from hω, mul_one]
  have he : PAM.WienerDamping.damping G N s e = e := damping_one D s
  calc
    _ = inner ℝ (PAM.WienerDamping.damping G N s F) e := (hinner _).symm
    _ = inner ℝ F (PAM.WienerDamping.damping G N s e) :=
      PAM.OrthogonalDamping.inner_damping (PAM.WienerDamping.orthogonalFamily G N) s F e
    _ = ∫ ω, F ω ∂P := by rw [he, hinner]

/-- A nonzero nonnegative actual L² input keeps a strictly positive original expectation. -/
theorem integral_damping_pos (s : ℝ≥0) (F : Lp ℝ 2 P)
    (hn : 0 ≤ᵐ[P] F) (hz : F ≠ 0) :
    0 < ∫ ω, PAM.WienerDamping.damping G N s F ω ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hi : Integrable (fun ω ↦ F ω) P := (Lp.memLp F).integrable (by norm_num)
  have hF0 : ¬ (F : Ω → ℝ) =ᵐ[P] 0 := by
    intro he
    exact hz (Lp.ext (he.trans (Filter.EventuallyEq.symm
      (Lp.coeFn_zero ℝ 2 P : (0 : Lp ℝ 2 P) =ᵐ[P] (0 : Ω → ℝ)))))
  have hne : (∫ ω, F ω ∂P) ≠ 0 :=
    fun he ↦ hF0 ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he)
  rw [integral_damping D]
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hne)

end BCCK.GaussianDampingMean
