module
public import BCCK.CovarianceWienerBlock
public import BCCK.WienerIsometryFullTransport

/-! # Original covariance block coefficients with the actual shifted noise

The later full joint test is shifted by its literal strict cutoff. Its multiple integral
is identified with the unshifted coefficient read by `IsonormalTimeTransport.data D shift`,
on the same original sample space and measure. Earlier support is proved on raw tests;
no supported tensor representation or stochastic product formula is assumed. F and G
may name the actual source symmetric kernels through their deterministic projection
equalities. Degree zero follows the same formula.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.CovarianceWienerShift
open PAM.OrderedWienerTensor
/-- Transport an already identified shifted vector under the original full Wiener integral. -/
private theorem shifted_integral {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    {Q : Measure Ω} [Q.IsComplete] (D : IsonormalData.Data H Ω Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H) (n : ℕ)
    (u v : HilbertPower (TemporalNoise.Space H) n)
    (hv : v = HilbertTensorTransport.completedMap e n u) :
    MultipleWienerIntegral.integral D basis n v =
      MultipleWienerIntegral.integral (IsonormalTimeTransport.data D e) basis n u := by
  rw [hv,WienerIsometryFullTransport.integral]

/-- Generic Hilbert-space transport keeps all nonlinear coefficient comparisons abstract. -/
private theorem integral_product_of_shifted_vectors {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    {Q : Measure Ω} [Q.IsComplete] (D : IsonormalData.Data H Ω Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H) (n m : ℕ)
    (u : HilbertPower (TemporalNoise.Space H) n)
    (v delayed : HilbertPower (TemporalNoise.Space H) m)
    (w : HilbertPower (TemporalNoise.Space H) (n+m))
    (F : SymmetricPower (TemporalNoise.Space H) n)
    (G : SymmetricPower (TemporalNoise.Space H) m)
    (hF : HilbertSymmetrization.projection (TemporalNoise.Space H) n u = F)
    (hG : HilbertSymmetrization.projection (TemporalNoise.Space H) m v = G)
    (hv : delayed = HilbertTensorTransport.completedMap e m v)
    (h : HilbertWienerTransport.integral D basis (n+m)
      (HilbertSymmetrization.projection (TemporalNoise.Space H) (n+m) w) =ᵐ[Q] fun ω ↦
        HilbertWienerTransport.integral D basis n
          (HilbertSymmetrization.projection (TemporalNoise.Space H) n u) ω *
        HilbertWienerTransport.integral D basis m
          (HilbertSymmetrization.projection (TemporalNoise.Space H) m delayed) ω) :
    HilbertWienerTransport.integral D basis (n+m)
      (HilbertSymmetrization.projection (TemporalNoise.Space H) (n+m) w) =ᵐ[Q] fun ω ↦
      HilbertWienerTransport.integral D basis n F ω *
        HilbertWienerTransport.integral (IsonormalTimeTransport.data D e) basis m G ω := by
  have hearly : HilbertWienerTransport.integral D basis n
      (HilbertSymmetrization.projection (TemporalNoise.Space H) n u) =
      HilbertWienerTransport.integral D basis n F :=
    congrArg (HilbertWienerTransport.integral D basis n) hF
  have hlate : HilbertWienerTransport.integral D basis m
      (HilbertSymmetrization.projection (TemporalNoise.Space H) m delayed) =
      HilbertWienerTransport.integral (IsonormalTimeTransport.data D e) basis m G :=
    (shifted_integral D basis e m v delayed hv).trans
      (congrArg (HilbertWienerTransport.integral (IsonormalTimeTransport.data D e) basis m) hG)
  filter_upwards [h] with ω hω
  exact hω.trans (congrArg₂ (fun a b : ℝ ↦ a*b)
    (congrArg (fun L : Lp ℝ 2 Q ↦ L ω) hearly)
    (congrArg (fun L : Lp ℝ 2 Q ↦ L ω) hlate))

section Covariance
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
  {K : Y → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set Y) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible ν K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ y, ∀ᶠ k in atTop, y ∈ S k)
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data
    (SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK)) Ω Q)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK))))
local notation "CB" => SobolevCompletion.Hilbert (AdmissiblePotential.transform ν hK)
local notation "CT" => TemporalNoise.Space CB
local notation "CV" => CovarianceTemporalTests.vector ν hK S hS hadmS hcover

include S hS hadmS hcover D basis in
/-- Actual full covariance tests yield the original early/shifted-original-noise product. -/
theorem integral_ae (a : ℝ) (ha : 0 ≤ a) (n m : ℕ)
    (f : CovarianceTemporalTests.TestSpace ν hK n)
    (g : CovarianceTemporalTests.TestSpace ν hK m)
    (F : SymmetricPower CT n) (G : SymmetricPower CT m)
    (hF : HilbertSymmetrization.projection CT n (CV n f) = F)
    (hG : HilbertSymmetrization.projection CT m (CV m g) = G)
    (hf : ∀ t, t ∉ TemporalWindowTensor.window (Iio a) n → ∀ x,
      (f : (Fin n → ℝ) × (Fin n → Y) → ℝ) (t,x) = 0) :
    HilbertWienerTransport.integral D basis (n+m)
      (HilbertSymmetrization.projection CT (n+m)
        (CV (n+m) (CovarianceTemporalAppend.test ν hK n m f
          (CovarianceTemporalShift.test ν hK a ha m g)))) =ᵐ[Q] fun ω ↦
      HilbertWienerTransport.integral D basis n F ω *
        HilbertWienerTransport.integral
          (IsonormalTimeTransport.data D (TemporalExtension.shift a ha)) basis m G ω :=
  integral_product_of_shifted_vectors D basis (TemporalExtension.shift a ha) n m
    (CV n f) (CV m g) (CV m (CovarianceTemporalShift.test ν hK a ha m g))
    (CV (n+m) (CovarianceTemporalAppend.test ν hK n m f
      (CovarianceTemporalShift.test ν hK a ha m g))) F G hF hG
    (CovarianceTemporalShift.vector_test ν hK S hS hadmS hcover a ha m g)
    (CovarianceWienerBlock.shifted_integral_ae ν hK S hS hadmS hcover D basis
      a ha n m f g hf)
end Covariance
end BCCK.CovarianceWienerShift
