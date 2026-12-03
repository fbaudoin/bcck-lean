module
public import BCCK.GaussianDivergence
public import BCCK.WienerGradientEnergy

/-! # The actual divergence of a deterministic original temporal Hilbert vector

The adjoint domain/value follows from the proved finite original polynomial
test criterion and the actual first-order gradient covariance. Its output is
the original given W on unchanged Ω/P, not only a matching Gaussian law.
-/

@[expose] public section
open MeasureTheory
open scoped DirectSum
noncomputable section
namespace BCCK.DeterministicDivergence
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "first" => PAM.OrderedWienerCompatibility.firstTensor T

/-- The actual constant Hilbert-vector L² class, derived from the first original gradient. -/
def constantVector (h : T) : Lp T 2 P := gradeGradient D basis 1 (first h)

/-- Its genuine representative is the original deterministic vector at almost every sample. -/
theorem constantVector_ae (h : T) : constantVector D basis h =ᵐ[P] (fun _ ↦ h) :=
  WienerChaosGradient.component_first_ae D basis h

/-- The original first noise class in the original all-W scalar L² subspace. -/
def noiseClass (h : T) : NoiseL2 D := gradeIntegral D basis 1 (first h)

/-- The actual constant vector satisfies the original finite Gaussian integration-by-parts tests. -/
theorem finite_duality (h : T) (a : Coefficients H) :
    inner ℝ (noiseClass D basis h) (integral D basis a) =
      inner ℝ (constantVector D basis h) (gradient D basis a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero, inner_zero_right]
  | of n f =>
    change inner ℝ (noiseClass D basis h) (integral D basis
      (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n f)) =
        inner ℝ (constantVector D basis h) (gradient D basis
          (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n f))
    rw [integral_lof, gradient, DirectSum.toModule_lof]
    by_cases hn : n = 1
    · subst n
      change inner ℝ (HilbertWienerTransport.integral D basis 1 (first h))
        (HilbertWienerTransport.integral D basis 1 f) =
          inner ℝ (WienerChaosGradient.component D basis 0 (first h))
            (WienerChaosGradient.component D basis 0 f)
      rw [HilbertWienerTransport.inner_integral, WienerGradientEnergy.inner_component_zero]
      norm_num
    · change inner ℝ (HilbertWienerTransport.integral D basis 1 (first h))
        (HilbertWienerTransport.integral D basis n f) =
          inner ℝ (gradeGradient D basis 1 (first h)) (gradeGradient D basis n f)
      rw [HilbertWienerTransport.inner_integral_of_ne D basis 1 n (Ne.symm hn),
        FiniteWienerClosability.inner_grade_of_ne D basis 1 n (Ne.symm hn)]
  | add a b ha hb =>
    simpa only [map_add, inner_add_right] using congrArg₂ (· + ·) ha hb

/-- Deterministic vectors genuinely belong to the actual divergence domain, with original noise value. -/
theorem divergence_constant (h : T) :
    ∃ hu : constantVector D basis h ∈ (GaussianDivergence.divergence D basis).domain,
      GaussianDivergence.divergence D basis ⟨constantVector D basis h, hu⟩ = noiseClass D basis h :=
  GaussianDivergence.divergence_of_finite D basis _ _ (finite_duality D basis h)

/-- The original noise class retains the ORIGINAL raw W observable almost surely. -/
theorem noiseClass_ae (h : T) : noiseClass D basis h =ᵐ[P] D.W h :=
  HilbertWienerTransport.integral_firstTensor_ae D basis h

end BCCK.DeterministicDivergence
