module
public import BCCK.PotentialSpatialIntegral
public import BCCK.CovarianceTemporalPhysical
public import BCCK.CovarianceTemporalTests
public import BCCK.ScalarL2BochnerFubini
/-! # Bochner integration in the original full covariance tensor completion

Actual full joint tests retain their literal signed-potential realization.
Genuine absolute raw spatial integration proves the required potential Fubini,
so an integrable vector family integrates to the actual target test vector.
The physical map is used only as its proved isometric embedding; no onto scalar
realization or additional diagonal bound is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.CovarianceTemporalIntegral
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) [SFinite ν] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "hFK" => FiniteFactorKernel.measurable_kernel hK
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "L" => CovarianceTemporalPhysical.physical μ hK S hS hadmS hcover
local notation "Q" => (fun n : ℕ ↦ (Fin n → ℝ) × (Fin n → X))

/-- The original full-test tensor realizes its literal product signed potential. -/
theorem physical_vector_ae (n : ℕ) (f : CovarianceTemporalTests.TestSpace μ hK n) :
    L n (V n f) =ᵐ[(TM n).prod (PX n)]
      AdmissibleJointFields.physical (PX n) (K := FiniteFactorKernel.kernel (K := K) n) f := by
  rw [show L n (V n f) = _ from CovarianceTemporalPhysical.physical_ofEnergy
    μ hK S hS hadmS hcover n f f.property.1 f.property.2]
  exact (AdmissibleJointFields.memLp_physical (TM n) (PX n) (hFK n)
    f.property.1 f.property.2).coeFn_toLp

/-- Actual raw signed/absolute integration and Bochner integrability identify
the tensor integral. -/
theorem integral_vector (n : ℕ) (f : A → CovarianceTemporalTests.TestSpace μ hK n)
    (g : CovarianceTemporalTests.TestSpace μ hK n)
    (hf : Measurable (fun q : A × Q n ↦ (f q.1 : Q n → ℝ) q.2))
    (hV : Integrable (fun a ↦ V n (f a)) ν)
    (hrow : ∀ t u, Integrable (fun a ↦ (f a : Q n → ℝ) (t,u)) ν)
    (habs : ∀ t u, (∫ a, |(f a : Q n → ℝ) (t,u)| ∂ν) = |(g : Q n → ℝ) (t,u)|)
    (hsigned : ∀ t u, (∫ a, (f a : Q n → ℝ) (t,u) ∂ν) = (g : Q n → ℝ) (t,u)) :
    (∫ a, V n (f a) ∂ν) = V n g := by
  let F := fun q : A × Q n ↦ (f q.1 : Q n → ℝ) q.2
  let G := PotentialSpatialIntegral.jointPotential (PX n)
    (K := FiniteFactorKernel.kernel (K := K) n) F
  have hm : Measurable G := PotentialSpatialIntegral.measurable_jointPotential (PX n) (hFK n) hf
  have hGa := JointCovarianceEnergy.admissible_ae (PX n) (hFK n) (TM n)
    g.property.1 g.property.2
  have hj := PotentialSpatialIntegral.joint_integral ν (PX n) (hFK n) (TM n)
    hf g.property.1 hGa hrow habs hsigned
  have hrep : ∀ᵐ a ∂ν, L n (V n (f a)) =ᵐ[(TM n).prod (PX n)] fun q ↦ G (a,q) :=
    Filter.Eventually.of_forall (fun a ↦ physical_vector_ae μ hK S hS hadmS hcover n (f a))
  have hg : L n (V n g) =ᵐ[(TM n).prod (PX n)] fun q ↦ ∫ a, G (a,q) ∂ν := by
    filter_upwards [physical_vector_ae μ hK S hS hadmS hcover n g,hj] with q hq hjq
    exact hq.trans hjq.2.symm
  apply (L n).injective
  calc
    _ = ∫ a, L n (V n (f a)) ∂ν := ((L n).integral_comp_comm (fun a ↦ V n (f a))).symm
    _ = _ := ScalarL2BochnerFubini.integral_eq_of_ae_representatives ν ((TM n).prod (PX n))
      (fun a ↦ L n (V n (f a))) G (L n (V n g))
      ((L n).toContinuousLinearMap.integrable_comp hV) hm hrep
      (hj.mono (fun _ h ↦ h.1)) hg
end BCCK.CovarianceTemporalIntegral
