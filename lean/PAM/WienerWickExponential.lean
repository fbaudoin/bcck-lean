module

public import PAM.GaussianWickExponential
public import PAM.OrderedWienerIsonormal

/-!
# Compensated exponentials of the actually constructed first Wiener integral

The abstract Gaussian-law hypothesis is discharged by the proved full-domain
isonormal law. These are deterministic test-vector exponentials, not yet graph
walk path exponentials or a Feynman--Kac representation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
noncomputable section
namespace PAM.WienerWickExponential

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual first integral satisfies the abstract isonormal Gaussian-law interface. -/
theorem hasLaw_integral (h : OrderedWienerFirst.Domain G N) :
    HasLaw (OrderedWienerFirst.integral G N h : Ω → ℝ)
      (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ where
  aemeasurable := (Lp.aestronglyMeasurable _).aemeasurable
  map_eq := OrderedWienerFirst.map_integral_eq_gaussianReal G N h

/-- The compensated exponential of an actual deterministic first integral. -/
def exponential (h : OrderedWienerFirst.Domain G N) : Ω → ℝ :=
  GaussianWickExponential.hilbert (OrderedWienerFirst.integral G N) h

/-- The actual compensated exponential is genuinely integrable. -/
theorem integrable_exponential (h : OrderedWienerFirst.Domain G N) :
    Integrable (exponential G N h) μ :=
  GaussianWickExponential.integrable_hilbert _ (hasLaw_integral G N) h

/-- Its expectation is exactly one, including null deterministic covariance classes. -/
theorem integral_exponential (h : OrderedWienerFirst.Domain G N) :
    (∫ ω, exponential G N h ω ∂μ) = 1 :=
  GaussianWickExponential.integral_hilbert _ (hasLaw_integral G N) h

/-- Every real power is integrable on the original noise probability space. -/
theorem integrable_exponential_rpow (h : OrderedWienerFirst.Domain G N) (p : ℝ) :
    Integrable (fun ω ↦ exponential G N h ω ^ p) μ :=
  GaussianWickExponential.integrable_hilbert_rpow _ (hasLaw_integral G N) h p

/-- The original first integral's exact compensated real moments. -/
theorem integral_exponential_rpow (h : OrderedWienerFirst.Domain G N) (p : ℝ) :
    (∫ ω, exponential G N h ω ^ p ∂μ) = Real.exp (‖h‖ ^ 2 * p * (p - 1) / 2) :=
  GaussianWickExponential.integral_hilbert_rpow _ (hasLaw_integral G N) h p

/-- Signed two-factor covariance of the actual compensated exponentials. -/
theorem integral_exponential_mul (h k : OrderedWienerFirst.Domain G N) :
    (∫ ω, exponential G N h ω * exponential G N k ω ∂μ) = Real.exp (inner ℝ h k) :=
  GaussianWickExponential.integral_hilbert_mul _ (hasLaw_integral G N) h k

end PAM.WienerWickExponential
