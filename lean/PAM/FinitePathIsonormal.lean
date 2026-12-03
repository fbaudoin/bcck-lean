module

public import PAM.FinitePathIntegral
public import PAM.WienerWickExponential

/-!
# The actual finite path integral in the deterministic isonormal domain

The deterministic vector is the literal sum of physical coordinate interval
kernels. Its first integral agrees with the preserved continuous-noise sum.
The signed pairing and diagonal norm are derived from that agreement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.FinitePathIsonormal

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The finite path's actual deterministic physical time/spatial kernel. -/
def kernel (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) : OrderedWienerFirst.Domain G N :=
  ∑ i ∈ Finset.range n, OrderedWienerFirst.cutoff G N (a i) (b i) (y i)

/-- A physical interval kernel integrates to the original noise increment a.e. -/
theorem integral_cutoff_ae (a b : ℝ≥0) (hab : a ≤ b) (y : V) :
    (OrderedWienerFirst.integral G N (OrderedWienerFirst.cutoff G N a b y) : Ω → ℝ)
      =ᵐ[μ] GaussianGridLaw.increment N a b y := by
  rw [OrderedWienerFirst.integral_cutoff G N a b hab y]
  filter_upwards [Lp.coeFn_sub (CoordinateNoiseIntegral.noiseLp N b y)
    (CoordinateNoiseIntegral.noiseLp N a y), CoordinateNoiseIntegral.noiseLp_ae_eq N b y,
    CoordinateNoiseIntegral.noiseLp_ae_eq N a y] with ω hs hb ha
  simpa only [Pi.sub_apply, GaussianGridLaw.increment, hb, ha] using hs

/-- The first integral of the constructed vector is the original finite increment sum. -/
theorem integral_kernel_ae_raw (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) :
    (OrderedWienerFirst.integral G N (kernel G N a b y n) : Ω → ℝ)
      =ᵐ[μ] FinitePathIntegral.raw N a b y n := by
  unfold kernel FinitePathIntegral.raw
  rw [map_sum]
  have he := eventuallyEq_sum (s := Finset.range n)
    (fun i _ ↦ integral_cutoff_ae G N (a i) (b i) (hab i) (y i))
  filter_upwards [(Lp.coeFn_finsetSum _ _).trans he] with ω hω
  simpa only [Finset.sum_apply] using hω

/-- Agreement with the actual continuous site versions, for each fixed finite path. -/
theorem integral_kernel_ae_value (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) :
    (OrderedWienerFirst.integral G N (kernel G N a b y n) : Ω → ℝ)
      =ᵐ[μ] FinitePathIntegral.value N a b y n :=
  (integral_kernel_ae_raw G N a b y n hab).trans
    (FinitePathIntegral.value_ae_eq_raw N a b y n).symm

/-- The signed deterministic pairing is the actual two-path noise covariance. -/
theorem inner_kernel (a b c d : ℕ → ℝ≥0) (y z : ℕ → V) (n m : ℕ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i) :
    inner ℝ (kernel G N a b y n) (kernel G N c d z m) =
      cov[FinitePathIntegral.value N a b y n, FinitePathIntegral.value N c d z m; μ] := by
  rw [← OrderedWienerFirst.inner_integral G N, L2.inner_def]
  unfold covariance
  rw [FinitePathIntegral.integral_value, FinitePathIntegral.integral_value]
  apply integral_congr_ae
  filter_upwards [integral_kernel_ae_value G N a b y n hab,
    integral_kernel_ae_value G N c d z m hcd] with ω hy hz
  simp only [hy, hz, RCLike.inner_apply, conj_trivial, sub_zero]
  ring

/-- Disjoint reverse-chronological intervals have exactly the original compensator norm. -/
theorem norm_kernel_sq (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b j ≤ a i) :
    ‖kernel G N a b y n‖ ^ 2 = FinitePathIntegral.energy N a b y n := by
  rw [← real_inner_self_eq_norm_sq, inner_kernel G N a b a b y y n n hab hab]
  rw [covariance_self (FinitePathIntegral.gaussian_value N a b y n).aemeasurable,
    variance_congr (FinitePathIntegral.value_ae_eq_raw N a b y n)]
  exact FinitePathIntegral.variance_raw N a b y n hab hsep

end PAM.FinitePathIsonormal
