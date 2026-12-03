module

public import PAM.IsonormalWickPairing
public import PAM.WienerDiagonalTensor
public import PAM.FinitePathIsonormal

/-!
# Actual exponential pairings with the completed multiple Wiener integrals

The conditional Gaussian word formula is applied to the original chronological
increments. Proved rectangle density then gives every positive-order tensor
pairing. No chaos decomposition of the exponential is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.WienerExponentialPairing

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The actual first-integral exponential has genuine L2 membership. -/
theorem memLp_exponential (h : OrderedWienerFirst.Domain G N) :
    MemLp (WienerWickExponential.exponential G N h) 2 μ := by
  rw [WienerWickExponential.exponential, GaussianWickExponential.hilbert_eq_scalar]
  exact GaussianWickSeries.memLp_scalar (WienerWickExponential.hasLaw_integral G N h) 1

/-- The literal isonormal exponential as its actual L2 class. -/
def value (h : OrderedWienerFirst.Domain G N) : Lp ℝ 2 μ :=
  (memLp_exponential G N h).toLp (WienerWickExponential.exponential G N h)

/-- The existing actual first-integral exponential is its a.e. representative. -/
theorem value_ae (h : OrderedWienerFirst.Domain G N) :
    value G N h =ᵐ[μ] WienerWickExponential.exponential G N h :=
  (memLp_exponential G N h).coeFn_toLp

/-- Its exact L2 norm retains the original deterministic covariance norm. -/
theorem norm_value_sq (h : OrderedWienerFirst.Domain G N) :
    ‖value G N h‖ ^ 2 = Real.exp (‖h‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (∫ ω, (WienerWickExponential.exponential G N h ω) ^ 2 ∂μ) =
      Real.exp (‖h‖ ^ 2) := by
    have ht := WienerWickExponential.integral_exponential_rpow G N h 2
    simp only [Real.rpow_two] at ht
    convert ht using 1
    congr 1
    ring
  rw [← he]
  apply integral_congr_ae
  filter_upwards [value_ae G N h] with ω hω
  simp only [hω, Real.inner_apply, pow_two]

omit [μ.IsComplete] G in
/-- The recursive chronological word is its literal finite increment product. -/
theorem word_eq_prod (a b : ℕ → ℝ≥0) (y : ℕ → V) (n : ℕ) (ω : Ω) :
    OrderedWienerRectangles.word N a b y n ω =
      ∏ i : Fin n, GaussianGridLaw.increment N (a i) (b i) (y i) ω := by
  induction n with
  | zero => simp [OrderedWienerRectangles.word]
  | succ n ih =>
    simp [OrderedWienerRectangles.word, ih, Fin.prod_univ_castSucc,
      GaussianGridLaw.increment]

/-- The exponential's pairing with each actual chronological rectangle is computed exactly. -/
theorem inner_rectangle (h : OrderedWienerFirst.Domain G N) (n : ℕ) (hn : 0 < n)
    (r : OrderedWienerCompletion.Rectangle V) :
    inner ℝ (value G N h) (OrderedWienerFull.integral G N n
      ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩) =
        ∏ i : Fin n, inner ℝ h (OrderedWienerFirst.cutoff G N
          (r.left i) (r.right i) (r.site i)) := by
  let k : Fin n → OrderedWienerFirst.Domain G N :=
    fun i ↦ OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i)
  have hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _
        (r.separated i j h) _ _
    · rw [real_inner_comm]
      exact OrderedWienerFirst.inner_cutoff_of_separated G N _ _ _ _
        (r.separated j i h) _ _
  rw [L2.inner_def]
  have he : (fun ω ↦ inner ℝ (value G N h ω) (OrderedWienerFull.integral G N n
      ⟨OrderedWienerIntegral.rectangle G N n r, OrderedWienerTensor.sym_mem _ _⟩ ω)) =ᵐ[μ]
        (fun ω ↦ GaussianWickExponential.hilbert (OrderedWienerFirst.integral G N) h ω *
          ∏ i, OrderedWienerFirst.integral G N (k i) ω) := by
    filter_upwards [value_ae G N h,
      OrderedWienerCompatibility.integral_rectangle_ae_eq G N n hn r,
      ae_all_iff.mpr (fun i : Fin n ↦ FinitePathIsonormal.integral_cutoff_ae G N
        (r.left i) (r.right i) (r.ordered i) (r.site i))] with ω hv hr hkω
    rw [hv, hr, word_eq_prod N r.left r.right r.site n ω]
    simp only [WienerWickExponential.exponential, Real.inner_apply]
    have hp : (∏ i : Fin n, GaussianGridLaw.increment N (r.left i) (r.right i) (r.site i) ω) =
        ∏ i : Fin n, OrderedWienerFirst.integral G N (k i) ω :=
      Finset.prod_congr rfl (fun i _ ↦ (hkω i).symm)
    rw [hp]
  rw [integral_congr_ae he]
  exact IsonormalWickPairing.integral_word (OrderedWienerFirst.integral G N)
    (WienerWickExponential.hasLaw_integral G N)
    (OrderedWienerFirst.isGaussianProcess_integral G N) h k hk

set_option maxHeartbeats 800000 in
/-- Rectangle density extends the computed pairing to every positive-order symmetric tensor. -/
theorem inner_integral_positive (h : OrderedWienerFirst.Domain G N) (n : ℕ) (hn : 0 < n)
    (k : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    inner ℝ (value G N h) (OrderedWienerFull.integral G N n k) =
      inner ℝ (WienerDiagonalTensor.diagonal (OrderedWienerFirst.Domain G N) n h) k := by
  have he := OrderedWienerCompatibility.ext_rectangle G N n hn
    ((innerSL ℝ (value G N h)).comp (OrderedWienerFull.integral G N n))
    (innerSL ℝ (WienerDiagonalTensor.diagonal (OrderedWienerFirst.Domain G N) n h)) (by
      intro r
      change inner ℝ _ (OrderedWienerFull.integral G N n _) = _
      rw [inner_rectangle G N h n hn r]
      exact (WienerDiagonalTensor.inner_symmetricPure (OrderedWienerFirst.Domain G N)
        n h (fun i ↦ OrderedWienerFirst.cutoff G N (r.left i) (r.right i) (r.site i))).symm)
  exact congrArg (fun F ↦ F k) he

/-- All-order pure-tensor pairings include the original scalar zeroth term. -/
theorem inner_integral_diagonal (h : OrderedWienerFirst.Domain G N) (n : ℕ) :
    inner ℝ (value G N h) (OrderedWienerFull.integral G N n
      (WienerDiagonalTensor.diagonal (OrderedWienerFirst.Domain G N) n h)) =
        (‖h‖ ^ 2) ^ n := by
  cases n with
  | zero =>
    rw [WienerDiagonalTensor.diagonal_zero, OrderedWienerFull.integral_scalarKernel,
      L2.inner_def, pow_zero]
    calc
      _ = ∫ ω, WienerWickExponential.exponential G N h ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [value_ae G N h, OrderedWienerFull.constant_ae_eq N 1] with ω hh hc
        simp [hh, hc]
      _ = 1 := WienerWickExponential.integral_exponential G N h
  | succ n =>
    rw [inner_integral_positive G N h (n + 1) (Nat.succ_pos n),
      real_inner_self_eq_norm_sq, WienerDiagonalTensor.norm_diagonal_sq]

end PAM.WienerExponentialPairing
