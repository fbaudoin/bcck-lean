module

public import PAM.PicardLiteralChaos

/-!
# Exact intensity scaling of the actual literal heat tensors

Scaling is proved first for the original heat-chain coefficients, then through
their genuine time L² classes, unconditional spatial sums, deterministic tensor
transport and normalized symmetrization. No stochastic rescaling identity or
convergence is assumed. All orders include the scalar order zero.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.PicardLiteralIntensity

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Multiplying the intensity scales the literal physical heat chain by its order. -/
theorem physicalAmplitude_mul (a β : ℝ) (f : G.Bounded) (n : ℕ)
    (s : Fin n → ℝ≥0) (y : Fin n → V) (t : ℝ≥0) (x : V) :
    PicardLiteralKernel.physicalAmplitude G (a * β) f n s y t x =
      a ^ n * PicardLiteralKernel.physicalAmplitude G β f n s y t x := by
  induction n generalizing t x with
  | zero => simp [PicardLiteralKernel.physicalAmplitude]
  | succ n ih =>
    rw [PicardLiteralKernel.physicalAmplitude, PicardLiteralKernel.physicalAmplitude, ih,
      pow_succ]
    ring

/-- The same scaling holds in the original q coordinates with all masses retained. -/
theorem qAmplitude_mul (a β : ℝ) (f : G.Bounded) (n : ℕ)
    (s : Fin n → ℝ≥0) (y : Fin n → V) (t : ℝ≥0) (x : V) :
    PicardLiteralKernel.qAmplitude G (a * β) f n s y t x =
      a ^ n * PicardLiteralKernel.qAmplitude G β f n s y t x := by
  induction n generalizing t x with
  | zero => simp [PicardLiteralKernel.qAmplitude]
  | succ n ih =>
    rw [PicardLiteralKernel.qAmplitude, PicardLiteralKernel.qAmplitude, ih, pow_succ]
    ring

/-- Chronological support is independent of the noise intensity. -/
theorem orderedPhysical_mul (a β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    PicardLiteralKernel.orderedPhysical G (a * β) f n t x y s =
      a ^ n * PicardLiteralKernel.orderedPhysical G β f n t x y s := by
  by_cases hs : s ∈ PicardLiteralKernel.simplex n t
  · simp only [PicardLiteralKernel.orderedPhysical, indicator_of_mem hs,
      physicalAmplitude_mul]
  · simp only [PicardLiteralKernel.orderedPhysical, indicator_of_notMem hs, mul_zero]

/-- Every original-coordinate spatial tensor scales before taking any limit. -/
theorem term_mul (a β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    PicardLiteralSpatial.term G N (a * β) f n t x y s =
      a ^ n • PicardLiteralSpatial.term G N β f n t x y s := by
  rw [PicardLiteralSpatial.term, PicardLiteralSpatial.term, orderedPhysical_mul, smul_smul]

/-- Scaling passes to the actual finite-product time L² equivalence classes. -/
theorem coordinateKernel_mul (a β : ℝ) (f : G.Bounded) (n : ℕ)
    (t : ℝ≥0) (x : V) (y : Fin n → V) :
    PicardLiteralLp.coordinateKernel G N (a * β) f n t x y =
      a ^ n • PicardLiteralLp.coordinateKernel G N β f n t x y := by
  apply Lp.ext
  filter_upwards [PicardLiteralLp.coordinateKernel_ae_eq G N (a * β) f n t x y,
    PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y,
    Lp.coeFn_smul (a ^ n) (PicardLiteralLp.coordinateKernel G N β f n t x y)] with s hs ht hu
  rw [hs, hu]
  change PicardLiteralSpatial.term G N (a * β) f n t x y s =
    a ^ n • PicardLiteralLp.coordinateKernel G N β f n t x y s
  rw [ht, term_mul]

/-- Scaling commutes with the genuinely convergent original spatial series. -/
theorem kernel_mul (a β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    PicardLiteralSum.kernel G N (a * β) f n t x =
      a ^ n • PicardLiteralSum.kernel G N β f n t x := by
  have hs := PicardLiteralSum.hasSum_coordinateKernel G N β
    (Covariance.diagonalBound N.covariance).toReal Covariance.toReal_diagonalBound_nonneg
    (Covariance.diag_le_toReal_diagonalBound hfin) f n t x
  simpa only [PicardLiteralSum.kernel, coordinateKernel_mul] using
    (hs.const_smul (a ^ n)).tsum_eq

/-- The deterministic tensor-time equivalence preserves intensity scaling. -/
theorem ordered_mul (a β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    PicardLiteralTensor.ordered G N (a * β) f n t x =
      a ^ n • PicardLiteralTensor.ordered G N β f n t x := by
  simp only [PicardLiteralTensor.ordered, kernel_mul G N a β f hfin]
  exact (TensorTimePower.equivalence (PicardLiteralSpatial.Spatial G N) n).symm.map_smul _ _

/-- The original single inverse-factorial symmetric average also preserves scaling. -/
theorem symmetric_mul (a β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    PicardLiteralTensor.symmetric G N (a * β) f n t x =
      a ^ n • PicardLiteralTensor.symmetric G N β f n t x := by
  apply Subtype.ext
  simp only [PicardLiteralTensor.symmetric, ordered_mul G N a β f hfin, map_smul,
    Submodule.coe_smul_of_tower]

variable [μ.IsComplete]

/-- Exact scaling of the independently constructed all-order Wiener integrals. -/
theorem integral_mul (a β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    OrderedWienerFull.integral G N n (PicardLiteralTensor.symmetric G N (a * β) f n t x) =
      a ^ n • OrderedWienerFull.integral G N n
        (PicardLiteralTensor.symmetric G N β f n t x) := by
  rw [symmetric_mul G N a β f hfin, map_smul]

/-- Scaling of the actual Picard terms follows from the proved literal identification. -/
theorem picard_section_mul (a β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    (PicardConstruction.term G N (a * β) (Covariance.diagonalBound N.covariance).toReal
      Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
        f n).sectionLp t x =
      a ^ n • (PicardConstruction.term G N β (Covariance.diagonalBound N.covariance).toReal
        Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
          f n).sectionLp t x := by
  rw [← PicardLiteralChaos.integral_eq_term G N (a * β) f hfin,
    ← PicardLiteralChaos.integral_eq_term G N β f hfin, integral_mul G N a β f hfin]

end PAM.PicardLiteralIntensity
