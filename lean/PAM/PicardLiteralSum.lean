module

public import PAM.PicardLiteralBounds
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Unconditional deterministic spatial sums of literal heat kernels

The full kernel is an actual L² sum over finite vertex tuples. A fixed Markov
weight is a summable norm majorant, so neither a vertex enumeration nor a
spatial separability premise is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralSum

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Bounded covariance diagonal bounds each original coordinate tensor in its
unchanged Hilbert norm. -/
theorem norm_atom_le (L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (n : ℕ) (y : Fin n → V) :
    ‖PicardLiteralSpatial.atom G N n y‖ ≤ Real.sqrt L ^ n := by
  unfold PicardLiteralSpatial.atom OrderedWienerTensor.pureHilbert
  rw [UniformSpace.Completion.norm_coe, OrderedWienerTensor.norm_pure]
  calc
    _ ≤ ∏ _i : Fin n, Real.sqrt L := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [CoordinateNoiseIntegral.norm_vector_sq, Real.sq_sqrt hL]
      exact hd _
    _ = _ := by simp

/-- A static nonnegative coefficient controlling every physical coordinate
term on a bounded time horizon. This is a convergence majorant, not a sharp
chaos estimate. -/
def coefficient (β L : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) : ℝ :=
  |β| ^ n * ‖f‖ * Real.exp ((n : ℝ) * t) * Real.sqrt L ^ n

/-- The deterministic convergence coefficient is nonnegative for all real L. -/
theorem coefficient_nonneg (β L : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) :
    0 ≤ coefficient G β L f n t := by
  unfold coefficient
  positivity

/-- Actual pointwise spatial tensor norms have a static summable Markov majorant. -/
theorem norm_term_le (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) (y : Fin n → V)
    (s : Fin n → ℝ≥0) :
    ‖PicardLiteralSpatial.term G N β f n t x y s‖ ≤
      coefficient G β L f n t * PicardLiteralBounds.weight G t n y x := by
  classical
  by_cases hs : s ∈ PicardLiteralKernel.simplex n t
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      Set.indicator_of_mem hs, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (|β| ^ n * ‖f‖ * Real.exp ((n : ℝ) * t) * PicardLiteralBounds.weight G t n y x) *
          Real.sqrt L ^ n := by
        apply mul_le_mul
        · exact PicardLiteralBounds.abs_physicalAmplitude_le G β f t n s y t le_rfl x hs
        · exact norm_atom_le G N L hL hd n y
        · exact norm_nonneg _
        · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))
            (Real.exp_pos _).le) (PicardLiteralBounds.weight_nonneg G t n y x)
      _ = _ := by unfold coefficient; ring
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      Set.indicator_of_notMem hs, zero_smul, norm_zero]
    exact mul_nonneg (coefficient_nonneg G β L f n t)
      (PicardLiteralBounds.weight_nonneg G t n y x)

/-- Unit indicator on the original finite-product time cube. -/
def cubeIndicator (n : ℕ) (t : ℝ≥0) : Lp ℝ 2 (PicardLiteralLp.timeMeasure n) :=
  indicatorConstLp 2 (MeasurableSet.pi (Set.to_countable Set.univ)
    (fun _ _ ↦ measurableSet_Ioc)) (PicardLiteralLp.measure_cube_ne_top n t) 1

/-- The cube indicator retains its literal time support. -/
theorem cubeIndicator_ae_eq (n : ℕ) (t : ℝ≥0) :
    cubeIndicator n t =ᵐ[PicardLiteralLp.timeMeasure n]
      (PicardLiteralLp.cube n t).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn

/-- Genuine L² norms of the original-coordinate kernels have the same static
summable spatial majorant. -/
theorem norm_coordinateKernel_le (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) (y : Fin n → V) :
    ‖PicardLiteralLp.coordinateKernel G N β f n t x y‖ ≤
      (coefficient G β L f n t * PicardLiteralBounds.weight G t n y x) * ‖cubeIndicator n t‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y,
    cubeIndicator_ae_eq n t] with s hs hc
  rw [hs, hc]
  by_cases hsimplex : s ∈ PicardLiteralKernel.simplex n t
  · rw [Set.indicator_of_mem (PicardLiteralLp.simplex_subset_cube n t hsimplex), norm_one, mul_one]
    exact norm_term_le G N β L hL hd f n t x y s
  · rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical,
      Set.indicator_of_notMem hsimplex, zero_smul, norm_zero]
    exact mul_nonneg (mul_nonneg (coefficient_nonneg G β L f n t)
      (PicardLiteralBounds.weight_nonneg G t n y x)) (norm_nonneg _)

/-- The full literal spatial kernel series is unconditionally norm summable in
actual deterministic finite-product time L². -/
theorem summable_norm_coordinateKernel (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    Summable (fun y : Fin n → V ↦ ‖PicardLiteralLp.coordinateKernel G N β f n t x y‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun y ↦ norm_coordinateKernel_le G N β L hL hd f n t x y)
  convert (PicardLiteralBounds.summable_weight G t n x).1.mul_left
    (coefficient G β L f n t * ‖cubeIndicator n t‖) using 1
  funext y
  ring

/-- The literal ordered physical heat kernel as a genuine deterministic L² sum.
No stochastic integral or Picard random variable occurs in its definition. -/
def kernel (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    Lp (OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n) 2
      (PicardLiteralLp.timeMeasure n) :=
  ∑' y : Fin n → V, PicardLiteralLp.coordinateKernel G N β f n t x y

/-- Actual unconditional spatial convergence of the literal ordered kernel. -/
theorem hasSum_coordinateKernel (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    HasSum (fun y : Fin n → V ↦ PicardLiteralLp.coordinateKernel G N β f n t x y)
      (kernel G N β f n t x) :=
  (summable_norm_coordinateKernel G N β L hL hd f n t x).of_norm.hasSum

/-- The literal pointwise spatial-tensor heat kernel, independent of any
stochastic integral or representative of a Picard random variable. -/
def value (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V)
    (s : Fin n → ℝ≥0) : OrderedWienerTensor.HilbertPower (PicardLiteralSpatial.Spatial G N) n :=
  ∑' y : Fin n → V, PicardLiteralSpatial.term G N β f n t x y s

/-- The pointwise spatial series is genuinely absolutely convergent at every
time tuple; the same static weight handles arbitrary vertex types. -/
theorem summable_norm_term (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) :
    Summable (fun y : Fin n → V ↦ ‖PicardLiteralSpatial.term G N β f n t x y s‖) := by
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun y ↦ norm_term_le G N β L hL hd f n t x y s)
    ((PicardLiteralBounds.summable_weight G t n x).1.mul_left _)

/-- The completed literal kernel retains its actual pointwise heat-chain sum.
Only the countable support of one proved summable scalar majorant is used;
there is no global countability hypothesis on V. -/
theorem kernel_ae_eq_value (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    kernel G N β f n t x =ᵐ[PicardLiteralLp.timeMeasure n] value G N β f n t x := by
  let S := Function.support (fun y : Fin n → V ↦ PicardLiteralBounds.weight G t n y x)
  have hS : S.Countable := (PicardLiteralBounds.summable_weight G t n x).1.countable_support
  have : Countable S := hS.to_subtype
  have hzero (y : Fin n → V) (hy : y ∉ S) : PicardLiteralBounds.weight G t n y x = 0 :=
    not_ne_iff.mp hy
  have hsupport : Function.support (fun y : Fin n → V ↦
      PicardLiteralLp.coordinateKernel G N β f n t x y) ⊆ S := by
    intro y hy
    by_contra hn
    apply hy
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hzero y hn, mul_zero, zero_mul] using
      norm_coordinateKernel_le G N β L hL hd f n t x y
  have hterms (s : Fin n → ℝ≥0) : Function.support (fun y : Fin n → V ↦
      PicardLiteralSpatial.term G N β f n t x y s) ⊆ S := by
    intro y hy
    by_contra hn
    apply hy
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hzero y hn, mul_zero] using norm_term_le G N β L hL hd f n t x y s
  have hsub := (summable_norm_coordinateKernel G N β L hL hd f n t x).subtype (fun y ↦ y ∈ S)
  have hfinite : (∑' y : S, ‖PicardLiteralLp.coordinateKernel G N β f n t x y‖ₑ) ≠ ∞ := by
    simpa only [Function.comp_apply, ofReal_norm] using hsub.tsum_ofReal_ne_top
  have hLp : (∑' y : S, PicardLiteralLp.coordinateKernel G N β f n t x y) =
      kernel G N β f n t x := tsum_subtype_eq_of_support_subset hsupport
  have hae := Lp.coeFn_tsum hfinite
  rw [hLp] at hae
  have hc : ∀ᵐ s ∂PicardLiteralLp.timeMeasure n, ∀ y : S,
      PicardLiteralLp.coordinateKernel G N β f n t x y s =
        PicardLiteralSpatial.term G N β f n t x y s :=
    (ae_all_iff).mpr (fun y ↦ PicardLiteralLp.coordinateKernel_ae_eq G N β f n t x y)
  filter_upwards [hae, hc] with s hs hc
  rw [hs]
  exact (tsum_congr hc).trans (tsum_subtype_eq_of_support_subset (hterms s))

/-- The literal pointwise original-mass spatial-tensor heat kernel itself is
in deterministic finite-product time L², not merely a named abstract class. -/
theorem memLp_value (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    MemLp (value G N β f n t x) 2 (PicardLiteralLp.timeMeasure n) :=
  (Lp.memLp (kernel G N β f n t x)).ae_eq (kernel_ae_eq_value G N β L hL hd f n t x)

/-- The pointwise tensor kernel is precisely the literal q-chain in the
original physical delta coordinates; every full mass cancellation is proved. -/
theorem value_eq_q_delta (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0)
    (x : V) (s : Fin n → ℝ≥0) :
    value G N β f n t x s = ∑' y : Fin n → V,
      PicardLiteralKernel.orderedQ G β f n t x y s • PicardLiteralSpatial.deltaAtom G N n y := by
  unfold value
  exact tsum_congr (fun y ↦ PicardLiteralSpatial.term_eq_q_deltaAtom G N β f n t x y s)

end PAM.PicardLiteralSum
