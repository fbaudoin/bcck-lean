module
public import BCCK.GivenWhiteScalarIntegral
public import BCCK.WhiteHeatConvolution

/-! # Additive white heat convolution for the original given noise

The literal terminal heat kernel has genuine local scalar product L² under the
white condition r<1. Its deterministic scalar sections are adapted to every
original past. The finite scalar adapter constructs the actual Ito convolution
on the unchanged given probability space; no Hilbert predictability is input.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenWhiteHeatConvolution
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The literal deterministic original terminal kernel, with its singular endpoint removed. -/
def scalar (T : ℝ≥0) (x : X) (q : (ℝ × Ω) × X) : ℝ :=
  AdditiveHeatConvolution.kernel p T x (q.1.1, q.2)

include hp in
omit μ [SigmaFinite μ] [P.IsComplete] in
/-- Joint scalar measurability is derived from the original jointly measurable heat kernel. -/
theorem measurable_scalar (T : ℝ≥0) (x : X) : Measurable (scalar p (Ω := Ω) T x) :=
  (AdditiveHeatConvolution.measurable_kernel p hp T x).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

include hp hsym hCK hu hr hC D in
omit [P.IsComplete] in
/-- Genuine local original scalar product L², including the null horizon T=0. -/
theorem memLp_scalar (T : ℝ≥0) (x : X) : MemLp (scalar p (Ω := Ω) T x) 2
    (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  by_cases hT : 0 < (T : ℝ)
  · have hlocal : MemLp (AdditiveHeatConvolution.kernel p T x) 2
        ((GivenWhiteScalarIntegral.timeMeasure T).prod μ) :=
      (WhiteHeatConvolution.memLp_kernel μ p hp hsym hCK r C hu hr hC T hT x).mono_measure
      (Measure.prod_mono
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)
    exact hlocal.comp_measurePreserving
      ((measurePreserving_fst (μ := GivenWhiteScalarIntegral.timeMeasure T) (ν := P)).prod
        (MeasurePreserving.id μ))
  · have hzero : T = 0 := by
      apply NNReal.coe_injective
      exact le_antisymm (le_of_not_gt hT) T.coe_nonneg
    subst T
    simp only [GivenWhiteScalarIntegral.timeMeasure, NNReal.coe_zero, Ioc_self,
      Measure.restrict_empty, Measure.zero_prod, memLp_measure_zero]

omit [SigmaFinite μ] hp hsym hCK hu hr hC in
/-- Deterministic scalar sections are adapted to the original all-test past at every local time. -/
theorem adapted_scalar (T : ℝ≥0) (x : X) :
    ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal]
        (fun ω ↦ scalar p T x ((s, ω), y)) P :=
  Eventually.of_forall (fun _ ↦ Eventually.of_forall
    (fun _ ↦ by simpa only [scalar] using
      (stronglyMeasurable_const.aestronglyMeasurable :
        AEStronglyMeasurable[D.filtration _] (fun _ : Ω ↦ _) P)))

/-- Actual continuous Ito process for a fixed terminal kernel on the SAME original Ω/P. -/
def process (T : ℝ≥0) (x : X) : ℝ≥0 → Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis T (scalar p T x)
    (memLp_scalar μ p hp hsym hCK r C hu hr hC D T x)
    (measurable_scalar p hp T x) (adapted_scalar μ p D T x)

/-- Every selected path of the fixed-terminal integral is continuous. -/
theorem continuous_process (T : ℝ≥0) (x : X) (ω : Ω) :
    Continuous (fun t ↦ process μ p hp hsym hCK r C hu hr hC D basis T x t ω) :=
  GivenWhiteScalarIntegral.continuous_process μ D basis _ _ _ _ _ ω

/-- The fixed-terminal integral is a martingale in the original completed natural past. -/
theorem martingale_process (T : ℝ≥0) (x : X) :
    Martingale (process μ p hp hsym hCK r C hu hr hC D basis T x) D.filtration P :=
  GivenWhiteScalarIntegral.martingale_process μ D basis _ _ _ _ _

/-- Actual terminal additive white convolution, retaining the original noise and law. -/
def value (T : ℝ≥0) (x : X) : Ω → ℝ :=
  process μ p hp hsym hCK r C hu hr hC D basis T x T

/-- At the null terminal horizon the genuine original integral is zero almost surely. -/
theorem value_zero_ae (x : X) :
    value μ p hp hsym hCK r C hu hr hC D basis 0 x =ᵐ[P] (fun _ ↦ 0) := by
  change PAM.ContinuousIntegralVersion.process _ _ _ 0 =ᵐ[P] _
  refine (PAM.ContinuousIntegralVersion.process_ae_eq _ _ _ 0).trans ?_
  rw [PAM.HorizonStochasticIntegral.atTime_zero]
  exact Lp.coeFn_zero ℝ 2 P

/-- The actual convolution is measurable in its original terminal completed past. -/
theorem measurable_value (T : ℝ≥0) (x : X) :
    Measurable[D.filtration T] (value μ p hp hsym hCK r C hu hr hC D basis T x) :=
  ((martingale_process μ p hp hsym hCK r C hu hr hC D basis T x).1 T).measurable

/-- Exact original white spatial-square energy at every positive terminal time. -/
theorem value_energy (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC D basis T x ω ^ 2 ∂P) =
      ∫ s in Ioc (0 : ℝ) T, ∫ y, AdditiveHeatConvolution.kernel p T x (s, y) ^ 2 ∂μ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := GivenWhiteScalarIntegral.process_energy μ D basis T (scalar p T x)
    (memLp_scalar μ p hp hsym hCK r C hu hr hC D T x)
    (measurable_scalar p hp T x) (adapted_scalar μ p D T x) T le_rfl
  refine he.trans ?_
  have hi : Integrable (fun s ↦ ∫ y, AdditiveHeatConvolution.kernel p T x (s, y) ^ 2 ∂μ)
      (GivenWhiteScalarIntegral.timeMeasure T) :=
    (WhiteHeatConvolution.integrable_section_sq μ p hp hsym hCK r C hu hr hC T hT x).mono_measure
    (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hic := hi.comp_fst P
  simp only [scalar]
  rw [integral_prod _ hic]
  simp only [ integral_const, probReal_univ, smul_eq_mul, one_mul]
  rfl

/-- Exact fixed white-endpoint constant before all terminal times and spatial points. -/
theorem value_energy_le (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC D basis T x ω ^ 2 ∂P) ≤
      (C * 2 ^ (-r)) * (T : ℝ) ^ (1-r) / (1-r) := by
  rw [value_energy μ p hp hsym hCK r C hu hr hC D basis T hT x]
  apply le_trans ?_ (WhiteHeatConvolution.integral_energy_le μ p hp hsym hCK r C hu hr hC T hT x)
  exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    (Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))
    (WhiteHeatConvolution.integrable_section_sq μ p hp hsym hCK r C hu hr hC T hT x)

end BCCK.GivenWhiteHeatConvolution
