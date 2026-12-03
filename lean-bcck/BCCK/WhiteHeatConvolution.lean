module

public import BCCK.AdditiveHeatConvolution
public import BCCK.WhiteProductNoise
public import BCCK.HeatRows
public import BCCK.NestedL2Sections

/-! # Original white-noise heat convolution

The alpha-zero branch uses the literal original scalar product L² kernel and
its canonical nested equivalence. No positive-order covariance is substituted.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.WhiteHeatConvolution

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))

local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

local notation "k" => AdditiveHeatConvolution.kernel p

include hp hsym hCK
omit [SigmaFinite μ] in
/-- Every time section of the literal terminal kernel has a genuine spatial L² norm. -/
theorem memLp_section (T s : ℝ) (x : X) : MemLp (fun y ↦ k T x (s, y)) 2 μ := by
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · simpa only [AdditiveHeatConvolution.kernel, ite_eq_left hs] using
      HeatRows.memLp_row μ p hp hsym hCK (T - s) (sub_pos.mpr hs.2) x
  · simp only [AdditiveHeatConvolution.kernel, ite_eq_right hs]
    exact MemLp.zero

omit [SigmaFinite μ] in
/-- The original spatial square integral is the doubled-time diagonal before T. -/
theorem integral_section_sq (T s : ℝ) (x : X) :
    (∫ y, k T x (s, y) ^ 2 ∂μ) =
      (Ioo (0 : ℝ) T).indicator (fun s ↦ p (2 * (T - s)) x x) s := by
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · rw [indicator_of_mem hs]
    have he := HeatRows.norm_row_sq μ p hp hsym hCK (T - s) (sub_pos.mpr hs.2) x
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul] at he
    have hh : (∫ y, k T x (s, y) ^ 2 ∂μ) =
        ∫ y, (HeatRows.row μ p hp hsym hCK (T-s) (sub_pos.mpr hs.2) x y) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatRows.row_ae μ p hp hsym hCK (T-s) (sub_pos.mpr hs.2) x] with y hy
      simp only [AdditiveHeatConvolution.kernel, ite_eq_left hs, hy]
    rw [hh]
    simpa only [pow_two, two_mul] using he
  · simp only [AdditiveHeatConvolution.kernel, ite_eq_right hs, zero_pow (by norm_num : 2 ≠ 0),
      integral_zero, indicator_of_notMem hs]

include hp hu
/-- The actual spatial energy is time integrable at the source white endpoint r<1. -/
theorem integrable_section_sq (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun s ↦ ∫ y, k T x (s, y) ^ 2 ∂μ) TemporalNoise.timeMeasure := by
  let A := C * 2 ^ (-r)
  have hA : 0 ≤ A := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hi : IntegrableOn (fun s : ℝ ↦ A * (T-s) ^ (-r)) (Ioo 0 T) :=
    ((AdditiveHeatConvolution.terminal_power (-r) T (by linarith) hT).1.mono_set
      (fun _ (hs : _ ∈ Ioo (0 : ℝ) T) ↦ ⟨hs.1, hs.2.le⟩)).const_mul A
  have hmaj : Integrable ((Ioo (0 : ℝ) T).indicator (fun s ↦ A * (T-s) ^ (-r)))
      TemporalNoise.timeMeasure := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    change IntegrableOn _ _ (volume.restrict (Ioi (0 : ℝ)))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ hs ↦ hs.1)]
    exact hi
  apply hmaj.mono
  · exact ((AdditiveHeatConvolution.measurable_kernel p hp T x).pow_const 2).aestronglyMeasurable.integral_prod_right'
  · filter_upwards with s
    rw [integral_section_sq μ p hp hsym hCK T s x]
    by_cases hs : s ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      have hn : 0 ≤ p (2*(T-s)) x x := by
        have he := integral_section_sq μ p hp hsym hCK T s x
        rw [indicator_of_mem hs] at he
        rw [← he]
        exact integral_nonneg (fun _ ↦ sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))]
      have hh := hu (2*(T-s)) (mul_pos two_pos (sub_pos.mpr hs.2)) x
      rw [Real.mul_rpow (by norm_num) (sub_pos.mpr hs.2).le] at hh
      simpa only [A, mul_assoc] using hh
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero]

omit [SigmaFinite μ] in
/-- The literal spatial energy has the original endpoint power majorant. -/
theorem section_sq_le (T s : ℝ) (x : X) :
    (∫ y, k T x (s,y) ^ 2 ∂μ) ≤
      (Ioo (0 : ℝ) T).indicator (fun s ↦ (C * 2 ^ (-r)) * (T-s) ^ (-r)) s := by
  rw [integral_section_sq μ p hp hsym hCK T s x]
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    have hh := hu (2*(T-s)) (mul_pos two_pos (sub_pos.mpr hs.2)) x
    rw [Real.mul_rpow (by norm_num) (sub_pos.mpr hs.2).le] at hh
    simpa only [mul_assoc] using hh
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-- The exact source white-endpoint bound on the original total scalar energy. -/
theorem integral_energy_le (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ s, ∫ y, k T x (s,y) ^ 2 ∂μ ∂TemporalNoise.timeMeasure) ≤
      (C * 2 ^ (-r)) * T ^ (1-r) / (1-r) := by
  let A := C * 2 ^ (-r)
  have hi : IntegrableOn (fun s : ℝ ↦ A * (T-s) ^ (-r)) (Ioo 0 T) :=
    ((AdditiveHeatConvolution.terminal_power (-r) T (by linarith) hT).1.mono_set
      (fun _ (hs : _ ∈ Ioo (0 : ℝ) T) ↦ ⟨hs.1, hs.2.le⟩)).const_mul A
  have hm : Integrable ((Ioo (0 : ℝ) T).indicator (fun s ↦ A * (T-s) ^ (-r)))
      TemporalNoise.timeMeasure := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    change IntegrableOn _ _ (volume.restrict (Ioi (0 : ℝ)))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ hs ↦ hs.1)]
    exact hi
  calc
    _ ≤ ∫ s, (Ioo (0 : ℝ) T).indicator (fun s ↦ A * (T-s) ^ (-r)) s
        ∂TemporalNoise.timeMeasure :=
      integral_mono_ae (integrable_section_sq μ p hp hsym hCK r C hu hr hC T hT x) hm
        (Filter.Eventually.of_forall (fun s ↦ section_sq_le μ p hp hsym hCK r C hu T s x))
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, TemporalNoise.timeMeasure,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ hs ↦ hs.1),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        (AdditiveHeatConvolution.terminal_power (-r) T (by linarith) hT).2]
      dsimp only [A]
      rw [show -r+1 = 1-r by ring]
      ring

/-- The literal white heat kernel is genuinely in original scalar product L². -/
theorem memLp_kernel (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    MemLp (k T x) 2 (TemporalNoise.timeMeasure.prod μ) := by
  have hm := AdditiveHeatConvolution.measurable_kernel p hp T x
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun s ↦
      (memLp_two_iff_integrable_sq
        ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mp
        (memLp_section μ p hp hsym hCK T s x))
  · have he : (fun s ↦ ∫ y, ‖k T x (s, y) ^ 2‖ ∂μ) =
        (fun s ↦ ∫ y, k T x (s, y) ^ 2 ∂μ) := by
      funext s
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [he]
    exact integrable_section_sq μ p hp hsym hCK r C hu hr hC T hT x

/-- The genuine white temporal class, obtained from the original scalar product kernel. -/
def temporal (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    WhiteNoiseSpace.Space μ :=
  (WhiteProductNoise.equivalence μ).symm
    ((memLp_kernel μ p hp hsym hCK r C hu hr hC T hT x).toLp (k T x))

/-- The canonical nested class has exactly the literal spatial kernel sections almost everywhere. -/
theorem temporal_sections (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, (fun y ↦ k T x (s,y)) =ᵐ[μ]
      (temporal μ p hp hsym hCK r C hu hr hC T hT x s : X → ℝ) :=
  NestedL2Sections.raw_inverse_sections TemporalNoise.timeMeasure μ (k T x)
    (memLp_kernel μ p hp hsym hCK r C hu hr hC T hT x)

/-- The actual temporal norm is the original white spatial square integral. -/
theorem temporal_norm_sq (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      ‖temporal μ p hp hsym hCK r C hu hr hC T hT x s‖ ^ 2 =
        ∫ y, k T x (s,y) ^ 2 ∂μ := by
  filter_upwards [temporal_sections μ p hp hsym hCK r C hu hr hC T hT x] with s hs
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  rw [hy, pow_two]

/-- Actual additive white convolution, using its proved deterministic predictable temporal class. -/
def value {ι : Type*} (hr : r < 1) (hC : 0 ≤ C)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
    (T : ℝ≥0) (x : X) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  if hT : 0 < (T : ℝ) then DeterministicPredictableField.value basis
    (temporal μ p hp hsym hCK r C hu hr hC T hT x) T
  else DeterministicPredictableField.value basis 0 T

/-- The actual white stochastic convolution starts at zero. -/
@[simp] theorem value_zero {ι : Type*} (hr : r < 1) (hC : 0 ≤ C)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (x : X) :
    value μ p hp hsym hCK r C hu hr hC basis 0 x = 0 := by
  unfold value
  apply Eq.trans (dite_eq_right (show ¬ (0 : ℝ) < ((0 : ℝ≥0) : ℝ) from lt_irrefl 0))
  exact LocallyPredictableIntegral.value_zero basis _ _

/-- The terminal convolution is measurable in its original completed Gaussian past. -/
theorem measurable_value {ι : Type*} (hr : r < 1) (hC : 0 ≤ C)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (T : ℝ≥0) (x : X) :
    Measurable[TemporalNoise.filtration basis (T : ℝ)]
      (value μ p hp hsym hCK r C hu hr hC basis T x : IsonormalConstruction.Sample ι → ℝ) := by
  by_cases hT : 0 < (T : ℝ)
  · simp only [value, dite_eq_left hT]
    exact DeterministicPredictableField.measurable_value basis _ T
  · simp only [value, dite_eq_right hT]
    exact DeterministicPredictableField.measurable_value basis 0 T

/-- Actual Ito energy is the original white spatial square energy on the finite horizon. -/
theorem value_energy {ι : Type*} (hr : r < 1) (hC : 0 ≤ C)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC basis T x ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ s in Ioc (0 : ℝ) (T : ℝ), ∫ y, k T x (s,y) ^ 2 ∂μ := by
  simp only [value, dite_eq_left hT]
  rw [DeterministicPredictableField.value_energy]
  apply integral_congr_ae
  exact (temporal_norm_sq μ p hp hsym hCK r C hu hr hC T hT x).filter_mono
    (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))

/-- The genuine additive white convolution has the exact original endpoint variance bound. -/
theorem value_energy_le {ι : Type*} (hr : r < 1) (hC : 0 ≤ C)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC basis T x ω ^ 2 ∂IsonormalConstruction.law ι) ≤
      (C * 2 ^ (-r)) * (T : ℝ) ^ (1-r) / (1-r) := by
  rw [value_energy μ p hp hsym hCK r C hu hr hC basis T hT x]
  apply le_trans ?_ (integral_energy_le μ p hp hsym hCK r C hu hr hC T hT x)
  exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    (Filter.Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))
    (integrable_section_sq μ p hp hsym hCK r C hu hr hC T hT x)

end BCCK.WhiteHeatConvolution
