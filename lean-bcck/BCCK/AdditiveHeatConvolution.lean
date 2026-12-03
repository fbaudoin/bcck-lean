module
public import BCCK.JointCovarianceEnergy
public import BCCK.RieszHeatRows
public import BCCK.DeterministicPredictableField
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Genuine additive heat stochastic convolution in the covariance completion

The original terminal-time heat kernel supplies actual full admissible tests.
Its integrated absolute covariance energy is controlled by the exact heat-row
Gamma bound and the strict source time-integrability condition. The resulting
temporal L² class gives a proved conventional predictable process and an actual
finite-horizon stochastic integral, with no supplied predictability premise.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.AdditiveHeatConvolution

/-- The genuine terminal-time power is integrable precisely on the sufficient strict exponent range. -/
theorem terminal_power (a T : ℝ) (ha : -1 < a) (hT : 0 < T) :
    IntegrableOn (fun s : ℝ => (T - s) ^ a) (Ioc 0 T) ∧
      (∫ s in Ioc (0 : ℝ) T, (T - s) ^ a) = T ^ (a + 1) / (a + 1) := by
  have hi : IntervalIntegrable (fun s : ℝ => s ^ a) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hs : IntervalIntegrable (fun s : ℝ => (T - s) ^ a) volume 0 T := by
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left T).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hs, ?_⟩
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ a) T,
    sub_self, sub_zero, integral_rpow (Or.inl ha), Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

/-- The literal original heat kernel, cut off strictly before the terminal-time diagonal. -/
def kernel (T : ℝ) (x : X) (q : ℝ × X) : ℝ :=
  if q.1 ∈ Ioo (0 : ℝ) T then p (T - q.1) x q.2 else 0

include hp
/-- The terminal-time scalar heat integrand is genuinely jointly measurable. -/
theorem measurable_kernel (T : ℝ) (x : X) : Measurable (kernel p T x) := by
  apply Measurable.ite (measurable_fst (measurableSet_Ioo))
  · exact hp.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  · exact measurable_const

include hn hmass hsym hCK hu
/-- Actual absolute heat-row covariance energy equals the genuine completed squared row norm. -/
theorem energy_row (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (t : ℝ) (ht : 0 < t) (x : X) :
    AdmissibleTests.energy μ (RieszKernel.kernel γ p) (p t x) =
      ENNReal.ofReal (‖RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr t ht x‖ ^ 2) := by
  have he : AdmissibleTests.energy μ (RieszKernel.kernel γ p) (p t x) =
      RieszHeatConvolution.shifted (2 * γ) p (t + t) x x := by
    unfold AdmissibleTests.energy
    simp_rw [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK,
      abs_of_nonneg (hn t ht x _)]
    exact RieszHeatRows.extended_covariance μ p hp hn hsym hCK (2 * γ) t t ht ht x x
  rw [he, ← real_inner_self_eq_norm_sq,
    RieszHeatRows.inner_rows μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC t t ht ht x x,
    ← RieszHeatRows.shifted_toReal p hp hn r C hu (2 * γ) (mul_pos two_pos hγ) h2γr hC (t + t) (add_pos ht ht) x x]
  exact (ENNReal.ofReal_toReal (RieszHeatConvolution.shifted_lt_top p hp hn (2 * γ) r C
    (mul_pos two_pos hγ) h2γr hC hu (t + t) (add_pos ht ht) x x).ne).symm

/-- Actual terminal-kernel absolute covariance energy has the exact fixed Gamma/time majorant. -/
theorem energy_kernel_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointFields.energy TemporalNoise.timeMeasure μ (K := RieszKernel.kernel γ p) (kernel p T x) ≤
      ENNReal.ofReal (((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
        T ^ (2 * γ - r + 1) / (2 * γ - r + 1)) := by
  let a := 2 * γ - r
  let A := (C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ a
  have ha : -1 < a := by dsimp [a]; linarith
  have hA : 0 ≤ A := mul_nonneg (div_nonneg
    (mul_nonneg hC (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le) (Real.rpow_nonneg (by norm_num) _)
  have hi : IntegrableOn (fun s : ℝ => (T - s) ^ a) (Ioo 0 T) :=
    (terminal_power a T ha hT).1.mono_set (fun _ hs => ⟨hs.1, hs.2.le⟩)
  have hcut : Ioo (0 : ℝ) T ∩ Ioi 0 = Ioo 0 T := inter_eq_left.mpr (fun _ hs => hs.1)
  calc
    _ ≤ ∫⁻ s, (Ioo (0 : ℝ) T).indicator (fun s => ENNReal.ofReal (A * (T - s) ^ a)) s
        ∂TemporalNoise.timeMeasure := by
      apply lintegral_mono
      intro s
      dsimp only
      by_cases hs : s ∈ Ioo (0 : ℝ) T
      · have he : (fun y => kernel p T x (s, y)) = p (T - s) x := by
          funext y
          simp only [kernel, ite_eq_left hs]
        rw [he, energy_row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC
          (T - s) (sub_pos.mpr hs.2) x, indicator_of_mem hs]
        apply ENNReal.ofReal_le_ofReal
        have hh := RieszHeatRows.norm_row_sq_le μ p hp hn hmass hsym hCK r C hu
          γ hγ h2γr hC (T - s) (sub_pos.mpr hs.2) x
        rw [Real.mul_rpow (by norm_num) (sub_pos.mpr hs.2).le] at hh
        simpa only [A, a, mul_assoc] using hh
      · have he : (fun y => kernel p T x (s, y)) = 0 := by
          funext y
          simp only [kernel, ite_eq_right hs, Pi.zero_apply]
        rw [he, indicator_of_notMem hs]
        simp
    _ = ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (A * (T - s) ^ a) := by
      rw [lintegral_indicator measurableSet_Ioo, TemporalNoise.timeMeasure,
        Measure.restrict_restrict measurableSet_Ioo, hcut]
    _ = ENNReal.ofReal (∫ s in Ioo (0 : ℝ) T, A * (T - s) ^ a) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal (hi.const_mul A)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hs.2).le a)
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, (terminal_power a T ha hT).2]
      congr 1
      dsimp [A, a]
      ring

/-- The source strict time exponent gives genuinely finite integrated absolute covariance energy. -/
theorem energy_kernel_lt_top (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointFields.energy TemporalNoise.timeMeasure μ (K := RieszKernel.kernel γ p) (kernel p T x) < ∞ :=
  (energy_kernel_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x).trans_lt ENNReal.ofReal_lt_top

/-- The actual temporal completion class of the literal terminal-time heat kernel. -/
def temporal (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp) :=
  AdmissibleJointFields.fieldOfEnergy TemporalNoise.timeMeasure μ (RieszKernel.measurable γ p hp)
    (kernel p T x) (measurable_kernel p hp T x)
    (energy_kernel_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x)

/-- The temporal class has exactly the original full heat-row covariance classes a.e. -/
theorem temporal_realizes (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointCorrespondence.Realizes TemporalNoise.timeMeasure μ (RieszKernel.measurable γ p hp)
      (kernel p T x) (temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x) :=
  JointCovarianceEnergy.realizes_fieldOfEnergy μ (RieszKernel.measurable γ p hp) TemporalNoise.timeMeasure
    (measurable_kernel p hp T x)
    (energy_kernel_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x)

/-- Its actual temporal representative is the genuine heat row before T, and zero outside, a.e. -/
theorem temporal_ae (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    (temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x : ℝ → RieszSobolev.Sobolev μ γ p hp) =ᵐ[TemporalNoise.timeMeasure]
      (fun s => if hs : 0 < s ∧ s < T then
        RieszHeatRows.row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr (T - s) (sub_pos.mpr hs.2) x else 0) := by
  filter_upwards [temporal_realizes μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x] with s hs
  obtain ⟨ha, he⟩ := hs
  apply he.trans
  by_cases hs : 0 < s ∧ s < T
  · rw [dite_eq_left hs]
    apply congrArg (SobolevCompletion.embed (AdmissiblePotential.transform μ (RieszKernel.measurable γ p hp)))
    apply Subtype.ext
    funext y
    simp only [kernel, ite_eq_left (show s ∈ Ioo (0 : ℝ) T from hs), RieszHeatRows.testRow]
  · rw [dite_eq_right hs]
    let f : AdmissibleTests.space μ (RieszKernel.measurable γ p hp) := ⟨fun y => kernel p T x (s, y), ha⟩
    have hf : f = 0 := by
      apply Subtype.ext
      funext y
      simp only [f, kernel, ite_eq_right (show s ∉ Ioo (0 : ℝ) T from hs), Pi.zero_apply, Submodule.coe_zero]
    exact (congrArg (SobolevCompletion.embed
      (AdmissiblePotential.transform μ (RieszKernel.measurable γ p hp))) hf).trans (map_zero _)

/-- Actual temporal squared norm integrates to the literal absolute covariance energy of this positive kernel. -/
theorem temporal_energy_eq (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    ENNReal.ofReal (∫ s, ‖temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x s‖ ^ 2
      ∂TemporalNoise.timeMeasure) =
      AdmissibleJointFields.energy TemporalNoise.timeMeasure μ (K := RieszKernel.kernel γ p) (kernel p T x) := by
  let g := temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => sq_nonneg ‖g s‖)]
  apply lintegral_congr_ae
  filter_upwards [temporal_ae μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x] with s hs
  rw [hs]
  by_cases hcut : 0 < s ∧ s < T
  · rw [dite_eq_left hcut]
    have he : (fun y => kernel p T x (s, y)) = p (T - s) x := by
      funext y
      simp only [kernel, ite_eq_left (show s ∈ Ioo (0 : ℝ) T from hcut)]
    rw [he, energy_row μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC (T - s) (sub_pos.mpr hcut.2) x]
  · rw [dite_eq_right hcut]
    have he : (fun y => kernel p T x (s, y)) = 0 := by
      funext y
      simp only [kernel, ite_eq_right (show s ∉ Ioo (0 : ℝ) T from hcut), Pi.zero_apply]
    rw [he]
    simp

/-- The actual temporal energy has the original explicit Gamma coefficient and strict Dalang power. -/
theorem temporal_energy_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ s, ‖temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x s‖ ^ 2
      ∂TemporalNoise.timeMeasure) ≤
      ((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
        T ^ (2 * γ - r + 1) / (2 * γ - r + 1) := by
  have hB : 0 ≤ ((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
      T ^ (2 * γ - r + 1) / (2 * γ - r + 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg hC (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
      (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
      (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hT.le _)) (by linarith)
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [temporal_energy_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x]
  exact energy_kernel_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x

/-- The original temporal energy equals its finite horizon restriction; the terminal point is harmless a.e. -/
theorem temporal_energy_cut (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ s, ‖temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x s‖ ^ 2
      ∂TemporalNoise.timeMeasure) =
    ∫ s in Ioc (0 : ℝ) T, ‖temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x s‖ ^ 2 := by
  let g := temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x
  have he : (∫ s, ‖g s‖ ^ 2 ∂TemporalNoise.timeMeasure) =
      ∫ s, (Ioc (0 : ℝ) T).indicator (fun s => ‖g s‖ ^ 2) s ∂TemporalNoise.timeMeasure := by
    apply integral_congr_ae
    filter_upwards [temporal_ae μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x] with s hs
    by_cases hmem : s ∈ Ioc (0 : ℝ) T
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have hnot : ¬ (0 < s ∧ s < T) := fun h => hmem ⟨h.1, h.2.le⟩
      change ‖g s‖ ^ 2 = 0
      rw [show g s = 0 from hs.trans (dite_eq_right hnot)]
      simp
  change (∫ s, ‖g s‖ ^ 2 ∂TemporalNoise.timeMeasure) = _
  rw [he, integral_indicator measurableSet_Ioc]
  change (∫ s, ‖g s‖ ^ 2 ∂(volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 T)) = _
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hs => hs.1)]

/-- Genuine additive heat stochastic convolution in the constructed original Gaussian probability law. -/
def value {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
    (T : ℝ≥0) (x : X) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  if hT : 0 < (T : ℝ) then
    DeterministicPredictableField.value basis
      (temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x) T
  else DeterministicPredictableField.value basis 0 T

/-- At positive terminal time this is the genuine predictable integral of the actual heat class. -/
theorem value_of_pos {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T x =
      DeterministicPredictableField.value basis
        (temporal μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x) T := by
  simp only [value, dite_eq_left hT]

/-- The actual additive heat stochastic convolution starts at zero. -/
@[simp] theorem value_zero {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp))) (x : X) :
    value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis 0 x = 0 := by
  unfold value
  apply Eq.trans (dite_eq_right (show ¬ (0 : ℝ) < ((0 : ℝ≥0) : ℝ) from lt_irrefl 0))
  exact LocallyPredictableIntegral.value_zero basis _ _

/-- The original terminal stochastic value is measurable in the actual completed natural past. -/
theorem measurable_value {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp))) (T : ℝ≥0) (x : X) :
    Measurable[TemporalNoise.filtration basis (T : ℝ)]
      (value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T x : IsonormalConstruction.Sample ι → ℝ) := by
  by_cases hT : 0 < (T : ℝ)
  · rw [value_of_pos μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T hT x]
    exact DeterministicPredictableField.measurable_value basis _ T
  · simp only [value, dite_eq_right hT]
    exact DeterministicPredictableField.measurable_value basis 0 T

/-- Actual Ito isometry gives precisely the original positive-kernel integrated covariance energy. -/
theorem value_energy {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    ENNReal.ofReal (∫ ω, value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T x ω ^ 2
      ∂IsonormalConstruction.law ι) =
      AdmissibleJointFields.energy TemporalNoise.timeMeasure μ (K := RieszKernel.kernel γ p) (kernel p T x) := by
  rw [value_of_pos μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T hT x,
    DeterministicPredictableField.value_energy,
    ← temporal_energy_cut μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x]
  exact temporal_energy_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x

/-- The genuine additive stochastic convolution has the original explicit Gamma/Dalang variance bound. -/
theorem value_energy_le {ι : Type*} (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T x ω ^ 2
      ∂IsonormalConstruction.law ι) ≤
      ((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
        (T : ℝ) ^ (2 * γ - r + 1) / (2 * γ - r + 1) := by
  rw [value_of_pos μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD basis T hT x,
    DeterministicPredictableField.value_energy,
    ← temporal_energy_cut μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x]
  exact temporal_energy_le μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x

end BCCK.AdditiveHeatConvolution
