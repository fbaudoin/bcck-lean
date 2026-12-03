module
public import BCCK.JointLpVersion
public import BCCK.WhiteTerminalKernelContinuity
public import BCCK.IsonormalData
public import BCCK.AhlforsSeparability

/-! # A joint original-given white heat field from actual terminal L² kernels

The constructed measurable modification agrees with the ORIGINAL given W at
every fixed terminal time and spatial point. It is not a replacement Gaussian
law. Equality with the separately constructed scalar Ito version is a distinct
first-integral correspondence, not an input to this construction.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenWhiteHeatField
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)

/-- Actual ORIGINAL given-noise classes of the genuine terminal white kernels. -/
def classes (q : ℝ × X) : Lp ℝ 2 P :=
  D.isometry (WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu q.1 q.2)

include hcont in
omit [P.IsComplete] in
/-- Original heat continuity gives actual L²(P) continuity without ambient L² separability. -/
theorem continuous_classes : Continuous (classes μ p hp hsym hCK r C hr hC hu D) :=
  D.isometry.continuous.comp
    (WhiteTerminalKernelContinuity.continuous_terminal μ p hp hsym hCK hcont r C hr hC hu)

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

include hcont in
omit [P.IsComplete] in
/-- Strong measurability follows from the source parameter topology, not from ambient L². -/
theorem stronglyMeasurable_classes :
    StronglyMeasurable (classes μ p hp hsym hCK r C hr hC hu D) :=
  (continuous_classes μ p hp hsym hCK hcont r C hr hC hu D).stronglyMeasurable

/-- The genuine joint field on the unchanged original parameter/sample product. -/
def field (q : (ℝ × X) × Ω) : ℝ :=
  JointLpVersion.version P (classes μ p hp hsym hCK r C hr hC hu D)
    (stronglyMeasurable_classes μ p hp hsym hCK hcont r C hr hC hu D) q

omit [P.IsComplete] in
/-- Joint sample measurability is proved for the actual original white field. -/
theorem measurable_field : Measurable (field μ p hp hsym hCK hcont r C hr hC hu D) :=
  JointLpVersion.measurable_version P _ _

omit [P.IsComplete] in
/-- EVERY fixed terminal parameter recovers the ORIGINAL raw W observable almost surely. -/
theorem field_ae (T : ℝ) (x : X) :
    (fun ω ↦ field μ p hp hsym hCK hcont r C hr hC hu D ((T, x), ω)) =ᵐ[P]
      D.W (WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu T x) :=
  (JointLpVersion.version_ae P _ _ (T, x)).trans (D.noise_ae _)

omit [TopologicalSpace X] [FirstCountableTopology X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [P.IsComplete] in
/-- The ACTUAL terminal kernel belongs to the original supported-test past subspace. -/
theorem terminal_supported (T : ℝ≥0) (x : X) :
    WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu T x ∈
      TemporalNoise.supported (Iic (T : ℝ)) := by
  by_cases hT : 0 < (T : ℝ)
  · simp only [WhiteTerminalKernelContinuity.terminal, dite_eq_left hT]
    apply (TemporalNoise.mem_supported_iff _ measurableSet_Iic _).mpr
    filter_upwards [WhiteHeatConvolution.temporal_sections μ p hp hsym hCK r C hu hr hC
      T hT x] with s hs hnot
    apply (Lp.eq_zero_iff_ae_eq_zero).mpr
    have hcut : s ∉ Ioo (0 : ℝ) T := fun h ↦ hnot h.2.le
    change _ =ᵐ[μ] (fun _ : X ↦ (0 : ℝ))
    simpa only [AdditiveHeatConvolution.kernel, ite_eq_right hcut] using hs.symm
  · simp only [WhiteTerminalKernelContinuity.terminal, dite_eq_right hT]
    exact Submodule.zero_mem _

/-- The constructed JOINT version is adapted to the ORIGINAL completed past at each terminal. -/
theorem measurable_field_past (T : ℝ≥0) (x : X) :
    Measurable[D.filtration T]
      (fun ω ↦ field μ p hp hsym hCK hcont r C hr hC hu D ((T, x), ω)) := by
  have he := field_ae μ p hp hsym hCK hcont r C hr hC hu D T x
  have hm := D.measurable_noise_past T _ (terminal_supported μ p hp hsym hCK r C hr hC hu T x)
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (𝓕 := D.filtration) (μ := P) (hm hB)
  filter_upwards [he] with ω hω
  simp only [mem_preimage, hω]

omit [P.IsComplete] in
/-- The actual joint version retains exactly the original terminal Hilbert energy. -/
theorem field_energy (T : ℝ) (x : X) :
    (∫ ω, field μ p hp hsym hCK hcont r C hr hC hu D ((T, x), ω) ^ 2 ∂P) =
      ‖WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu T x‖ ^ 2 := by
  have he := JointLpVersion.version_ae P (classes μ p hp hsym hCK r C hr hC hu D)
    (stronglyMeasurable_classes μ p hp hsym hCK hcont r C hr hC hu D) (T, x)
  calc
    _ = ∫ ω, classes μ p hp hsym hCK r C hr hC hu D (T, x) ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      exact congrArg (fun a : ℝ ↦ a ^ 2) hω
    _ = ‖classes μ p hp hsym hCK r C hr hC hu D (T, x)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
      simp only [pow_two]
    _ = _ := congrArg (fun a : ℝ ↦ a ^ 2) (D.isometry.norm_map _)

omit [P.IsComplete] in
/-- The joint original-noise field has the exact source white-endpoint variance bound. -/
theorem field_energy_le (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ ω, field μ p hp hsym hCK hcont r C hr hC hu D ((T, x), ω) ^ 2 ∂P) ≤
      (C * 2 ^ (-r)) * T ^ (1-r) / (1-r) := by
  rw [field_energy, WhiteTerminalKernelContinuity.terminal, dite_eq_left hT,
    TemporalNoise.norm_sq_eq_timeIntegral]
  have he : (∫ s in Ioi (0 : ℝ),
      ‖WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x s‖ ^ 2) =
      ∫ s, ∫ y, AdditiveHeatConvolution.kernel p T x (s, y) ^ 2 ∂μ
        ∂TemporalNoise.timeMeasure :=
    integral_congr_ae (WhiteHeatConvolution.temporal_norm_sq μ p hp hsym hCK r C hu hr hC T hT x)
  rw [he]
  exact WhiteHeatConvolution.integral_energy_le μ p hp hsym hCK r C hu hr hC T hT x

end BCCK.GivenWhiteHeatField
