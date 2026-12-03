module
public import BCCK.GivenDeterministicAdaptedIntegral
public import BCCK.GivenWhiteHeatConvolution
public import BCCK.GivenWhiteHeatField

/-! # Original scalar white heat Ito values equal the given W and the joint field

Every deterministic coefficient match is DERIVED from actual canonical local
spatial sections, source temporal support and the genuine repair/cutoff chain.
The equality holds on the same ORIGINAL probability space at every parameter.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenWhiteHeatIdentification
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
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)

omit [P.IsComplete] in
/-- Local scalar-adapter classes equal the original deterministic temporal heat sections. -/
theorem local_raw_eq :
    (fun q : ℝ × Ω ↦ GivenWhiteScalarIntegral.raw μ D T
      (GivenWhiteHeatConvolution.scalar p T x)
      (GivenWhiteHeatConvolution.memLp_scalar μ p hp hsym hCK r C hu hr hC D T x)
      q.1.toNNReal q.2) =ᵐ[(GivenWhiteScalarIntegral.timeMeasure T).prod P]
      (fun q ↦ WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x q.1) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let Φ := GivenWhiteHeatConvolution.scalar p (Ω := Ω) T x
  let hΦ := GivenWhiteHeatConvolution.memLp_scalar μ p hp hsym hCK r C hu hr hC D T x
  have ht : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T,
      (fun y ↦ AdditiveHeatConvolution.kernel p T x (s, y)) =ᵐ[μ]
        (WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x s : X → ℝ) :=
    (WhiteHeatConvolution.temporal_sections μ p hp hsym hCK r C hu hr hC T hT x).filter_mono
      (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  have hmp := measurePreserving_fst (μ := GivenWhiteScalarIntegral.timeMeasure T) (ν := P)
  filter_upwards [GivenWhiteScalarIntegral.raw_ae μ D T Φ hΦ,
    GivenWhiteScalarIntegral.field_sections μ D T Φ hΦ,
    hmp.quasiMeasurePreserving.ae ht] with q hraw hs htq
  rw [hraw]
  apply Lp.ext
  exact hs.symm.trans htq

/-- The TRUE scalar Ito terminal value equals ORIGINAL raw W of the actual temporal kernel. -/
theorem value_ae :
    GivenWhiteHeatConvolution.value μ p hp hsym hCK r C hu hr hC D basis T x =ᵐ[P]
      D.W (WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x) := by
  let Φ := GivenWhiteHeatConvolution.scalar p (Ω := Ω) T x
  let hΦ := GivenWhiteHeatConvolution.memLp_scalar μ p hp hsym hCK r C hu hr hC D T x
  let u := GivenWhiteScalarIntegral.raw μ D T Φ hΦ
  let g := WhiteHeatConvolution.temporal μ p hp hsym hCK r C hu hr hC T hT x
  have hg : g ∈ TemporalNoise.supported (Iic (T : ℝ)) := by
    have h := GivenWhiteHeatField.terminal_supported μ p hp hsym hCK r C hr hC hu T x
    simpa only [WhiteTerminalKernelContinuity.terminal, dite_eq_left hT] using h
  have hdet := GivenDeterministicAdaptedIntegral.indicator_eq_of_local D u T g hg
    (local_raw_eq μ p hp hsym hCK r C hu hr hC D T hT x)
  exact GivenDeterministicAdaptedIntegral.finite_process_ae D basis u
    (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T Φ hΦ) T
    (GivenWhiteScalarIntegral.adapted_raw μ D T Φ hΦ
      (GivenWhiteHeatConvolution.measurable_scalar p hp T x)
      (GivenWhiteHeatConvolution.adapted_scalar μ p D T x))
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hΦ) g hdet

/-- All terminal times, including zero, retain the original raw given noise identity. -/
theorem value_ae_terminal :
    GivenWhiteHeatConvolution.value μ p hp hsym hCK r C hu hr hC D basis T x =ᵐ[P]
      D.W (WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu T x) := by
  by_cases hT : 0 < (T : ℝ)
  · simpa only [WhiteTerminalKernelContinuity.terminal, dite_eq_left hT] using
      value_ae μ p hp hsym hCK r C hu hr hC D basis T hT x
  · have hz : T = 0 := by
      apply NNReal.coe_injective
      exact le_antisymm (le_of_not_gt hT) T.coe_nonneg
    subst T
    have hw : D.W (0 : TemporalNoise.Space (Lp ℝ 2 μ)) =ᵐ[P] (fun _ ↦ 0) := by
      filter_upwards [D.smul_ae (0 : ℝ) (0 : TemporalNoise.Space (Lp ℝ 2 μ))] with ω hω
      simpa only [zero_smul, Pi.zero_apply] using hω
    have he := GivenWhiteHeatConvolution.value_zero_ae μ p hp hsym hCK r C hu hr hC D basis x
    have hg : WhiteTerminalKernelContinuity.terminal μ p hp hsym hCK r C hr hC hu 0 x = 0 := by
      simp [WhiteTerminalKernelContinuity.terminal]
    rw [NNReal.coe_zero, hg]
    exact he.trans hw.symm

/-- The genuinely JOINT original field represents the TRUE Ito value at every fixed T,x. -/
theorem field_eq_value_ae [TopologicalSpace X] [FirstCountableTopology X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2)) :
    (fun ω ↦ GivenWhiteHeatField.field μ p hp hsym hCK hcont r C hr hC hu D ((T, x), ω))
      =ᵐ[P] GivenWhiteHeatConvolution.value μ p hp hsym hCK r C hu hr hC D basis T x :=
  (GivenWhiteHeatField.field_ae μ p hp hsym hCK hcont r C hr hC hu D T x).trans
    (value_ae_terminal μ p hp hsym hCK r C hu hr hC D basis T x).symm

end BCCK.GivenWhiteHeatIdentification
