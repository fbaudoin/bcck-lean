module
public import BCCK.GivenRandomRieszHeatConvolution
public import BCCK.GivenRieszHeatField
public import BCCK.GivenDeterministicAdaptedIntegral

/-! # Actual local scalar colored heat integrals retain the original given W

The deterministic specialization derives all finite-horizon membership from
proved heat energy, then compares the actual full covariance classes. The
true scalar Itô process and original given W are identified on the same Ω/P.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.GivenRieszHeatIdentification
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)

local notation "hK" => RieszKernel.measurable γ p hp
local notation "τ" => GivenScalarIntegral.timeMeasure T
local notation "G" => AdditiveHeatConvolution.temporal μ p hp hn hmass hsym hCK r C hu
  γ hγ h2γr hC hD T hT x

/-- Literal original deterministic heat coefficient, without artificial future energy. -/
def scalar (q : (ℝ × Ω) × X) : ℝ := AdditiveHeatConvolution.kernel p T x (q.1.1, q.2)

include hp in
/-- The original literal coefficient is jointly measurable. -/
theorem measurable_scalar : Measurable (scalar p (Ω := Ω) T x) :=
  (AdditiveHeatConvolution.measurable_kernel p hp T x).comp
    (measurable_fst.fst.prodMk measurable_snd)

include D in
omit [P.IsComplete] in
/-- Constant one has its genuine probability second moment, not an assumed moment bound. -/
theorem second_one (s : ℝ) (hs : 0 < s) (_y : X) :
    (∫⁻ _ω : Ω, ENNReal.ofReal ((1 : ℝ) ^ 2) ∂P) ≤ ENNReal.ofReal (1 * Real.exp (1 * s)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  simp only [one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one, one_mul]
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr hs.le)

include D hn hmass hsym hCK hu hγ h2γr hC hD hT hp in
omit [P.IsComplete] in
/-- Genuine proved heat energy supplies the actual local full class and signed-potential L². -/
theorem membership :
    (∀ᵐ q ∂(τ).prod P, AdmissibleTests.Admissible μ (RieszKernel.kernel γ p)
      (fun y ↦ scalar p T x (q, y))) ∧
    MemLp (AdmissibleJointFields.physical μ (K := RieszKernel.kernel γ p) (scalar p T x)) 2
      (((τ).prod P).prod μ) := by
  have h := GivenRandomRieszHeatConvolution.membership μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD D T hT x (fun _ ↦ 1) measurable_const 1 1 (by norm_num) (by norm_num)
      (fun s hs y ↦ second_one μ p hp γ D s hs.1 y)
  have he : RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x)
      (fun _ : (ℝ × Ω) × X ↦ (1 : ℝ)) = scalar p T x := by
    funext q
    simp only [RandomCovarianceEnergy.temporalWeighted, mul_one, scalar]
  rw [he] at h
  exact h

local notation "hm" => membership μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D T hT x
local notation "Φ" => scalar p (Ω := Ω) T x

/-- Actual scalar adaptation is derived from sample constancy at the original time. -/
theorem adapted_scalar : ∀ᵐ s ∂τ, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s, ω), y)) P := by
  apply Eventually.of_forall
  intro s
  apply Eventually.of_forall
  intro y
  change AEStronglyMeasurable[D.filtration s.toNNReal]
    (fun _ : Ω ↦ AdditiveHeatConvolution.kernel p T x (s, y)) P
  exact aestronglyMeasurable_const

omit [P.IsComplete] in
/-- Actual local scalar classes agree with actual original temporal heat classes. -/
theorem local_raw_eq :
    (fun q : ℝ × Ω ↦ GivenScalarIntegral.raw μ hK D T Φ hm.2 q.1.toNNReal q.2)
      =ᵐ[(τ).prod P] (fun q ↦ G q.1) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ht : ∀ᵐ s ∂τ, ∃ ha : AdmissibleTests.Admissible μ (RieszKernel.kernel γ p)
      (fun y ↦ AdditiveHeatConvolution.kernel p T x (s, y)),
      G s = SobolevCompletion.embed (AdmissiblePotential.transform μ hK)
        ⟨fun y ↦ AdditiveHeatConvolution.kernel p T x (s, y), ha⟩ :=
    (AdditiveHeatConvolution.temporal_realizes μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD T hT x).filter_mono
      (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  have hmp := measurePreserving_fst (μ := τ) (ν := P)
  filter_upwards [GivenScalarIntegral.raw_ae μ hK D T Φ hm.2,
    GivenScalarIntegral.field_sections μ hK D T Φ hm.2 hm.1,
    hmp.quasiMeasurePreserving.ae ht] with q hr hs htq
  obtain ⟨ha, he⟩ := hs
  obtain ⟨hb, hf⟩ := htq
  rw [hr, he, hf]
  rfl

/-- The genuine original finite scalar Itô terminal value. -/
def value : Ω → ℝ :=
  GivenScalarIntegral.process μ hK D basis T Φ hm.2 (measurable_scalar p hp T x) hm.1
    (adapted_scalar μ p hp γ D T x) T

/-- The true finite scalar integral equals ORIGINAL given W, not only its Gaussian law. -/
theorem value_ae : value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
    =ᵐ[P] D.W G := by
  let u := GivenScalarIntegral.raw μ hK D T Φ hm.2
  have hg : G ∈ TemporalNoise.supported (Iic (T : ℝ)) := by
    have h := GivenRieszHeatField.terminal_supported μ p hp hn hmass hsym hCK r C hC hu
      γ hγ h2γr hD T x
    simpa only [RieszTerminalKernelContinuity.terminal, dite_eq_left hT] using h
  have hdet := GivenDeterministicAdaptedIntegral.indicator_eq_of_local D u T G hg
    (local_raw_eq μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D T hT x)
  exact GivenDeterministicAdaptedIntegral.finite_process_ae D basis u
    (GivenScalarIntegral.stronglyMeasurable_raw μ hK D T Φ hm.2) T
    (GivenScalarIntegral.adapted_raw μ hK D T Φ hm.2 (measurable_scalar p hp T x) hm.1
      (adapted_scalar μ p hp γ D T x))
    (GivenScalarIntegral.memLp_raw μ hK D T Φ hm.2) G hdet

/-- The genuine joint original colored field represents the true scalar Itô value at fixed T,x. -/
theorem field_eq_value_ae [TopologicalSpace X] [FirstCountableTopology X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2)) :
    (fun ω ↦ GivenRieszHeatField.field μ p hp hn hmass hsym hCK hcont r C hC hu γ hγ h2γr hD D
      ((T, x), ω)) =ᵐ[P]
      value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x := by
  have h := GivenRieszHeatField.field_ae μ p hp hn hmass hsym hCK hcont r C hC hu
    γ hγ h2γr hD D T x
  simp only [RieszTerminalKernelContinuity.terminal, dite_eq_left hT] at h
  exact h.trans (value_ae μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x).symm

end BCCK.GivenRieszHeatIdentification
