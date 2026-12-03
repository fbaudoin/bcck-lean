module
public import BCCK.WhiteChaosAdapted
public import BCCK.TimeWeightedWhiteHeatEnergy
public import BCCK.ScalarSkorohod
/-! # The actual adapted original white chaos field has a finite heat convolution

The actual field has the second moments of its SAME original L² chaos sum.
Original geometric energies derive, rather than assume, a positive exponential
moment envelope. Original singular white heat energy then proves physical
product L² and actual scalar adaptation. The original scalar Itô process and
literal-cylinder divergence therefore exist with finite terminal second moment.
The stochastic heat equation identifying this integral with the field is a
separate remaining obligation.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteChaosConvolution
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "F" => WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis


/-- The SAME original jointly measurable white chaos field in scalar-integrand coordinates. -/
def coefficient (q : (ℝ × Ω) × X) : ℝ := F ((q.1.1,q.2),q.1.2)
local notation "U" => coefficient μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "κ" => (fun ρ ↦ β ^ 2 * WhiteHeatChainEnergy.lagConstant r C ρ)
local notation "B" => (fun ρ ↦ (lpNorm u₀ ∞ μ) ^ 2 * ∑' k : ℕ, (κ ρ) ^ k)

/-- The actual coefficient field is jointly measurable on the original time/sample/space. -/
theorem measurable_U : Measurable U :=
  (WhiteChaosJointField.measurable_field μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis).comp (by fun_prop)

/-- Actual nonnegative second moments equal the norm of the SAME original chaos sum. -/
theorem second_eq (t : ℝ) (ht : 0 < t) (x : X) :
    (∫⁻ ω, ENNReal.ofReal (U ((t,ω),x) ^ 2) ∂P) = ENNReal.ofReal (‖V t ht x‖ ^ 2) := by
  have hi := (Lp.memLp (V t ht x)).integrable_sq
  have he : (∫ ω, (V t ht x ω) ^ 2 ∂P) = ‖V t ht x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    simp only [pow_two]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal ((V t ht x ω) ^ 2) ∂P :=
      lintegral_congr_ae ((WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis t ht x).mono (fun ω hω ↦ by
          change ENNReal.ofReal (F ((t,x),ω) ^ 2) = ENNReal.ofReal ((V t ht x ω) ^ 2)
          exact congrArg (fun a : ℝ ↦ ENNReal.ofReal (a ^ 2)) hω))
    _ = ENNReal.ofReal (∫ ω, (V t ht x ω) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))).symm
    _ = _ := by rw [he]

/-- The genuine original chaos field has a derived all-space positive-time moment envelope. -/
theorem second_le (ρ : ℝ) (hρ : 0 < ρ) (hκ : κ ρ < 1)
    (t : ℝ) (ht : 0 < t) (x : X) :
    (∫⁻ ω, ENNReal.ofReal (U ((t,ω),x) ^ 2) ∂P) ≤ ENNReal.ofReal (B ρ * Real.exp (ρ * t)) := by
  rw [second_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x]
  apply ENNReal.ofReal_le_ofReal
  exact (WhiteSourceChaosSum.norm_value_sq_le μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis ρ hρ hκ t ht x).trans_eq (by ring)

/-- EVERY actual fixed positive terminal heat convolution has physical white product L². -/
theorem memLp_convolution (t : ℝ) (ht : 0 < t) (x : X) :
    MemLp (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p t x) U) 2
      ((TemporalNoise.timeMeasure.prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨ρ,hρ,hκ⟩ := WhiteHeatDamping.exists_damping r C β 1 hr zero_lt_one
  have hρ' : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hκ₀ : 0 ≤ κ ρ := mul_nonneg (sq_nonneg _)
    (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ')
  apply TimeWeightedWhiteHeatEnergy.memLp_exponential P μ p hp hsym hCK r C hu hr hC t ht x U
    (measurable_U μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis) ρ (B ρ) hρ'
    (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun k ↦ pow_nonneg hκ₀ k)))
  intro s hs y
  exact second_le μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ρ hρ' hκ s hs.1 y

local notation "Φ" => (fun (t : ℝ) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p t x) U)

/-- The original finite-horizon scalar field has local physical L² with no added bound. -/
theorem local_membership (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    MemLp (Φ T x) 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (memLp_convolution μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis T hT x).mono_measure
    (Measure.prod_mono (Measure.prod_mono
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl) le_rfl)

/-- Literal original heat multiplication retains genuine joint scalar measurability. -/
theorem measurable_scalar (t : ℝ) (x : X) : Measurable (Φ t x) :=
  RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp t x)
    (measurable_U μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis)

/-- Actual field adaptation derives the required original local coarse scalar adaptation. -/
theorem adapted_scalar (T : ℝ≥0) (x : X) :
    ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ T x ((s,ω),y)) P := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Eventually.of_forall (fun y ↦
    (WhiteChaosAdapted.field_measurable_at μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis s hs.1 y).aestronglyMeasurable.const_mul
        (AdditiveHeatConvolution.kernel p T x (s,y)))

local notation "HM" => local_membership μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "HΦ" => measurable_scalar μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "HA" => adapted_scalar μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- The actual original fixed-terminal scalar Itô integral process of the constructed field. -/
def process (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) : ℝ≥0 → Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x)

/-- Every chosen path of this actual original integral is continuous. -/
theorem continuous_process (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) (ω : Ω) :
    Continuous (fun s ↦ process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x s ω) :=
  GivenWhiteScalarIntegral.continuous_process μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x) ω

/-- This actual integral is a martingale in the SAME original completed natural filtration. -/
theorem martingale_process (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Martingale (process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x) D.filtration P :=
  GivenWhiteScalarIntegral.martingale_process μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x)

/-- The actual terminal integral is genuinely square integrable on the original law. -/
theorem memLp_terminal (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    MemLp (process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x T) 2 P := by
  obtain ⟨Z,_,he⟩ := ScalarSkorohod.White.exists_value μ D basis T (Φ T x)
    (HM T hT x) (HΦ T x) (HA T x)
  exact (Lp.memLp Z.val).ae_eq he

/-- Its true square expectation is well defined and finite. -/
theorem integrable_sq_terminal (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Integrable (fun ω ↦ process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T hT x T ω ^ 2) P :=
  (memLp_terminal μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x).integrable_sq

/-- The actual original terminal integral obeys the literal physical white energy identity. -/
theorem process_energy (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, process μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x T ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, Φ T x (q,y) ^ 2 ∂μ ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P :=
  GivenWhiteScalarIntegral.process_energy μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x) T le_rfl

/-- The ACTUAL original adjoint of this original heat field equals its ACTUAL scalar integral. -/
theorem divergence_ae (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (GaussianDivergence.divergence D basis
      ⟨ScalarSkorohod.White.temporal μ D T (Φ T x) (HM T hT x),
        ScalarSkorohod.White.mem_domain μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x)⟩).val
      =ᵐ[P] process μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T hT x T :=
  ScalarSkorohod.White.divergence_ae μ D basis T (Φ T x) (HM T hT x) (HΦ T x) (HA T x)

end BCCK.WhiteChaosConvolution
