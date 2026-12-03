module
public import BCCK.FundamentalColoredJoint
public import BCCK.FundamentalColoredMean
public import BCCK.ColoredChaosAdapted
public import BCCK.InitialIntervalNoise

/-! # The original colored endpoint field belongs to the completed observation interval -/

@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped ENNReal NNReal Topology TensorProduct
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FundamentalColoredPast
open FundamentalWhiteJoint PAM.OrderedWienerTensor

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "S" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "B" => TemporalNoise.Space S
local notation "RK" => RieszKernel.measurable γ p heat.measurable
local notation "J" => RieszSobolev.realization μ γ p heat.measurable
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hU heat.symmetric heat.chapman γ hγ h2γr
local notation "Test" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "Vec" => CovarianceTemporalTests.vector μ RK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

omit [MetricSpace X] [MeasurableSpace X] in
private theorem raw_zero (n : ℕ) (T : ℝ) (x y : X) (a : Fin n → ℝ)
    (ha : ¬ StrictMono a ∨ ∃ i, ¬ (0 < a i ∧ a i < T)) :
    (fun z ↦ FundamentalColoredTensor.raw p β n T x y (a,z)) = 0 := by
  funext z
  have h : ¬ HeatChaosKernel.chronological a T := by
    intro he
    rcases ha with ha | ⟨i,hi⟩
    · exact ha he.1
    · exact hi (he.2 i)
  change WhiteHeatChainRecursion.chain p (fun s w ↦ p s w y) β n
    (fun i ↦ (a i,z i)) T x = 0
  rw [← FundamentalKernel.ordered_eq_chain]
  exact ite_eq_right h

theorem chronological_support (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    Vec n (Test n T hT x y) ∈ OriginalTemporalChronology.supported S n := by
  apply OriginalTemporalChronology.supported_of_real
  have ht := CovarianceTemporalTests.temporal_sections μ RK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    (Test n T hT x y)
  filter_upwards [ht] with a ha hnot
  obtain ⟨hf,hEq⟩ := ha
  have hzero : (⟨fun z ↦ FundamentalColoredTensor.raw p β n T x y (a,z),hf⟩ :
      AdmissibleTests.space (PX n) (FiniteFactorKernel.measurable_kernel RK n)) = 0 :=
    Subtype.ext (raw_zero p β n T x y a (Or.inl hnot))
  apply hEq.trans
  exact (congrArg (FiniteCovarianceTensor.ofTest μ RK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n)
    hzero).trans (by simp only [FiniteCovarianceTensor.ofTest,map_zero])

variable {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

/-- The actual endpoint tape in the original chronological integration domain. -/
def chronological (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    GivenChronologicalCreation.Kernel D basis (n+1) :=
  ⟨Vec (n+1) (Test (n+1) T hT x y), OriginalTemporalChronology.exists_completed S D basis
    (Nat.succ_pos n) _ (chronological_support μ p heat β r dw c C hc hC γ hγ h2γr hD hu (n+1) T hT x y)⟩

local notation "Q" => chronological μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

/-- The actual deterministic endpoint row, before stochastic integration. -/
def row (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :=
  ColoredHeatSignedRows.sourceRowFunction μ p heat.measurable γ D basis n (Q n T hT x y)

local notation "Row" => row μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

omit [MetricSpace X] [SigmaFinite μ] in
/-- The literal signed potential of the endpoint tape vanishes outside its terminal time. -/
theorem potential_zero (n : ℕ) (T : ℝ) (x y : X) (s : ℝ) (hs : ¬ (0 < s ∧ s < T))
    (z : X × (Fin n → ℝ × X)) :
    AdmissibleJointFields.physical (PX (n+1)) (K := FK (n+1))
      (FundamentalColoredTensor.raw p β (n+1) T x y)
      ((WhiteTupleMeasureSplit.split (X := X) (n+1))
        ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z))) = 0 := by
  let Φ := FundamentalColoredTensor.raw p β (n+1) T x y
  let w := (WhiteTemporalRows.lastSplit (X := X) n).symm (s,z)
  have he : (w (Fin.last n)).1 = s := by
    have h := congrArg Prod.fst ((WhiteTemporalRows.lastSplit (X := X) n).apply_symm_apply (s,z))
    simpa only [WhiteTemporalRows.lastSplit_apply] using h
  have hzero := raw_zero p β (n+1) T x y (fun i ↦ (w i).1)
    (Or.inr ⟨Fin.last n, fun h ↦ hs (he ▸ h)⟩)
  change AdmissiblePotential.potential (PX (n+1)) (FK (n+1))
    (fun y' ↦ Φ ((fun i ↦ (w i).1),y')) (fun i ↦ (w i).2) = 0
  exact (congrArg (fun g : (Fin (n+1) → X) → ℝ ↦
    AdmissiblePotential.potential (PX (n+1)) (FK (n+1)) g (fun i ↦ (w i).2)) hzero).trans
    (by simp [AdmissiblePotential.potential])

/-- True original scalar sections of the actual ordered endpoint tensor. -/
abbrev row_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :=
  ColoredHeatSignedRows.sourceSectionsFunction μ p heat.measurable γ D basis n
    (Q n T hT x y) (Vec (n+1) (Test (n+1) T hT x y)) rfl
    (fun w ↦ AdmissibleJointFields.physical (PX (n+1)) (K := FK (n+1))
      (FundamentalColoredTensor.raw p β (n+1) T x y)
      ((WhiteTupleMeasureSplit.split (X := X) (n+1)) w))
    (IsometricTemporalSeparation.physical_ofEnergy_ae μ RK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) (n+1)
      (FundamentalColoredTensor.raw p β (n+1) T x y)
      (Test (n+1) T hT x y).property.1 (Test (n+1) T hT x y).property.2)

/-- The original deterministic last-time row vanishes outside its observed time interval. -/
abbrev row_zero_outside (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :=
  ColoredHeatSignedRows.nn_support_inferred T
    (ColoredHeatSignedRows.sourceZeroFunction μ p heat.measurable γ D basis n (fun s ↦ 0<s ∧ s<T)
      (row_sections μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis n T hT x y)
      (fun s hs z ↦ potential_zero μ p β γ n T x y s hs z))

local notation "I" => FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "V" => FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis

/-- All original normalized endpoint coefficients belong to the terminal completed sigma algebra. -/
theorem term_past (T : ℝ) (hT : 0 < T) (x y : X) (n : ℕ) :
    AEStronglyMeasurable[D.filtration T.toNNReal] (I n T hT x y) P := by
  cases n with
  | zero =>
    unfold FundamentalColoredWiener.term
    rw [FundamentalColoredMean.kernel_zero μ p heat β r dw c C hc hC γ hγ h2γr hD hu T hT x y]
    exact (aestronglyMeasurable_const (b := p T x y)).congr
      (HilbertWienerTransport.integral_zero_ae D basis (p T x y)).symm
  | succ n =>
    let u := GivenChronologicalCreation.lift D basis n (Q n T hT x y)
    have hrow := row_zero_outside μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis n T hT x y
    have helper := ColoredChaosAdapted.lift_supported_of_row D basis n T hT (K := Q n T hT x y)
    have hs : (Ioc (0 : ℝ≥0) T.toNNReal ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[
        PAM.HilbertStepEnergy.timeMeasure.prod P] u.val := by
      set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
        with_reducible exact helper hrow
    have hm := PredictableIntegralSupport.aestronglyMeasurable_integral D basis T.toNNReal u hs
    have hi := GivenChronologicalCreation.integral_lift_multiple D basis n (Q n T hT x y)
    have he := MultipleWienerIntegral.integral_average D basis (n+1) (Vec (n+1) (Test (n+1) T hT x y))
    let k := FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU (n+1) T hT x y
    have hk : k.val = average B (n+1) (Vec (n+1) (Test (n+1) T hT x y)) := rfl
    have hcast := congrArg (MultipleWienerIntegral.integral D basis (n+1)) hk
    have hsym := MultipleWienerIntegral.integral_symmetric D basis (n+1) k
    have hq : (Q n T hT x y).val = Vec (n+1) (Test (n+1) T hT x y) := rfl
    have hqI := congrArg (MultipleWienerIntegral.integral D basis (n+1)) hq
    have heq := hi.trans (hqI.trans (he.symm.trans (hcast.symm.trans hsym)))
    have hfinal := hm.congr (Filter.Eventually.of_forall (fun ω ↦
      congrArg (fun z : Lp ℝ 2 P ↦ z ω) heq))
    unfold FundamentalColoredWiener.term
    set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
        with_reducible exact hfinal

include hdw hl in
theorem value_past (T : ℝ) (hT : 0 < T) (x y : X) :
    AEStronglyMeasurable[D.filtration T.toNNReal] (V T hT x y) P := by
  let M := lpMeas ℝ ℝ (D.filtration T.toNNReal) 2 P
  change V T hT x y ∈ M
  apply (isClosed_aestronglyMeasurable (D.filtration.le T.toNNReal)).mem_of_tendsto
    (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis T hT x y)
  apply Eventually.of_forall
  intro F
  exact M.sum_mem (fun n _ ↦ term_past μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis T hT x y n)

variable [BorelSpace X] [SecondCountableTopology X]

include hdw hl in
theorem field_measurable (a : Parameter X) :
    Measurable[PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo 0 a.val.1)) P]
      (fun ω ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis (a,ω)) := by
  have h := InitialIntervalNoise.augment_initial_eq_filtration D a.val.1.toNNReal
  rw [Real.coe_toNNReal a.val.1 a.property.le] at h
  rw [h]
  exact PredictableIntegralSupport.measurable_of_aestronglyMeasurable D a.val.1.toNNReal _
    ((value_past μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      a.val.1 a.property a.val.2.1 a.val.2.2).congr
      (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis a).symm)

end BCCK.FundamentalColoredPast
