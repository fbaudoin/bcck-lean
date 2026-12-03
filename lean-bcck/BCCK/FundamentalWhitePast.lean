module
public import BCCK.FundamentalWhiteJoint
public import BCCK.FundamentalWhiteZero
public import BCCK.WhitePredictableSupport
public import BCCK.InitialIntervalNoise

/-! # Original white endpoint coefficients in their actual completed interval sigma algebra -/

@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped ENNReal NNReal Topology TensorProduct
noncomputable section
namespace BCCK.FundamentalWhitePast
open FundamentalWhiteNorm PAM.OrderedWienerTensor

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "I" => term μ p heat β r dw c C hc hC hr hr1 hu D basis

local notation "ub" => uniform_upper p r dw c C hc hC hu
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC.le ub
local notation "F" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "Q" => WhiteHeatChainMeasure.tuple μ

/-- The actual original ordered endpoint tape as an original chronological kernel. -/
def chronological (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    GivenChronologicalCreation.Kernel D basis (n+1) :=
  (WhiteChronologicalRows.supportedEquivalence μ D basis (Nat.succ_pos n)).symm
    ⟨O (n+1) T hT x y, FundamentalWhiteTensor.ordered_supported μ p β heat r C
      hr hr1 hC.le ub (n+1) T hT x y⟩

local notation "J" => chronological μ p heat β r dw c C hc hC hr hr1 hu D basis

omit [P.IsComplete] in
/-- The newest actual source time of each endpoint tape lies inside its observation interval. -/
theorem row_zero_outside (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure,
      ¬(0 < s ∧ (s : ℝ) < T) →
        GivenChronologicalRows.row D basis n (J n T hT x y) s = 0 := by
  let q := J n T hT x y
  let raw := fun w : Fin (n+1) → ℝ × X ↦
    WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y) β (n+1) w T x
  have hraw : (WhiteHeatTensor.equivalence μ (n+1) q.val : (Fin (n+1) → ℝ × X) → ℝ)
      =ᵐ[Q (n+1)] raw := by
    have he := WhiteHeatTensor.ofMemLp_ae μ (n+1) (FundamentalKernel.ordered p β T x y)
      (FundamentalWhiteTensor.memLp_ordered μ p β heat r C hr hr1 hC.le ub (n+1) T hT x y)
    exact he.trans (Eventually.of_forall (FundamentalKernel.ordered_eq_chain p β y (n+1) T x))
  have hs := WhitePhysicalRowSections.sections_of_tensor_ae μ D basis n q hraw
  have ha : ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z : X × (Fin n → ℝ × X) ↦ if 0<s ∧ s<T then
        β*p (T-s) x z.1*WhiteHeatChainRecursion.chain p (fun a v ↦ p a v y) β n z.2 s z.1 else 0)
      =ᵐ[μ.prod (Q n)]
        (WhiteChronologicalRows.value μ D basis n (GivenChronologicalRows.row D basis n q s.toNNReal)) := by
    filter_upwards [hs] with s hs
    filter_upwards [hs] with w hw
    exact (WhiteHeatChronologicalRows.chain_lastSplit_symm p (fun a v ↦ p a v y) β n (s,w) T x).symm.trans hw
  exact WhiteHeatRowSupport.nn_support_of_real _ T
    (WhiteHeatRowSupport.zero_of_sections TemporalNoise.timeMeasure (μ.prod (Q n))
      (WhiteChronologicalRows.value μ D basis n) _ (fun s ↦ 0<s ∧ s<T) _ ha)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each actual white endpoint coefficient is measurable in its original terminal interval. -/
theorem term_past (T : ℝ) (hT : 0 < T) (x y : X) (n : ℕ) :
    Measurable[D.filtration T.toNNReal] (I n T hT x y) := by
  cases n with
  | zero =>
    apply PredictableIntegralSupport.measurable_of_aestronglyMeasurable D T.toNNReal
    exact (aestronglyMeasurable_const (b := p T x y)).congr
      (FundamentalWhiteZero.integral_zero_ae μ p β heat r C hr hr1 hC.le ub
        D basis T hT x y).symm
  | succ n =>
    let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    let q := J n T hT x y
    let u := GivenChronologicalCreation.lift D basis n q
    have he := WhitePredictableSupport.supported_of_sections P
      (GivenChronologicalRows.coefficient D basis n).toContinuousLinearMap
        (fun s ↦ GivenChronologicalRows.row D basis n q s) u.val T.toNNReal
        ((GivenRandomizeSections.lift_sections D basis n q).mono (fun s hs ↦ hs.symm))
        (by
          have h := row_zero_outside μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x y
          filter_upwards [h] with s hs hp
          apply hs
          intro hsi
          apply hp
          exact ⟨hsi.1,by
            apply (NNReal.coe_le_coe).mp
            rw [Real.coe_toNNReal T hT.le]
            exact hsi.2.le⟩)
    have hm := PredictableIntegralSupport.measurable_integral D basis T.toNNReal u he
    have hi := GivenChronologicalCreation.integral_lift_multiple D basis n q
    change GivenChronologicalCreation.integral D basis u =
      MultipleWienerIntegral.integral D basis (n+1) (O (n+1) T hT x y) at hi
    have hf : HilbertSymmetrization.projection (WhiteNoiseSpace.Space μ) (n+1)
        (O (n+1) T hT x y) = F (n+1) T hT x y := by
      apply Subtype.ext
      rfl
    rw [hi,MultipleWienerIntegral.integral,ContinuousLinearMap.comp_apply,hf] at hm
    unfold FundamentalWhiteNorm.term
    set_option backward.isDefEq.respectTransparency true in
      set_option backward.isDefEq.respectTransparency.types true in
        with_reducible exact hm

include hdw hl in
theorem value_past (T : ℝ) (hT : 0 < T) (x y : X) :
    AEStronglyMeasurable[D.filtration T.toNNReal]
      (FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y) P := by
  let M := lpMeas ℝ ℝ (D.filtration T.toNNReal) 2 P
  change FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y ∈ M
  apply (isClosed_aestronglyMeasurable (D.filtration.le T.toNNReal)).mem_of_tendsto
    (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T hT x y)
  apply Eventually.of_forall
  intro S
  apply M.sum_mem
  intro n _
  have hm := term_past μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y n
  exact hm.stronglyMeasurable.aestronglyMeasurable

variable [BorelSpace X] [SecondCountableTopology X]

include hdw hl in
theorem field_measurable (a : FundamentalWhiteJoint.Parameter X) :
    Measurable[PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo 0 a.val.1)) P]
      (fun ω ↦ FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis (a,ω)) := by
  have he := InitialIntervalNoise.augment_initial_eq_filtration D a.val.1.toNNReal
  rw [Real.coe_toNNReal a.val.1 a.property.le] at he
  rw [he]
  exact PredictableIntegralSupport.measurable_of_aestronglyMeasurable D a.val.1.toNNReal _
    ((value_past μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a.val.1 a.property
      a.val.2.1 a.val.2.2).congr
      (FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis a).symm)

end BCCK.FundamentalWhitePast
