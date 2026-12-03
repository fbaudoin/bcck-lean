module
public import BCCK.FundamentalWhitePast
public import BCCK.FundamentalWhiteMean
public import BCCK.ShiftedIntervalSigma
public import BCCK.IsonormalCommonLaw

/-! # The original jointly measurable white endpoint sum on a deterministic interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalWhiteInterval
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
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


local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "Aug" => fun A ↦ PAM.IndependenceCompletion.augment (D.supportedSigma A) P

/-- The actual original white field with observation start a and positive duration. -/
def field (a : ℝ) (ha : 0 ≤ a) : Parameter X × Ω → ℝ :=
  FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu (Shift a ha) basis

local notation "Z" => field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

theorem measurable_field (a : ℝ) (ha : 0 ≤ a) : Measurable (Z a ha) :=
  FundamentalWhiteJoint.measurable_field p β μ heat r dw c C hdw hc hC hr hr1 hl hu (Shift a ha) basis

/-- At every endpoint pair the original shifted field belongs to the actual interval information. -/
theorem interval_measurable (a : ℝ) (ha : 0 ≤ a) (b : Parameter X) :
    Measurable[Aug (Ioo a (a+b.val.1))] (fun ω ↦ Z a ha (b,ω)) := by
  have h := FundamentalWhitePast.field_measurable μ p heat β r dw c C hdw hc hC
    hr hr1 hl hu (Shift a ha) basis b
  exact h.mono (ShiftedIntervalSigma.augmented_le D a ha b.val.1) le_rfl

/-- Every family of pairwise disjoint intervals has independent actual endpoint fields. -/
theorem independent {J : Type*} (a T : J → ℝ) (ha : ∀ j, 0 ≤ a j) (hT : ∀ j, 0 < T j)
    (hdis : Pairwise (fun j k ↦ Disjoint (Ioo (a j) (a j+T j)) (Ioo (a k) (a k+T k)))) :
    iIndepFun (fun j ω (b : X × X) ↦ Z (a j) (ha j) (⟨(T j,b),hT j⟩,ω)) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply iIndep_of_iIndep_of_le (OriginalIntervalIndependence.iIndep_augmented D
    (fun j ↦ Ioo (a j) (a j+T j)) (fun _ ↦ measurableSet_Ioo) hdis)
  intro j
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro b
  exact (interval_measurable μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    (a j) (ha j) ⟨(T j,b),hT j⟩).comap_le

/-- Stationarity holds for the full product-coordinate law of the actual white endpoint field. -/
theorem stationary (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    IdentDistrib
      (fun ω (b : X × X) ↦ FundamentalWhiteJoint.field p β μ heat r dw c C
        hdw hc hC hr hr1 hl hu D basis (⟨(T,b),hT⟩,ω))
      (fun ω (b : X × X) ↦ Z a ha (⟨(T,b),hT⟩,ω)) P P := by
  let e := TemporalExtension.shift (H := Lp ℝ 2 μ) a ha
  let D' := Shift a ha
  let V := fun (d : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (b : X × X) ↦
    FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu d basis T hT b.1 b.2
  have hs (b : X × X) : (V D b,V D' b) ∈ IsonormalCommonLaw.space D e := by
    let K := fun n ↦ FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le
      (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu) n T hT b.1 b.2
    exact IsonormalCommonLaw.series_pair_mem D e basis K _ _
      (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
        D basis T hT b.1 b.2)
      (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
        D' basis T hT b.1 b.2)
  refine IsonormalCommonLaw.joint_law_versions D e (V D) (V D') hs _ _ ?_ ?_ ?_ ?_
  · intro b
    exact (FundamentalWhiteJoint.measurable_field p β μ heat r dw c C hdw hc hC
      hr hr1 hl hu D basis).comp (measurable_const.prodMk measurable_id)
  · intro b
    exact (measurable_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha).comp
      (measurable_const.prodMk measurable_id)
  · intro b
    exact FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis
      ⟨(T,b),hT⟩
  · intro b
    exact FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D' basis
      ⟨(T,b),hT⟩

theorem mean (a : ℝ) (ha : 0 ≤ a) (b : Parameter X) :
    (∫ ω, Z a ha (b,ω) ∂P) = p b.val.1 b.val.2.1 b.val.2.2 :=
  FundamentalWhiteMean.mean_field μ p heat β r dw c C hdw hc hC hr hr1 hl hu
    (Shift a ha) basis b

local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The same structural moment majorant holds simultaneously for all deterministic starts. -/
theorem moment (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ b : Parameter X,
      MemLp (fun ω ↦ Z a ha (b,ω)) (ENNReal.ofReal q) P ∧
      lpNorm (fun ω ↦ Z a ha (b,ω)) (ENNReal.ofReal q) P ≤
        A*Real.exp (E*b.val.1)*p (σ*b.val.1) b.val.2.1 b.val.2.2 := by
  obtain ⟨A,E,hA,hE,h⟩ := FundamentalWhiteSum.lpNorm_value μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a ha b
  let T := b.val.1
  let z := b.val.2
  have hL := (stationary μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha
    T b.property).comp (measurable_pi_apply z)
  have he := FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis b
  have hv := h T b.property z.1 z.2
  refine ⟨hL.memLp_snd (hv.1.ae_eq he.symm),?_⟩
  have hn := (hL.eLpNorm_eq (ENNReal.ofReal q)).symm.trans
    (eLpNorm_congr_ae he)
  exact (congrArg ENNReal.toReal hn).le.trans hv.2

end BCCK.FundamentalWhiteInterval
