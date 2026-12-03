module
public import BCCK.FundamentalWhiteSum
public import BCCK.JointL2Sections
public import BCCK.JointLpVersion

/-! # Joint original-sample representatives of the white endpoint chaos sum -/
@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped Topology ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalWhiteJoint
open FundamentalKernel FundamentalWhiteNorm
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X]

/-- The literal finite endpoint tape is jointly measurable. -/
theorem measurable_endpoint (n : ℕ) (i : Fin (n+2)) :
    Measurable (fun q : (ℝ × (X × X)) × (Fin n → ℝ × X) ↦ endpoints q.1.1 q.1.2.1 q.1.2.2 q.2 i) := by
  unfold endpoints
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using measurable_fst.fst.prodMk measurable_fst.snd.fst
  · simp_rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa only [Fin.cons_zero] using measurable_const.prodMk measurable_fst.snd.snd
    · simp only [Fin.cons_succ]
      fun_prop

variable (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))

include hp in
theorem measurable_ordered (n : ℕ) :
    Measurable (fun q : (ℝ × (X × X)) × (Fin n → ℝ × X) ↦ ordered p β q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  classical
  have hset : MeasurableSet {q : (ℝ × (X × X)) × (Fin n → ℝ × X) |
      HeatChaosKernel.chronological (fun i ↦ (q.2 i).1) q.1.1} := by
    unfold HeatChaosKernel.chronological StrictMono
    simp only [Set.ofPred_and]
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
        MeasurableSet.iInter (fun (_ : i < j) ↦ measurableSet_lt (by fun_prop) (by fun_prop))))
    · simp only [Set.ofPred_forall, Set.ofPred_and]
      exact MeasurableSet.iInter (fun i ↦
        (measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop)))
  apply Measurable.ite hset _ measurable_const
  apply measurable_const.mul
  unfold pathProduct
  apply Finset.measurable_prod
  intro i _
  have h₁ := measurable_endpoint (X := X) n i.castSucc
  have h₂ := measurable_endpoint (X := X) n i.succ
  exact hp.comp ((h₂.fst.sub h₁.fst).prodMk (h₂.snd.prodMk h₁.snd))

/-- Strictly positive original times and the two original spatial endpoints. -/
abbrev Parameter (X : Type*) := {a : ℝ × (X × X) // 0 < a.1}

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ]
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "H" => WhiteNoiseSpace.Space μ
local notation "ub" => uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "I" => term μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis

/-- Every genuine deterministic endpoint tensor varies strongly measurably. -/
theorem stronglyMeasurable_kernel (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ K n a.val.1 a.property a.val.2.1 a.val.2.2) := by
  let F : Parameter X × (Fin n → ℝ × X) → ℝ := fun w ↦
    ordered p β w.1.val.1 w.1.val.2.1 w.1.val.2.2 w.2
  have hm : Measurable F := (measurable_ordered p β heat.measurable n).comp
    (measurable_subtype_coe.prodMap measurable_id)
  have hF (a : Parameter X) : MemLp (fun w ↦ F (a,w)) 2 (WhiteHeatChainMeasure.tuple μ n) :=
    FundamentalWhiteTensor.memLp_ordered μ p β heat r C hr hr1 hC.le ub n
      a.val.1 a.property a.val.2.1 a.val.2.2
  have hs := JointL2Sections.stronglyMeasurable_section
    (WhiteHeatChainMeasure.tuple μ n) F hm hF
  have ho := (WhiteHeatTensor.equivalence μ n).symm.continuous.comp_stronglyMeasurable hs
  exact (HilbertSymmetrization.projection H n).continuous.comp_stronglyMeasurable ho

theorem stronglyMeasurable_term (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ I n a.val.1 a.property a.val.2.1 a.val.2.2) :=
  (HilbertWienerTransport.integral D basis n).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_kernel p β μ heat r dw c C hc hC hr hr1 hu n)

include hdw hl in
theorem stronglyMeasurable_value : StronglyMeasurable
    (fun a : Parameter X ↦ V a.val.1 a.property a.val.2.1 a.val.2.2) := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n (a : Parameter X) ↦ ∑ k ∈ Finset.range n, I k a.val.1 a.property a.val.2.1 a.val.2.2) atTop
  · intro n
    simpa only [Finset.sum_apply] using Finset.stronglyMeasurable_fun_sum (Finset.range n)
      (fun k _ ↦ stronglyMeasurable_term p β μ heat r dw c C hc hC hr hr1 hu D basis k)
  · apply tendsto_pi_nhds.mpr
    intro a
    exact (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
      a.val.1 a.property a.val.2.1 a.val.2.2).tendsto_sum_nat

/-- The literal original joint white endpoint field at strictly positive duration. -/
def field : Parameter X × Ω → ℝ :=
  JointLpVersion.version P _
    (stronglyMeasurable_value p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis)

local notation "Z" => field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis

theorem measurable_field : Measurable Z :=
  JointLpVersion.measurable_version P _ _

theorem field_ae (a : Parameter X) :
    (fun ω ↦ Z (a,ω)) =ᵐ[P] V a.val.1 a.property a.val.2.1 a.val.2.2 :=
  JointLpVersion.version_ae P _ _ a

end BCCK.FundamentalWhiteJoint
