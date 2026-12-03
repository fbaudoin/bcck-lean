module
public import BCCK.JointL2Sections
public import BCCK.WhiteSourceChaosSum
public import BCCK.MultipleWienerIntegral
/-! # An actual jointly measurable original white heat-chaos field

Literal joint scalar source kernels and genuine all-parameter L² membership
construct strongly measurable original tensor classes. Every actual original
chaos term, and hence its true convergent sum, is strongly parameter measurable.
An original-Ω jointly measurable version represents that sum at EVERY positive
time and spatial point. Time zero is the original supplied initial profile.
Adaptation and the mild stochastic heat identity remain separate obligations.
-/

@[expose] public section
open MeasureTheory UniformSpace Filter
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteChaosJointField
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
local notation "T" => WhiteNoiseSpace.Space μ
local notation "v₀" => HeatInitialProfile.value μ p u₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis


/-- Original strictly positive terminal times and spatial points. -/
abbrev Parameter (X : Type*) := {q : ℝ × X // 0 < q.1}

/-- The actual original source symmetric kernel is strongly parameter measurable. -/
theorem stronglyMeasurable_kernel (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ (WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb n a.val.1 a.property a.val.2).val) := by
  let F : Parameter X × (Fin (n + 1) → ℝ × X) → ℝ := fun q ↦
    WhiteHeatKernelMembership.kernel p v₀ β n q.1.val.1 q.1.val.2 q.2
  have hm : Measurable F :=
    (HeatChaosKernelMeasurable.measurable_kernel p v₀ β hp
      (HeatInitialProfile.measurable_value μ p hp u₀ h₀) n).comp
        (measurable_subtype_coe.prodMap measurable_id)
  have hF (a : Parameter X) : MemLp (fun w ↦ F (a,w)) 2 (WhiteHeatChainMeasure.tuple μ (n+1)) :=
    WhiteHeatKernelSource.memLp_kernel μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb n a.val.1 a.property a.val.2
  let : IsSeparable (WhiteHeatChainMeasure.tuple μ (n+1)) := by
    infer_instance
  have hs := JointL2Sections.stronglyMeasurable_section
    (WhiteHeatChainMeasure.tuple μ (n+1)) F hm hF
  exact (WhiteHeatTensor.equivalence μ (n+1)).symm.continuous.comp_stronglyMeasurable hs

/-- Every actual source chaos term is strongly measurable on positive terminal parameters. -/
theorem stronglyMeasurable_term (k : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ I k (K a.val.1 a.property a.val.2 k)) := by
  cases k with
  | zero =>
    have hm : Measurable (fun a : Parameter X ↦ v₀ a.val.1 a.val.2) :=
      (HeatInitialProfile.measurable_value μ p hp u₀ h₀).comp measurable_subtype_coe
    have he : (fun a : Parameter X ↦ I 0 (K a.val.1 a.property a.val.2 0)) =
        fun a ↦ PAM.OrderedWienerFull.constant D.indexedNoise (v₀ a.val.1 a.val.2) := by
      funext a
      exact HilbertWienerTransport.integral_zero D basis _
    rw [he]
    exact (PAM.OrderedWienerFull.constant D.indexedNoise).continuous.comp_stronglyMeasurable
      hm.stronglyMeasurable
  | succ n =>
    have hs := stronglyMeasurable_kernel μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb n
    have hi := (MultipleWienerIntegral.integral D basis (n+1)).continuous.comp_stronglyMeasurable hs
    simpa only [WhiteSourceChaosSum.kernels, MultipleWienerIntegral.integral_symmetric] using hi

/-- The genuine original convergent heat-chaos sum is strongly parameter measurable. -/
theorem stronglyMeasurable_value : StronglyMeasurable
    (fun a : Parameter X ↦ WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis a.val.1 a.property a.val.2) := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n (a : Parameter X) ↦
      ∑ k ∈ Finset.range n, I k (K a.val.1 a.property a.val.2 k)) atTop
  · intro n
    simpa only [Finset.sum_apply] using
      Finset.stronglyMeasurable_fun_sum (Finset.range n) (fun k _ ↦
      stronglyMeasurable_term μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis k)
  · apply tendsto_pi_nhds.mpr
    intro a
    exact (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis a.val.1 a.property a.val.2).tendsto_sum_nat

local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "SM" => stronglyMeasurable_value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis

/-- A jointly measurable original-Ω version of the positive-time original chaos sum. -/
def positiveField : Parameter X × Ω → ℝ :=
  JointLpVersion.version P (fun a : Parameter X ↦ V a.val.1 a.property a.val.2) SM

/-- The original positive-time field is jointly measurable before any SPDE identity. -/
theorem measurable_positiveField : Measurable
    (positiveField μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis) :=
  JointLpVersion.measurable_version P _ SM

/-- At EVERY positive parameter the joint field equals the actual original chaos sum AE. -/
theorem positiveField_ae (a : Parameter X) :
    (fun ω ↦ positiveField μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis (a,ω)) =ᵐ[P]
      V a.val.1 a.property a.val.2 :=
  JointLpVersion.version_ae P _ SM a

/-- The actual original joint field, with the supplied initial representative at time zero. -/
def field (q : (ℝ × X) × Ω) : ℝ :=
  if ht : 0 < q.1.1 then
    positiveField μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis (⟨q.1,ht⟩,q.2)
  else u₀ q.1.2

/-- The whole original terminal parameter and sample field is jointly measurable. -/
theorem measurable_field : Measurable
    (field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis) := by
  let S : Set ((ℝ × X) × Ω) := {q | 0 < q.1.1}
  have hf : Measurable (fun q : S ↦
      positiveField μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis (⟨q.val.1,q.property⟩,q.val.2)) :=
    (measurable_positiveField μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis).comp (by fun_prop)
  have hg : Measurable (fun q : (Sᶜ : Set ((ℝ × X) × Ω)) ↦ u₀ q.val.1.2) := h₀.comp (by fun_prop)
  exact hf.dite hg (measurableSet_lt measurable_const measurable_fst.fst)

/-- The actual initial value equals the supplied representative at every point and sample. -/
@[simp] theorem field_zero (x : X) (ω : Ω) :
    field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ((0,x),ω) = u₀ x := by
  simp only [field, lt_self_iff_false, dite_eq_right, not_false_eq_true]

/-- The whole field retains the original chaos sum at every positive terminal point. -/
theorem field_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ((t,x),ω)) =ᵐ[P]
      V t ht x := by
  simpa only [field, dite_eq_left ht] using
    positiveField_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ⟨(t,x),ht⟩

/-- Each positive-time scalar section genuinely belongs to original probability L². -/
theorem memLp_field (t : ℝ) (ht : 0 < t) (x : X) :
    MemLp (fun ω ↦ field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ((t,x),ω))
      2 P :=
  (memLp_congr_ae (field_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis t ht x)).mpr (Lp.memLp (V t ht x))

/-- The actual scalar section class is the SAME original white heat-chaos sum. -/
theorem toLp_field (t : ℝ) (ht : 0 < t) (x : X) :
    (memLp_field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x).toLp
      (fun ω ↦ field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ((t,x),ω)) =
        V t ht x := by
  apply Lp.ext
  exact (memLp_field μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis t ht x).coeFn_toLp.trans
    (field_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x)

/-- The jointly measurable original field has exactly the original initial heat mean. -/
theorem expectation_field (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis ((t,x),ω) ∂P) =
      v₀ t x :=
  (integral_congr_ae (field_ae μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis t ht x)).trans
      (WhiteSourceChaosSum.expectation_value μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis t ht x)

end BCCK.WhiteChaosJointField
