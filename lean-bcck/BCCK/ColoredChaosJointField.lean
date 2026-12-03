module

public import BCCK.ColoredSourceChaosSum
public import BCCK.CovarianceTemporalPhysical
public import BCCK.JointLpVersion

/-! # Actual jointly measurable original colored heat-chaos fields

The original raw finite heat kernels give strongly measurable completed
classes through their joint signed potentials. The true series and each
coefficient have versions on the unchanged original noise.
-/

@[expose] public section
open MeasureTheory UniformSpace Filter
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredChaosJointField
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "v₀" => HeatInitialProfile.value μ p u₀

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis


/-- Original strictly positive terminal times and spatial points. -/
abbrev Parameter (X : Type*) := {q : ℝ × X // 0 < q.1}

local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p k.measurable k.nonneg
  k.mass r C hu k.symmetric k.chapman γ hγ hγr
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "kk" => ColoredHeatKernel.tensor μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β

set_option maxHeartbeats 700000 in
/-- The genuine symmetric kernel is strongly measurable in its original terminal parameters. -/
theorem stronglyMeasurable_kernel (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ kk n a.val.1 a.property a.val.2) := by
  let m := n+1
  let Φ (q : Parameter X × ((Fin m → ℝ) × (Fin m → X))) :=
    ColoredHeatKernel.rawKernel μ p u₀ β n q.1.val.1 q.1.val.2 q.2
  have hΦ : Measurable Φ := by
    change Measurable (fun q : Parameter X × ((Fin m → ℝ) × (Fin m → X)) ↦
      HeatChaosKernel.kernel p v₀ β n q.2.1 q.2.2 q.1.val.1 q.1.val.2)
    exact (HeatChaosKernelMeasurable.measurable_kernel p v₀ β k.measurable
      (HeatInitialProfile.measurable_value μ p k.measurable u₀ h₀) n).comp
        (measurable_subtype_coe.prodMap (show Measurable (fun q : (Fin m → ℝ) × (Fin m → X) ↦
          fun i ↦ (q.1 i,q.2 i)) by fun_prop))
  have hfin (a : Parameter X) : AdmissibleJointFields.energy (TM m) (PX m) (K := FK m)
      (fun q ↦ Φ (a,q)) < ∞ :=
    (ColoredHeatKernel.kernel_mem μ p k.measurable k.nonneg k.mass k.symmetric k.chapman r C hu
      γ hγ hγr hC hD u₀ h₀ hb β n a.val.1 a.property a.val.2).2
  let : IsSeparable ((TM m).prod (PX m)) := inferInstance
  exact CovarianceTemporalPhysical.stronglyMeasurable_family μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) m Φ hΦ hfin

/-- Every actual source chaos term is strongly measurable on positive terminal parameters. -/
theorem stronglyMeasurable_term (m : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ I m (Kers a.val.1 a.property a.val.2 m)) := by
  cases m with
  | zero =>
    have hm : Measurable (fun a : Parameter X ↦ v₀ a.val.1 a.val.2) :=
      (HeatInitialProfile.measurable_value μ p k.measurable u₀ h₀).comp measurable_subtype_coe
    have he : (fun a : Parameter X ↦ I 0 (Kers a.val.1 a.property a.val.2 0)) =
        fun a ↦ PAM.OrderedWienerFull.constant D.indexedNoise (v₀ a.val.1 a.val.2) := by
      funext a
      exact HilbertWienerTransport.integral_zero D basis _
    rw [he]
    exact (PAM.OrderedWienerFull.constant D.indexedNoise).continuous.comp_stronglyMeasurable
      hm.stronglyMeasurable
  | succ n =>
    have hs := stronglyMeasurable_kernel μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β n
    have hi := (MultipleWienerIntegral.integral D basis (n+1)).continuous.comp_stronglyMeasurable hs
    have he : (fun a : Parameter X ↦ I (n+1) (Kers a.val.1 a.property a.val.2 (n+1))) =
        (fun a : Parameter X ↦ MultipleWienerIntegral.integral D basis (n+1)
          (kk n a.val.1 a.property a.val.2)) := by
      funext a
      exact (MultipleWienerIntegral.integral_symmetric D basis (n+1)
        (ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable k.nonneg k.mass k.symmetric
          k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β n a.val.1 a.property a.val.2)).symm
    rw [he]
    exact hi

/-- The original individual chaos coefficient has a jointly measurable version at every point. -/
def termField (n : ℕ) : Parameter X × Ω → ℝ :=
  JointLpVersion.version P (fun a : Parameter X ↦ I n (Kers a.val.1 a.property a.val.2 n))
    (stronglyMeasurable_term μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n)

theorem measurable_termField (n : ℕ) :
    Measurable (termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n) :=
  JointLpVersion.measurable_version P _ _

theorem termField_ae (n : ℕ) (a : Parameter X) :
    (fun ω ↦ termField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n (a,ω))
      =ᵐ[P] I n (Kers a.val.1 a.property a.val.2 n) :=
  JointLpVersion.version_ae P _ _ a

/-- The genuine original convergent heat-chaos sum is strongly parameter measurable. -/
theorem stronglyMeasurable_value : StronglyMeasurable
    (fun a : Parameter X ↦ ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis a.val.1 a.property a.val.2) := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n (a : Parameter X) ↦
      ∑ k ∈ Finset.range n, I k (Kers a.val.1 a.property a.val.2 k)) atTop
  · intro n
    simpa only [Finset.sum_apply] using
      Finset.stronglyMeasurable_fun_sum (Finset.range n) (fun m _ ↦
      stronglyMeasurable_term μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis m)
  · apply tendsto_pi_nhds.mpr
    intro a
    exact (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis a.val.1 a.property a.val.2).tendsto_sum_nat

local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "SM" => stronglyMeasurable_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- A jointly measurable original-Ω version of the positive-time original chaos sum. -/
def positiveField : Parameter X × Ω → ℝ :=
  JointLpVersion.version P (fun a : Parameter X ↦ V a.val.1 a.property a.val.2) SM

/-- The original positive-time field is jointly measurable before any SPDE identity. -/
theorem measurable_positiveField : Measurable
    (positiveField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis) :=
  JointLpVersion.measurable_version P _ SM

/-- At EVERY positive parameter the joint field equals the actual original chaos sum AE. -/
theorem positiveField_ae (a : Parameter X) :
    (fun ω ↦ positiveField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (a,ω)) =ᵐ[P]
      V a.val.1 a.property a.val.2 :=
  JointLpVersion.version_ae P _ SM a

/-- The actual original joint field, with the supplied initial representative at time zero. -/
def field (q : (ℝ × X) × Ω) : ℝ :=
  if ht : 0 < q.1.1 then
    positiveField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (⟨q.1,ht⟩,q.2)
  else u₀ q.1.2

/-- The whole original terminal parameter and sample field is jointly measurable. -/
theorem measurable_field : Measurable
    (field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis) := by
  let S : Set ((ℝ × X) × Ω) := {q | 0 < q.1.1}
  have hf : Measurable (fun q : S ↦
      positiveField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (⟨q.val.1,q.property⟩,q.val.2)) :=
    (measurable_positiveField μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis).comp (by fun_prop)
  have hg : Measurable (fun q : (Sᶜ : Set ((ℝ × X) × Ω)) ↦ u₀ q.val.1.2) := h₀.comp (by fun_prop)
  exact hf.dite hg (measurableSet_lt measurable_const measurable_fst.fst)

/-- The actual initial value equals the supplied representative at every point and sample. -/
@[simp] theorem field_zero (x : X) (ω : Ω) :
    field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ((0,x),ω) = u₀ x := by
  simp only [field, lt_self_iff_false, dite_eq_right, not_false_eq_true]

/-- The whole field retains the original chaos sum at every positive terminal point. -/
theorem field_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ((t,x),ω)) =ᵐ[P]
      V t ht x := by
  simpa only [field, dite_eq_left ht] using
    positiveField_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ⟨(t,x),ht⟩

/-- Each positive-time scalar section genuinely belongs to original probability L². -/
theorem memLp_field (t : ℝ) (ht : 0 < t) (x : X) :
    MemLp (fun ω ↦ field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ((t,x),ω))
      2 P :=
  (memLp_congr_ae (field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)).mpr (Lp.memLp (V t ht x))

/-- The actual scalar section class is the SAME original colored heat-chaos sum. -/
theorem toLp_field (t : ℝ) (ht : 0 < t) (x : X) :
    (memLp_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).toLp
      (fun ω ↦ field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ((t,x),ω)) =
        V t ht x := by
  apply Lp.ext
  exact (memLp_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).coeFn_toLp.trans
    (field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)

/-- The jointly measurable original field has exactly the original initial heat mean. -/
theorem expectation_field (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ((t,x),ω) ∂P) =
      v₀ t x :=
  (integral_congr_ae (field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)).trans
      (ColoredSourceChaosSum.expectation_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)

end BCCK.ColoredChaosJointField
