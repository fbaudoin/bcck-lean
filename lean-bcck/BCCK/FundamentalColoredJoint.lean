module
public import BCCK.FundamentalColoredSum
public import BCCK.CovarianceTemporalPhysical
public import BCCK.FundamentalWhiteJoint

/-! # Joint original-sample representatives of the colored endpoint sum -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredJoint
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
open PAM.OrderedWienerTensor
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))


local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "S" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "H" => TemporalNoise.Space S
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "RK" => RieszKernel.kernel γ p
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hU heat.symmetric heat.chapman γ hγ h2γr
local notation "Test" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "I" => FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "V" => FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem stronglyMeasurable_ordered (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ Vect n (Test n a.val.1 a.property a.val.2.1 a.val.2.2)) := by
  let Φ := fun q : Parameter X × ((Fin n → ℝ) × (Fin n → X)) ↦
    FundamentalColoredTensor.raw p β n q.1.val.1 q.1.val.2.1 q.1.val.2.2 q.2
  have hΦ : Measurable Φ := by
    simp_rw [Φ,FundamentalColoredTensor.raw,ColoredHeatChainMeasure.separatedChain,
      ← FundamentalKernel.ordered_eq_chain]
    have h : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
        fun i : Fin n ↦ (q.1 i,q.2 i)) := Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (FundamentalWhiteJoint.measurable_ordered p β heat.measurable n).comp
      (measurable_subtype_coe.prodMap h)
  have hfin (a : Parameter X) : AdmissibleJointFields.energy (TM n) (PX n)
      (K := FiniteFactorKernel.kernel (K := RK) n) (fun q ↦ Φ (a,q)) < ⊤ :=
    (Test n a.val.1 a.property a.val.2.1 a.val.2.2).property.2
  let : IsSeparable ((TM n).prod (PX n)) := inferInstance
  exact CovarianceTemporalPhysical.stronglyMeasurable_family μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n Φ hΦ hfin

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem stronglyMeasurable_term (n : ℕ) : StronglyMeasurable
    (fun a : Parameter X ↦ I n a.val.1 a.property a.val.2.1 a.val.2.2) := by
  have hs := stronglyMeasurable_ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu n
  let M := MultipleWienerIntegral.integral D basis n
  have hm := M.continuous.comp_stronglyMeasurable hs
  have hE : (fun a : Parameter X ↦ I n a.val.1 a.property a.val.2.1 a.val.2.2) =
      fun a ↦ M (Vect n (Test n a.val.1 a.property a.val.2.1 a.val.2.2)) := by
    funext a
    rw [FundamentalColoredWiener.term]
    exact (MultipleWienerIntegral.integral_symmetric D basis n _).symm.trans
      (MultipleWienerIntegral.integral_average D basis n _)
  rw [hE]
  exact hm

include hdw hl in
theorem stronglyMeasurable_value : StronglyMeasurable
    (fun a : Parameter X ↦ V a.val.1 a.property a.val.2.1 a.val.2.2) := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n (a : Parameter X) ↦
      ∑ k ∈ Finset.range n, I k a.val.1 a.property a.val.2.1 a.val.2.2) atTop
  · intro n
    simpa only [Finset.sum_apply] using Finset.stronglyMeasurable_fun_sum (Finset.range n)
      (fun k _ ↦ stronglyMeasurable_term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis k)
  · apply tendsto_pi_nhds.mpr
    intro a
    exact (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis a.val.1 a.property a.val.2.1 a.val.2.2).tendsto_sum_nat

/-- The actual jointly measurable original-sample colored endpoint field. -/
def field : Parameter X × Ω → ℝ :=
  JointLpVersion.version P _
    (stronglyMeasurable_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis)

local notation "Z" => field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem measurable_field : Measurable Z := JointLpVersion.measurable_version P _ _

theorem field_ae (a : Parameter X) :
    (fun ω ↦ Z (a,ω)) =ᵐ[P] V a.val.1 a.property a.val.2.1 a.val.2.2 :=
  JointLpVersion.version_ae P _ _ a

end BCCK.FundamentalColoredJoint
