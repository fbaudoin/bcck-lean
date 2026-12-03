module

public import BCCK.RieszRegularizedMildField
public import BCCK.WienerSmoothingEnergy
public import BCCK.L2ScalarRepresentativeEnergy
public import BCCK.ColoredChaosConvolution

/-! # The genuine original scalar integrand of the regularized colored field -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace BCCK.RieszRegularizedScalarTerm

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable))) (ε : ℝ≥0)

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => Measure.prod Time P
local notation "F" => RieszRegularizedMildField.field μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis ε
local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "RK" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p k.measurable

/-- The joint regularized coefficient in the coordinates of the original integral. -/
def coefficient (q : (ℝ × Ω) × X) : ℝ := F ((q.1.1,q.2),q.1.2)
local notation "U" => coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε

theorem measurable_coefficient : Measurable U :=
  (RieszRegularizedMildField.measurable_field μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε).comp (by fun_prop)

/-- The original finite-window second moment also bounds the regularized field. -/
theorem finite_window (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc (0:ℝ) T, ∀ y : X,
      Integrable (fun ω ↦ |U ((s,ω),y)| ^ (2 : ℝ)) P ∧
      (∫ ω, |U ((s,ω),y)| ^ (2 : ℝ) ∂P) ≤ M := by
  obtain ⟨M,hM,hBnd⟩ := ColoredChaosConvolution.finite_window μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis T 2 le_rfl
  refine ⟨M,hM,?_⟩
  intro s hs y
  have hV := RieszRegularizedMildField.field_ae μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε s hs.1 y
  have hOld := ColoredChaosConvolution.coefficient_ae μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis s hs.1 y
  have hv := L2ScalarRepresentativeEnergy.integrable_and_eq _ _ hV
  have hw := L2ScalarRepresentativeEnergy.integrable_and_eq _ _ hOld
  have hn := WienerSmoothingLimit.norm_value_le D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu)
    (Kers s hs.1 y) (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis s hs.1 y)
    ε _ (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
      D basis s hs.1 y)
  exact ⟨hv.1, hv.2.le.trans ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (hw.2.ge.trans (hBnd s hs y).2))⟩

theorem adapted_coefficient (T : ℝ≥0) :
    ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply ae_of_all
  intro y
  have hf := RieszRegularizedMildField.adapted_field μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε y s.toNNReal
  change Measurable[D.filtration s.toNNReal] (fun ω ↦ F (((↑s.toNNReal : ℝ),y),ω)) at hf
  rw [Real.coe_toNNReal _ hs.1.le] at hf
  exact hf.aestronglyMeasurable

/-- Original source scalar field, jointly measurable and admissible before smoothing. -/
def term (T : ℝ≥0) (x : X) : ColoredScalarTerms.Term μ (K := RK) hK D :=
  let h := Classical.choose_spec (finite_window μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε T)
  LocalWeightedTerms.Colored.term μ (K := RK) hK D T
    (AdditiveHeatConvolution.kernel p T x) (AdditiveHeatConvolution.measurable_kernel p k.measurable T x)
    U (measurable_coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε)
    2 _ le_rfl h.1 (fun s hs y ↦ (h.2 s hs y).1) (fun s hs y ↦ (h.2 s hs y).2)
    (adapted_coefficient μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε T)
    (ColoredChaosConvolution.energy_finite μ p k r C hu γ hγ hγr hC hD T x)

local notation "E" => term μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε

theorem term_field (T : ℝ≥0) (x : X) :
    (E T x).field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U := rfl

/-- The original scalar term uses the same precise signed-potential cutoff. -/
theorem physical_scaled_eq (T : ℝ≥0) (x : X) (q : (ℝ≥0 × Ω) × X) :
    β * ColoredScalarTerms.physical (E T x) q =
      if 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < T then
        ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β ((T:ℝ)-(q.1.1:ℝ)) x q.2 y *
          F (((q.1.1:ℝ),y),q.1.2) ∂μ
      else 0 := by
  change β * (if 0 < q.1.1 ∧ q.1.1 ≤ T then
      ∫ y, (RK q.2 y).toReal *
        (AdditiveHeatConvolution.kernel p T x ((q.1.1:ℝ),y) * U (((q.1.1:ℝ),q.1.2),y)) ∂μ
      else 0) = _
  by_cases hs : 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < T
  · have hn : 0 < q.1.1 ∧ q.1.1 ≤ T :=
      ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2.le⟩
    simp only [ite_eq_left hn, AdditiveHeatConvolution.kernel, Set.mem_Ioo, ite_eq_left hs]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y ↦ by
      dsimp only [ColoredHeatPriorPotential.spatialWeight, coefficient]
      ring)
  · simp only [ite_eq_right hs]
    by_cases hn : 0 < q.1.1 ∧ q.1.1 ≤ T
    · simp only [ite_eq_left hn, AdditiveHeatConvolution.kernel, Set.mem_Ioo, ite_eq_right hs,
        zero_mul, integral_zero, mul_zero]
    · simp only [ite_eq_right hn, mul_zero]

local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "B" => RieszRegularizedMildCreation.coefficient μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis ε

/-- The finite coefficient in the mild equation is exactly the target of the
literal original colored scalar term, with the source coupling. -/
theorem coefficient_eq_smul_target (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X) :
    B (t:ℝ) ht x = β • ColoredScalarTerms.target basis (E t x) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let M := HilbertFieldRealization.product ν μ J
  apply Subtype.ext
  apply M.injective
  apply Lp.ext
  have hB := RieszRegularizedMildField.coefficient_physical μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε (t:ℝ) ht x
  refine hB.trans ?_
  let v : Lp (RieszSobolev.Sobolev μ γ p k.measurable) 2 ν :=
    (ColoredScalarTerms.target basis (E t x)).val
  change _ =ᵐ[Measure.prod ν μ] M (β • v)
  rw [M.map_smul β v]
  filter_upwards [ColoredScalarTerms.target_ae basis (E t x), Lp.coeFn_smul β (M v)] with q hq hsm
  change M v q = ColoredScalarTerms.physical (E t x) q at hq
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  exact (physical_scaled_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε t x q).symm.trans
    ((congrArg (fun a : ℝ ↦ β * a) hq).symm.trans hsm.symm)

local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu (ε : ℝ)

/-- The regularized equation uses precisely the original scalar term before the
deterministic spatial heat map is applied inside the original Itô integral. -/
theorem mild_ae_scalar (t : ℝ≥0) (ht : 0 < (t:ℝ)) (x : X) :
    (fun ω ↦ F (((t:ℝ),x),ω)) =ᵐ[P] fun ω ↦ HeatInitialProfile.value μ p u₀ t x +
      ChronologicalRegularizedCreation.atTime D basis S t (β • ColoredScalarTerms.target basis (E t x)) ω := by
  have he := RieszRegularizedMildField.mild_ae μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε (t:ℝ) ht x
  rw [Real.toNNReal_coe, coefficient_eq_smul_target μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε t ht x] at he
  exact he

end BCCK.RieszRegularizedScalarTerm
