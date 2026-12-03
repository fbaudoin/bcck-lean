module

public import BCCK.RieszHeatSmoothing
public import BCCK.IsometricTemporalSeparation
public import BCCK.TemporalTensorSmoothing
public import BCCK.FiniteSpatialHeatProduct
public import BCCK.RieszProductCutoffs

/-! # Actual finite product heat integrals under the original Riesz potential reading

On EVERY completed original temporal tensor, slotwise Riesz heat becomes the
literal product heat integral under its CANONICAL signed-potential realization.
Absolute convergence is derived. This reading is generally a proper isometric
image in physical L²: it is neither onto nor identified with a raw test.

The raw-test adapter uses only actual signed-potential product-L² membership
and a.e. FULL spatial admissibility. Its existing covariance equivalence uses
genuine source cutoffs; no global absolute covariance energy or new realization
is supplied. The formula acts on the actual product potential, not raw Φ.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.RieszPhysicalHeatSmoothing
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (ε : ℝ≥0) (hε : 0 < ε)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu ε
local notation "L" => HeatL2Operator.atTime μ p k.measurable k.nonneg k.mass k.symmetric
  r C hu ε (NNReal.coe_pos.mpr hε)
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "F" => TemporalTensorRealization.equivalence H
local notation "E" => IsometricTemporalSeparation.spatial μ J
local notation "R" => IsometricTemporalSeparation.separated μ J
local notation "Kε" => FiniteSpatialHeatProduct.kernel (p ε)
local notation "A" => FiniteSpatialHeatProduct.operator μ (p ε)
  (k.measurable.comp (measurable_const.prodMk measurable_id)) (k.nonneg ε (NNReal.coe_pos.mpr hε))
  (k.mass ε (NNReal.coe_pos.mpr hε)) (k.symmetric ε) (C * (ε : ℝ) ^ (-r))
  (hu ε (NNReal.coe_pos.mpr hε))

/-- The CANONICAL completed Riesz realization intertwines genuine original heat. -/
theorem spatial_intertwining (v : H) : J (S v) = L (J v) := by
  rw [RieszSobolevHeat.realization_operator,
    HeatL2Decay.evolution_of_pos μ p k.measurable k.nonneg k.mass k.symmetric r C hu
      (NNReal.coe_pos.mpr hε)]

/-- Actual pure density gives spatial heat intertwining on EVERY completed tensor. -/
theorem tensor_intertwining (n : ℕ) (v : HilbertPower H n) :
    E n (TensorContractionPower.operator S n v) = A n (E n v) := by
  let W := FiniteProductL2Tensor.equivalence μ n
  have he := continuousLinearMap_ext_pure H
    ((E n).toContinuousLinearMap.comp (TensorContractionPower.operator S n))
    ((A n).comp (E n).toContinuousLinearMap) (fun f ↦ by
      change W (HilbertTensorTransport.completedMap J n
        (TensorContractionPower.operator S n (pureHilbert H f))) =
        A n (W (HilbertTensorTransport.completedMap J n (pureHilbert H f)))
      rw [TensorContractionPower.operator_pure,HilbertTensorTransport.completedMap_pure,
        HilbertTensorTransport.completedMap_pure]
      rw [FiniteSpatialHeatProduct.commutes_pure]
      exact congrArg (fun g : Fin n → Lp ℝ 2 μ ↦ W (pureHilbert (Lp ℝ 2 μ) g))
        (funext (fun i ↦ spatial_intertwining μ γ p k r C hu ε hε (f i))))
  exact congrArg (fun B ↦ B v) he

/-- Slotwise smoothing of the original temporal Riesz space, with no new completion. -/
def operator (n : ℕ) : HilbertPower T n →L[ℝ] HilbertPower T n :=
  TensorContractionPower.operator (RieszHeatSmoothing.temporal μ γ p k r C hu ε) n

include hε in
/-- Every original completed tensor retains the literal product heat section formula. -/
theorem physical_ae (n : ℕ) (u : HilbertPower T n) :
    ∀ᵐ a ∂TM n, ∀ᵐ x ∂PX n,
      R n (operator μ γ p k r C hu ε n u) (a,x) =
        ∫ y, Kε n x y * R n u (a,y) ∂PX n := by
  have htime := TemporalTensorSmoothing.action_ae S n (F n u)
  rw [← TemporalTensorSmoothing.equiv S n u] at htime
  filter_upwards [IsometricTemporalSeparation.separated_sections μ J n
      (operator μ γ p k r C hu ε n u),
    IsometricTemporalSeparation.separated_sections μ J n u,htime] with a hSM hU hA
  change F n (operator μ γ p k r C hu ε n u) a =
    TensorContractionPower.operator S n (F n u a) at hA
  have he := (congrArg (E n) hA).trans
    (tensor_intertwining μ γ p k r C hu ε hε n (F n u a))
  rw [he] at hSM
  filter_upwards [hSM,FiniteSpatialHeatProduct.operator_ae μ (p ε)
    (k.measurable.comp (measurable_const.prodMk measurable_id))
    (k.nonneg ε (NNReal.coe_pos.mpr hε)) (k.mass ε (NNReal.coe_pos.mpr hε))
    (k.symmetric ε) (C * (ε : ℝ) ^ (-r)) (hu ε (NNReal.coe_pos.mpr hε)) n
    (E n (F n u a))] with x hS hx
  refine hS.trans (hx.trans ?_)
  apply integral_congr_ae
  filter_upwards [hU] with y hy
  rw [hy]

include r C hu hε in
/-- The product heat integral of the canonical reading is absolutely convergent at every x. -/
theorem physical_integrable (n : ℕ) (u : HilbertPower T n) :
    ∀ᵐ a ∂TM n, ∀ x : Fin n → X,
      Integrable (fun y ↦ Kε n x y * R n u (a,y)) (PX n) := by
  filter_upwards [IsometricTemporalSeparation.separated_sections μ J n u] with a ha
  intro x
  have hi := HeatL2Operator.integrable_action_row (PX n) (Kε n)
    (FiniteSpatialHeatProduct.measurable_kernel (p ε)
      (k.measurable.comp (measurable_const.prodMk measurable_id)) n)
    (FiniteSpatialHeatProduct.nonneg_kernel (p ε) (k.nonneg ε (NNReal.coe_pos.mpr hε)) n)
    (FiniteSpatialHeatProduct.mass_kernel μ (p ε) (k.mass ε (NNReal.coe_pos.mpr hε)) n)
    ((C * (ε : ℝ) ^ (-r)) ^ n)
    (FiniteSpatialHeatProduct.upper_kernel (p ε) (k.nonneg ε (NNReal.coe_pos.mpr hε))
      (C * (ε : ℝ) ^ (-r)) (hu ε (NNReal.coe_pos.mpr hε)) n)
    (Lp.memLp (E n (F n u a))) x
  exact hi.congr (ha.symm.mono (fun y hy ↦ congrArg (Kε n x y * ·) hy))

include hε in
/-- An actual representative of the canonical potential retains the exact integral formula. -/
theorem physical_raw_ae (n : ℕ) (u : HilbertPower T n)
    (g : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hg : R n u =ᵐ[(TM n).prod (PX n)] g) :
    ∀ᵐ a ∂TM n, ∀ᵐ x ∂PX n,
      R n (operator μ γ p k r C hu ε n u) (a,x) =
        ∫ y, Kε n x y * g (a,y) ∂PX n := by
  filter_upwards [physical_ae μ γ p k r C hu ε hε n u,
    Measure.ae_ae_eq_curry_of_prod hg] with a ha hg
  filter_upwards [ha] with x hx
  refine hx.trans ?_
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  exact congrArg (Kε n x y * ·) hy
end BCCK.RieszPhysicalHeatSmoothing

namespace BCCK.RieszPhysicalHeatSmoothing
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hγ : 0 < γ) (h2γr : 2*γ < r)
local notation "hK" => RieszKernel.measurable γ p k.measurable
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "hFK" => FiniteFactorKernel.measurable_kernel hK
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "hadmS" => RieszProductCutoffs.admissible_cutoff μ p k.measurable k.nonneg
  k.mass r C hu k.symmetric k.chapman γ hγ h2γr
local notation "E" => CovarianceTemporalTensor.equivalence μ hK (spanningSets μ)
  (measurableSet_spanningSets μ) hadmS (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "R" => IsometricTemporalSeparation.separated μ J

/-- The original full covariance tensor class of a weakly admissible joint raw test. -/
def ofPotential (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : MemLp (AdmissibleJointFields.physical (PX n) (K := FK n) Φ)
      2 ((TM n).prod (PX n))) : HilbertPower T n :=
  (E n).symm (AdmissibleJointFields.field (TM n) (PX n) (hFK n) Φ hΦ)

include hγ h2γr in
/-- The weak raw-test class retains its ACTUAL signed product potential exactly. -/
theorem ofPotential_realization (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : MemLp (AdmissibleJointFields.physical (PX n) (K := FK n) Φ)
      2 ((TM n).prod (PX n)))
    (hadm : ∀ᵐ a ∂TM n, AdmissibleTests.Admissible (PX n) (FK n) (fun y ↦ Φ (a,y))) :
    R n (ofPotential μ γ p k r C hu hγ h2γr n Φ hΦ) =
      hΦ.toLp (AdmissibleJointFields.physical (PX n) (K := FK n) Φ) := by
  change IsometricTemporalSeparation.separated μ
    (SobolevCompletion.realization (AdmissiblePotential.transform μ hK)) n _ = _
  rw [IsometricTemporalSeparation.separated_eq_covariance μ hK (spanningSets μ)
    (measurableSet_spanningSets μ) hadmS (RieszProductCutoffs.eventually_mem_cutoff μ)]
  change HilbertFieldRealization.product (TM n) (PX n)
    (AdmissibleJointFields.spatial (PX n) (hFK n))
    (E n (ofPotential μ γ p k r C hu hγ h2γr n Φ hΦ)) = _
  rw [ofPotential,(E n).apply_symm_apply]
  exact AdmissibleJointFields.field_realization (TM n) (PX n) (hFK n) hΦ hadm

include hγ h2γr in
/-- Actual raw-test smoothing has the literal heat integral of its signed product potential. -/
theorem physical_ofPotential_ae (ε : ℝ≥0) (hε : 0 < ε) (n : ℕ)
    (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : MemLp (AdmissibleJointFields.physical (PX n) (K := FK n) Φ)
      2 ((TM n).prod (PX n)))
    (hadm : ∀ᵐ a ∂TM n, AdmissibleTests.Admissible (PX n) (FK n) (fun y ↦ Φ (a,y))) :
    ∀ᵐ a ∂TM n, ∀ᵐ x ∂PX n,
      R n (operator μ γ p k r C hu ε n
        (ofPotential μ γ p k r C hu hγ h2γr n Φ hΦ)) (a,x) =
      ∫ y, FiniteSpatialHeatProduct.kernel (p ε) n x y *
        AdmissibleJointFields.physical (PX n) (K := FK n) Φ (a,y) ∂PX n := by
  apply physical_raw_ae μ γ p k r C hu ε hε n _ _
  rw [ofPotential_realization μ γ p k r C hu hγ h2γr n Φ hΦ hadm]
  exact hΦ.coeFn_toLp
include k r C hu hγ h2γr in
/-- The weak raw-test product potential has genuinely absolutely convergent heat sections. -/
theorem potential_heat_integrable (ε : ℝ≥0) (hε : 0 < ε) (n : ℕ)
    (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : MemLp (AdmissibleJointFields.physical (PX n) (K := FK n) Φ)
      2 ((TM n).prod (PX n)))
    (hadm : ∀ᵐ a ∂TM n, AdmissibleTests.Admissible (PX n) (FK n) (fun y ↦ Φ (a,y))) :
    ∀ᵐ a ∂TM n, ∀ x : Fin n → X,
      Integrable (fun y ↦ FiniteSpatialHeatProduct.kernel (p ε) n x y *
        AdmissibleJointFields.physical (PX n) (K := FK n) Φ (a,y)) (PX n) := by
  have he : R n (ofPotential μ γ p k r C hu hγ h2γr n Φ hΦ) =ᵐ[(TM n).prod (PX n)]
      AdmissibleJointFields.physical (PX n) (K := FK n) Φ := by
    rw [ofPotential_realization μ γ p k r C hu hγ h2γr n Φ hΦ hadm]
    exact hΦ.coeFn_toLp
  filter_upwards [physical_integrable μ γ p k r C hu ε hε n
      (ofPotential μ γ p k r C hu hγ h2γr n Φ hΦ),
    Measure.ae_ae_eq_curry_of_prod he] with a ha he
  intro x
  exact (ha x).congr (he.mono (fun y hy ↦ congrArg
    (FiniteSpatialHeatProduct.kernel (p ε) n x y * ·) hy))
end BCCK.RieszPhysicalHeatSmoothing
