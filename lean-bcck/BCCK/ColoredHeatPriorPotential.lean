module
public import BCCK.ColoredHeatPriorFamily
public import BCCK.IsometricTemporalSeparation
public import BCCK.RieszHeatRows
/-! # Actual signed-potential representatives of original colored priors

Every all-order chronological prior retains its literal source signed product
potential, including the genuine scalar zero case. Positive heat smoothing
also derives absolute integrability of the last spatial weight and hence
Bochner integrability of the original weighted chronological prior.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatPriorPotential
open PAM.OrderedWienerTensor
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
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "Prior" => ColoredHeatPriorFamily.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- The literal signed potential of the original raw prior heat chain. -/
def potential (n : ℕ) (s : ℝ) (y : X) (w : Fin n → ℝ × X) : ℝ :=
  AdmissibleJointFields.physical (PX n) (K := FK n)
    (ColoredHeatTensor.raw μ p u₀ β n s y) ((WhiteTupleMeasureSplit.split (X := X) n) w)

include k h₀ in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual signed source prior potential is jointly measurable in all original parameters. -/
theorem measurable_potential (n : ℕ) : Measurable
    (fun q : (ℝ × X) × (Fin n → ℝ × X) ↦
      potential μ p γ u₀ β n q.1.1 q.1.2 q.2) := by
  let F (q : (((ℝ × X) × (Fin n → ℝ × X)) × (Fin n → X))) : ℝ :=
    (FK n (fun i ↦ (q.1.2 i).2) q.2).toReal *
      WhiteHeatChainRecursion.chain p v₀ β n (fun i ↦ ((q.1.2 i).1,q.2 i)) q.1.1.1 q.1.1.2
  have hA : Measurable (fun q : (((ℝ × X) × (Fin n → ℝ × X)) × (Fin n → X)) ↦
      ((fun i ↦ (q.1.2 i).2),q.2)) := by fun_prop
  have hB : Measurable (fun q : (((ℝ × X) × (Fin n → ℝ × X)) × (Fin n → X)) ↦
      (q.1.1,fun i ↦ ((q.1.2 i).1,q.2 i))) := by fun_prop
  have hF : Measurable F :=
    ((FiniteFactorKernel.measurable_kernel hRK n).ennreal_toReal.comp hA).mul
      ((WhiteHeatChainRecursion.measurable_chain p v₀ β k.measurable
        (HeatInitialProfile.measurable_value μ p k.measurable u₀ h₀) n).comp hB)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The proved full-energy spatial realization specialized to the original Riesz completion. -/
abbrev sourcePhysical (n : ℕ) :=
  IsometricTemporalSeparation.physical_ofEnergy_ae μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p k.measurable k.nonneg k.mass
      r C hu k.symmetric k.chapman γ hγ hγr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
/-- The empty spatial product retains the actual initial heat scalar. -/
theorem potential_zero (s : ℝ) (y : X) (w : Fin 0 → ℝ × X) :
    potential μ p γ u₀ β 0 s y w = v₀ s y := by
  simp [potential, AdmissibleJointFields.physical, AdmissiblePotential.potential,
    ColoredHeatTensor.raw, ColoredHeatChainMeasure.separatedChain,
    WhiteHeatChainRecursion.chain, FiniteFactorKernel.kernel_product]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [P.IsComplete] in
/-- Every original chronological prior retains its actual signed product potential. -/
theorem prior_physical (n : ℕ) (s : ℝ) (hs : 0 < s) (y : X) :
    IsometricChronologicalRows.physical μ J n (Prior s hs y n).val
      =ᵐ[WhiteHeatChainMeasure.tuple μ n] potential μ p γ u₀ β n s y := by
  cases n with
  | zero =>
    have h := IsometricChronologicalRows.pure_physical μ J 0
      (fun i : Fin 0 ↦ ElementaryTemporalIntegral.interval
        ((ChronologicalScalarKernel.zeroRectangle H).left i)
        ((ChronologicalScalarKernel.zeroRectangle H).right i)
        ((ChronologicalScalarKernel.zeroRectangle H).site i))
    change IsometricChronologicalRows.physical μ J 0
      ((v₀ s y) • (GivenChronologicalCreation.kernelRectangle D basis 0
        (ChronologicalScalarKernel.zeroRectangle H)).val) =ᵐ[_] _
    rw [map_smul, GivenChronologicalCreation.kernelRectangle_val]
    filter_upwards [h, Lp.coeFn_smul (v₀ s y)
      (IsometricChronologicalRows.physical μ J 0 (GivenChronologicalCreation.rectangle 0
        (ChronologicalScalarKernel.zeroRectangle H)))] with w hw hc
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    change IsometricChronologicalRows.physical μ J 0
      (GivenChronologicalCreation.rectangle 0
        (ChronologicalScalarKernel.zeroRectangle H)) w = 1 at hw
    rw [hw, mul_one]
    exact (potential_zero μ p γ u₀ β s y w).symm
  | succ n =>
    exact sourcePhysical μ p k r C hu γ hγ hγr (n+1)
      (ColoredHeatTensor.raw μ p u₀ β (n+1) s y)
      (ColoredHeatTensor.measurable_raw μ p k.measurable u₀ h₀ β (n+1) s y)
      (ColoredHeatTensor.energy_lt_top μ p k.measurable k.nonneg k.mass k.symmetric
        k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β (n+1) s hs y)


/-- The literal last-slot heat factor and original signed Riesz kernel weight. -/
def spatialWeight (t : ℝ) (x z y : X) : ℝ :=
  (RieszKernel.kernel γ p z y).toReal * (β * p t x y)

include k hu hγ hγr hC in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Positive-time smoothing derives absolute integrability of the actual last-slot weight. -/
theorem integrable_spatialWeight (t : ℝ) (ht : 0 < t) (x z : X) :
    Integrable (spatialWeight p γ β t x z) μ := by
  have hfin : AdmissibleTests.absolutePotential μ (RieszKernel.kernel γ p) (p t x) z < ∞ := by
    rw [RieszHeatRows.absolutePotential_row μ p k.measurable k.nonneg k.symmetric
      k.chapman γ t ht x z]
    exact RieszHeatConvolution.shifted_lt_top p k.measurable k.nonneg γ r C hγ
      (by linarith) hC hu t ht z x
  have hi := AdmissiblePotential.integrable_row μ hRK
    (k.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hfin
  change Integrable (fun y ↦ (RieszKernel.kernel γ p z y).toReal * p t x y) μ at hi
  convert hi.const_mul β using 1
  funext y
  dsimp only [spatialWeight]
  ring

/-- The original weighted source prior is genuinely Bochner integrable at every spatial output. -/
theorem integrable_weighted_prior (n : ℕ) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (ht : 0 < t) (x z : X) :
    Integrable (fun y ↦ spatialWeight p γ β t x z y • Prior s hs y n) μ :=
  ColoredHeatPriorFamily.integrable_weighted μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
    D basis s hs n (spatialWeight p γ β t x z)
      (integrable_spatialWeight μ p k r C hu γ hγ hγr hC β t ht x z)

end BCCK.ColoredHeatPriorPotential
