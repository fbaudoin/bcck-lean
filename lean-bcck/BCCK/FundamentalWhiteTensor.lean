module
public import BCCK.FundamentalWhiteEnergy
public import BCCK.WhiteChronologicalEnergy
public import BCCK.WhiteTensorAveraging
public import BCCK.HilbertWienerTransport

/-! # Actual source fundamental white Wiener tensors, including degree zero -/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalWhiteTensor
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "H" => WhiteNoiseSpace.Space μ
local notation "F" => FundamentalKernel.ordered p β

include heat hr hr1 hC hU in
/-- The actual ordered white fundamental coefficient belongs to the original product L². -/
theorem memLp_ordered (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    MemLp (F T x y : (Fin n → ℝ × X) → ℝ) 2 (P n) := by
  have hi : Measurable (Function.uncurry (fun t z ↦ p t z y)) :=
    heat.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let f := fun w : Fin n → ℝ × X ↦
    WhiteHeatChainRecursion.chain p (fun t z ↦ p t z y) β n w T x
  have hh : (F T x y : (Fin n → ℝ × X) → ℝ) = f :=
    funext (FundamentalKernel.ordered_eq_chain p β y n T x)
  rw [hh]
  have hm : Measurable f :=
    (WhiteHeatChainRecursion.measurable_chain p (fun t z ↦ p t z y) β heat.measurable hi n).comp
      (show Measurable (fun w : Fin n → ℝ × X ↦ ((T,x),w)) by fun_prop)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ⟨(hm.pow_const 2).aestronglyMeasurable,?_⟩
  have he := FundamentalWhiteEnergy.damped_energy μ p β heat.measurable heat.symmetric heat.chapman r C
    (fun t ht x ↦ hU t ht x x) hr hr1 hC heat.nonneg hU 1 zero_lt_one n T hT x y
  change (∫⁻ w, ‖f w ^ 2‖ₑ ∂P n) < ∞
  simpa only [Real.enorm_eq_ofReal_abs,abs_sq,f,FundamentalWhiteEnergy.energy] using
    he.trans_lt ENNReal.ofReal_lt_top

/-- The actual ordered Hilbert coefficient with the literal physical representative. -/
def orderedTensor (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) : HilbertPower H n :=
  WhiteHeatTensor.ofMemLp μ n (F T x y)
    (memLp_ordered μ p β heat r C hr hr1 hC hU n T hT x y)

local notation "O" => orderedTensor μ p β heat r C hr hr1 hC hU

/-- Symmetrization retains the actual coefficient on the original Hilbert white time-space tensor. -/
def kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) : SymmetricPower H n :=
  ⟨average H n (O n T hT x y),average_mem H _⟩

local notation "K" => kernel μ p β heat r C hr hr1 hC hU

theorem kernel_ae (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    WhiteHeatTensor.equivalence μ n (K n T hT x y).val =ᵐ[P n]
      WhiteTensorAveraging.scalarAverage n (F T x y) :=
  WhiteTensorAveraging.average_ae μ n _ _ (WhiteHeatTensor.ofMemLp_ae μ _ _ _)

theorem ordered_supported (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    O n T hT x y ∈ WhiteTensorChronology.supported μ n := by
  apply (WhiteTensorChronology.mem_supported_iff μ n _).mpr
  filter_upwards [WhiteHeatTensor.ofMemLp_ae μ n (F T x y)
    (memLp_ordered μ p β heat r C hr hr1 hC hU n T hT x y)] with w hw hn
  rw [show WhiteHeatTensor.equivalence μ n (O n T hT x y) w = F T x y w from hw]
  apply ite_eq_right
  exact fun hc ↦ hn hc.1

/-- The exact source factorial variance equals the ordered physical squared integral in every degree. -/
theorem factorial_norm_sq (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (n.factorial : ℝ)*‖(K n T hT x y).val‖^2 = (FundamentalWhiteEnergy.energy μ p β n T x y).toReal := by
  change (n.factorial : ℝ)*‖average H n (O n T hT x y)‖^2 = _
  rw [WhiteChronologicalEnergy.factorial_norm_average_sq μ n _
    (ordered_supported μ p β heat r C hr hr1 hC hU n T hT x y)]
  rw [orderedTensor,WhiteHeatTensor.norm_ofMemLp_sq]
  have hi := (memLp_ordered μ p β heat r C hr hr1 hC hU n T hT x y).integrable_sq
  have hE : FundamentalWhiteEnergy.energy μ p β n T x y =
      ∫⁻ w, ENNReal.ofReal (F T x y w ^ 2) ∂P n := by
    simp_rw [FundamentalKernel.ordered_eq_chain p β y]
    rfl
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ sq_nonneg _))]

end BCCK.FundamentalWhiteTensor
