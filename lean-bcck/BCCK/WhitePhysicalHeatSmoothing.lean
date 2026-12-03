module

public import BCCK.WhiteSeparatedTensor
public import BCCK.TemporalTensorSmoothing
public import BCCK.FiniteSpatialHeatProduct

/-! # Actual white tensor smoothing has literal finite spatial kernel sections -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.WhitePhysicalHeatSmoothing
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : X → X → ℝ) (hp : Measurable (Function.uncurry p))
  (hn : ∀ x y, 0 ≤ p x y) (hmass : ∀ x, ∫ y, p x y ∂μ = 1)
  (hsym : ∀ x y, p x y = p y x) (C : ℝ) (hu : ∀ x y, p x y ≤ C)
local notation "H" => Lp ℝ 2 μ
local notation "T" => WhiteNoiseSpace.Space μ
local notation "S" => HeatL2Operator.operator μ p hp hn hmass C hu hsym
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "R" => WhiteSeparatedTensor.separated μ
local notation "E" => FiniteProductL2Tensor.equivalence μ
local notation "F" => TemporalTensorRealization.equivalence H

def operator (n : ℕ) : HilbertPower T n →L[ℝ] HilbertPower T n :=
  TensorContractionPower.operator (TemporalContractionLift.operator S) n

local notation "O" => operator μ p hp hn hmass hsym C hu

theorem physical_ae (n : ℕ) (u : HilbertPower T n) :
    ∀ᵐ a ∂TM n, ∀ᵐ x ∂P n,
      R n (O n u) (a,x) = ∫ y, FiniteSpatialHeatProduct.kernel p n x y * R n u (a,y) ∂P n := by
  have htime := TemporalTensorSmoothing.action_ae S n (F n u)
  rw [← TemporalTensorSmoothing.equiv S n u] at htime
  filter_upwards [WhiteSeparatedTensor.separated_sections μ n (O n u),
    WhiteSeparatedTensor.separated_sections μ n u, htime] with a hSM hU hA
  change F n (O n u) a = TensorContractionPower.operator S n (F n u a) at hA
  have he := (congrArg (E n) hA).trans
    (FiniteSpatialHeatProduct.commutes μ p hp hn hmass hsym C hu n (F n u a)).symm
  rw [he] at hSM
  filter_upwards [hSM, FiniteSpatialHeatProduct.operator_ae μ p hp hn hmass hsym C hu n
    (E n (F n u a))] with x hS hx
  refine hS.trans (hx.trans ?_)
  apply integral_congr_ae
  filter_upwards [hU] with y hy
  rw [hy]

theorem physical_raw_ae (n : ℕ) (u : HilbertPower T n)
    (g : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hg : R n u =ᵐ[(TM n).prod (P n)] g) :
    ∀ᵐ a ∂TM n, ∀ᵐ x ∂P n,
      R n (O n u) (a,x) = ∫ y, FiniteSpatialHeatProduct.kernel p n x y * g (a,y) ∂P n := by
  filter_upwards [physical_ae μ p hp hn hmass hsym C hu n u,
    Measure.ae_ae_eq_curry_of_prod hg] with a ha hg
  filter_upwards [ha] with x hx
  refine hx.trans ?_
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  exact congrArg (FiniteSpatialHeatProduct.kernel p n x y * ·) hy

end BCCK.WhitePhysicalHeatSmoothing
