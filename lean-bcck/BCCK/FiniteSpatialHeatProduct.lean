module

public import BCCK.FiniteProductL2Tensor
public import BCCK.HeatL2Operator
public import BCCK.TensorContractionPower
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Literal finite spatial product kernels for slotwise heat smoothing -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BCCK.FiniteSpatialHeatProduct
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (p : X → X → ℝ)
  (hp : Measurable (Function.uncurry p)) (hn : ∀ x y, 0 ≤ p x y)
  (hmass : ∀ x, ∫ y, p x y ∂μ = 1)
  (hsym : ∀ x y, p x y = p y x) (C : ℝ) (hu : ∀ x y, p x y ≤ C)

def kernel (n : ℕ) (x y : Fin n → X) : ℝ := ∏ i, p (x i) (y i)

include hp in
omit μ [SigmaFinite μ] in
theorem measurable_kernel (n : ℕ) : Measurable (Function.uncurry (kernel p n)) := by
  change Measurable (fun q : (Fin n → X) × (Fin n → X) ↦ ∏ i, p (q.1 i) (q.2 i))
  apply Finset.measurable_prod
  intro i _
  have hcoord : Measurable (fun q : (Fin n → X) × (Fin n → X) ↦ (q.1 i, q.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact hp.comp hcoord

include hn in
omit μ [SigmaFinite μ] [MeasurableSpace X] in
theorem nonneg_kernel (n : ℕ) (x y : Fin n → X) : 0 ≤ kernel p n x y :=
  Finset.prod_nonneg (fun i _ ↦ hn (x i) (y i))

include hmass in
theorem mass_kernel (n : ℕ) (x : Fin n → X) :
    ∫ y, kernel p n x y ∂FiniteProductL2Tensor.tupleMeasure μ n = 1 := by
  rw [show (fun y ↦ kernel p n x y) = (fun y ↦ ∏ i, p (x i) (y i)) from rfl]
  change ∫ y, ∏ i, p (x i) (y i) ∂Measure.pi (fun _ : Fin n ↦ μ) = 1
  rw [integral_fintype_prod_eq_prod]
  simp only [hmass, Finset.prod_const_one]

include hsym in
omit μ [SigmaFinite μ] [MeasurableSpace X] in
theorem symmetric_kernel (n : ℕ) (x y : Fin n → X) : kernel p n x y = kernel p n y x :=
  Finset.prod_congr rfl (fun i _ ↦ hsym (x i) (y i))

include hn hu in
omit μ [SigmaFinite μ] [MeasurableSpace X] in
theorem upper_kernel (n : ℕ) (x y : Fin n → X) : kernel p n x y ≤ C ^ n := by
  calc
    _ ≤ ∏ _ : Fin n, C :=
      Finset.prod_le_prod₀ (fun i _ ↦ hn (x i) (y i)) (fun i _ ↦ hu (x i) (y i))
    _ = C ^ n := by simp

local notation "K" => kernel p
local notation "Tup" => FiniteProductL2Tensor.tupleMeasure μ
local notation "H" => Lp ℝ 2 μ
local notation "S" => HeatL2Operator.operator μ p hp hn hmass C hu hsym
local notation "E" => FiniteProductL2Tensor.equivalence μ

def operator (n : ℕ) : Lp ℝ 2 (Tup n) →L[ℝ] Lp ℝ 2 (Tup n) :=
  HeatL2Operator.operator (Tup n) (K n) (measurable_kernel p hp n)
    (nonneg_kernel p hn n) (mass_kernel μ p hmass n) (C ^ n)
    (upper_kernel p hn C hu n) (symmetric_kernel p hsym n)

theorem operator_ae (n : ℕ) (f : Lp ℝ 2 (Tup n)) :
    operator μ p hp hn hmass hsym C hu n f =ᵐ[Tup n]
      (fun x ↦ ∫ y, K n x y * f y ∂Tup n) :=
  HeatL2Operator.operator_ae (Tup n) (K n) (measurable_kernel p hp n)
    (nonneg_kernel p hn n) (mass_kernel μ p hmass n) (C ^ n)
    (upper_kernel p hn C hu n) (symmetric_kernel p hsym n) f

theorem commutes_pure (n : ℕ) (f : Fin n → H) :
    operator μ p hp hn hmass hsym C hu n (E n (pureHilbert H f)) =
      E n (pureHilbert H (fun i ↦ S (f i))) := by
  apply Lp.ext
  have hF := FiniteProductL2Tensor.equivalence_pure_ae μ n f
  have hS : ∀ᵐ x ∂Tup n, ∀ i : Fin n,
      (S (f i)) (x i) = ∫ y, p (x i) y * f i y ∂μ := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae
      (HeatL2Operator.operator_ae μ p hp hn hmass C hu hsym (f i))
  filter_upwards [operator_ae μ p hp hn hmass hsym C hu n (E n (pureHilbert H f)),
    FiniteProductL2Tensor.equivalence_pure_ae μ n (fun i ↦ S (f i)), hS] with x hx hY hS
  rw [hx, hY]
  calc
    _ = ∫ y, ∏ i, p (x i) (y i) * f i (y i) ∂Tup n := by
      apply integral_congr_ae
      filter_upwards [hF] with y hy
      rw [hy, kernel, Finset.prod_mul_distrib]
    _ = ∏ i, ∫ y, p (x i) y * f i y ∂μ :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ μ) (fun i y ↦ p (x i) y * f i y)
    _ = _ := (Finset.prod_congr rfl (fun i _ ↦ hS i)).symm

theorem commutes (n : ℕ) (f : HilbertPower H n) :
    operator μ p hp hn hmass hsym C hu n (E n f) =
      E n (TensorContractionPower.operator S n f) := by
  have he := continuousLinearMap_ext_pure H
    ((operator μ p hp hn hmass hsym C hu n).comp (E n).toLinearIsometry.toContinuousLinearMap)
    ((E n).toLinearIsometry.toContinuousLinearMap.comp (TensorContractionPower.operator S n))
    (fun g ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, TensorContractionPower.operator_pure]
      exact commutes_pure μ p hp hn hmass hsym C hu n g)
  exact congrArg (fun L ↦ L f) he

end BCCK.FiniteSpatialHeatProduct
