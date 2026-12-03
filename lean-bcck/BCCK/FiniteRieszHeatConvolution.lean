module

public import BCCK.FiniteSpatialHeatProduct
public import BCCK.FiniteFactorKernel
public import BCCK.RieszHeatRows

/-! # Finite products of the actual positive-time heat and singular Riesz kernels -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace BCCK.FiniteRieszHeatConvolution

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem lintegral_tuple_product (n : ℕ) (f : Fin n → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ z, ∏ i, f i (z i) ∂FiniteProductL2Tensor.tupleMeasure μ n) =
      ∏ i, ∫⁻ z, f i z ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g (q : X × (Fin n → X)) := f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i)
    have htail : Measurable (fun z : Fin n → X ↦ ∏ i : Fin n, f i.succ (z i)) :=
      Finset.measurable_prod _ (fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i))
    have hg : Measurable g := (hf 0).comp measurable_fst |>.mul (htail.comp measurable_snd)
    have he := (FiniteProductL2Tensor.measurePreserving_split μ n).lintegral_comp hg
    have hs (z : Fin (n+1) → X) :
        g (FiniteProductL2Tensor.split n z) = ∏ i, f i (z i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hs] at he
    rw [he, lintegral_prod _ hg.aemeasurable, Fin.prod_univ_succ]
    have hsec (z : X) : (∫⁻ y, g (z,y) ∂FiniteProductL2Tensor.tupleMeasure μ n) =
        f 0 z * ∏ i : Fin n, ∫⁻ y, f i.succ y ∂μ := by
      change (∫⁻ y, f 0 z * (∏ i : Fin n, f i.succ (y i))
        ∂FiniteProductL2Tensor.tupleMeasure μ n) = _
      rw [lintegral_const_mul _ htail, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    simp_rw [hsec]
    exact lintegral_mul_const _ (hf 0)

variable (p : ℝ → X → X → ℝ) (γ : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (ε : ℝ) (hε : 0 < ε)

local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "RK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "HK" => FiniteSpatialHeatProduct.kernel (p ε)
local notation "SK" => FiniteFactorKernel.kernel (K := RieszHeatConvolution.shifted γ p ε)

include hp hn hCK hε in
theorem left (n : ℕ) (x y : Fin n → X) :
    (∫⁻ z, ENNReal.ofReal (HK n x z) * RK n z y ∂P n) = SK n x y := by
  let f := fun (i : Fin n) (z : X) ↦
    ENNReal.ofReal (p ε (x i) z) * RieszKernel.kernel γ p z (y i)
  have hf (i : Fin n) : Measurable (f i) :=
    ((hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul
      ((RieszKernel.measurable γ p hp).comp (measurable_id.prodMk measurable_const))
  have he (z : Fin n → X) : ENNReal.ofReal (HK n x z) * RK n z y = ∏ i, f i (z i) := by
    simp only [FiniteSpatialHeatProduct.kernel, FiniteFactorKernel.kernel_product, f]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hn ε hε (x i) (z i)), Finset.prod_mul_distrib]
  simp_rw [he]
  rw [lintegral_tuple_product μ n f hf, FiniteFactorKernel.kernel_product]
  exact Finset.prod_congr rfl (fun i _ ↦ RieszHeatConvolution.left_convolution μ p hp hn hCK
    γ ε hε (x i) (y i))

include hp hn hsym hCK hε in
theorem right (n : ℕ) (x y : Fin n → X) :
    (∫⁻ z, RK n x z * ENNReal.ofReal (HK n z y) ∂P n) = SK n x y := by
  have hk (z w : Fin n → X) : RK n z w = RK n w z := by
    simp only [FiniteFactorKernel.kernel_product]
    exact Finset.prod_congr rfl (fun i _ ↦ RieszKernel.symmetric γ p hsym (z i) (w i))
  have hh (z w : Fin n → X) : HK n z w = HK n w z := by
    simp only [FiniteSpatialHeatProduct.kernel]
    exact Finset.prod_congr rfl (fun i _ ↦ hsym ε (z i) (w i))
  have hs : SK n y x = SK n x y := by
    simp only [FiniteFactorKernel.kernel_product]
    exact Finset.prod_congr rfl (fun i _ ↦ RieszHeatConvolution.symmetric γ p hsym ε (y i) (x i))
  refine Eq.trans ?_ ((left μ p γ hp hn hCK ε hε n y x).trans hs)
  apply lintegral_congr
  intro z
  rw [hh z y, hk x z, mul_comm]

end BCCK.FiniteRieszHeatConvolution
