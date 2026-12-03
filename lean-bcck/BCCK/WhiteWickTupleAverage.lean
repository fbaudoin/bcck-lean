module

public import BCCK.GivenWickKernelAverage
public import BCCK.WhiteHeatTensor
public import BCCK.BochnerL2Sections

/-! # Literal finite tuple representatives for original white Wick averaged kernels -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteWickTupleAverage
open PAM.OrderedWienerTensor

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ]
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => WhiteHeatTensor.equivalence μ
local notation "B" => WhiteProductNoise.equivalence μ

theorem diagonal_ae (n : ℕ) (u : T) (g : ℝ × X → ℝ)
    (hg : B u =ᵐ[WhiteHeatChainMeasure.base μ] g) :
    E n (PAM.WienerDiagonalTensor.diagonal T n u).val =ᵐ[P n]
      (fun w ↦ ∏ i, g (w i)) := by
  rw [PAM.WienerDiagonalTensor.val_diagonal, WhiteHeatTensor.equivalence]
  change FiniteProductL2Tensor.equivalence (WhiteHeatChainMeasure.base μ) n
    (HilbertTensorTransport.completedMap (B).toLinearIsometry n
      (pureHilbert T (fun _ : Fin n ↦ u))) =ᵐ[P n] _
  rw [HilbertTensorTransport.completedMap_pure]
  have hsec := ae_all_iff.mpr (fun i : Fin n ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ WhiteHeatChainMeasure.base μ) i)
      |>.ae_eq_comp hg)
  filter_upwards [FiniteProductL2Tensor.equivalence_pure_ae
    (WhiteHeatChainMeasure.base μ) n (fun _ ↦ B u), hsec] with w hw hs
  refine hw.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact hs i

def raw (weight : A → ℝ) (g : A × (ℝ × X) → ℝ) (n : ℕ)
    (q : A × (Fin n → ℝ × X)) : ℝ :=
  (weight q.1 * (n.factorial : ℝ)⁻¹) * ∏ i, g (q.1, q.2 i)

omit μ [SigmaFinite μ] in
theorem measurable_raw (weight : A → ℝ) (hweight : Measurable weight)
    (g : A × (ℝ × X) → ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (raw weight g n) := by
  unfold raw
  apply ((hweight.comp measurable_fst).mul_const _).mul
  apply Finset.measurable_prod
  intro i _
  exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

variable (ν : Measure A) [IsProbabilityMeasure ν]
  (v : A → WhiteNoiseSpace.Space μ) (weight : A → ℝ) (g : A × (ℝ × X) → ℝ)

include μ in
omit [MeasurableSpace A] in
theorem weighted_ae (n : ℕ) (a : A) (h : B (v a) =ᵐ[WhiteHeatChainMeasure.base μ]
    fun q ↦ g (a,q)) :
    E n (GivenWickKernelAverage.weighted v weight n a).val =ᵐ[P n]
      (fun w ↦ raw weight g n (a,w)) := by
  change E n (((weight a * (n.factorial : ℝ)⁻¹) •
    PAM.WienerDiagonalTensor.diagonal T n (v a)).val) =ᵐ[P n] _
  change E n ((weight a * (n.factorial : ℝ)⁻¹) •
    (PAM.WienerDiagonalTensor.diagonal T n (v a)).val) =ᵐ[P n] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (weight a * (n.factorial : ℝ)⁻¹)
    (E n (PAM.WienerDiagonalTensor.diagonal T n (v a)).val),
    diagonal_ae μ n (v a) (fun q ↦ g (a,q)) h] with w hsm hw
  rw [hsm, Pi.smul_apply, smul_eq_mul, hw]
  rfl

theorem kernel_ae (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R)
    (hw : Measurable weight) (hweight : MemLp weight ∞ ν) (hg : Measurable g)
    (hrep : ∀ a, B (v a) =ᵐ[WhiteHeatChainMeasure.base μ] fun q ↦ g (a,q))
    (n : ℕ) :
    E n (GivenWickKernelAverage.kernel ν v weight n).val =ᵐ[P n]
      (fun w ↦ ∫ a, raw weight g n (a,w) ∂ν) := by
  let J := ((E n).toLinearIsometry.toContinuousLinearMap).comp (symmetricSubmodule T n).subtypeL
  let F (a : A) : Lp ℝ 2 (P n) := J (GivenWickKernelAverage.weighted v weight n a)
  let G := raw weight g n
  have hi := GivenWickKernelAverage.integrable_kernel ν v weight hv R hR hweight n
  have hF : Integrable F ν := J.integrable_comp hi
  have hrep' : ∀ᵐ a ∂ν, F a =ᵐ[P n] fun w ↦ G (a,w) :=
    Eventually.of_forall fun a ↦ weighted_ae μ v weight g n a (hrep a)
  have hbound : ∀ᵐ a ∂ν, ‖F a‖ ≤ (lpNorm weight ∞ ν) * (n.factorial : ℝ)⁻¹ * R ^ n := by
    filter_upwards [ae_le_lpNorm_exponent_top hweight] with a ha
    change ‖E n (GivenWickKernelAverage.weighted v weight n a).val‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    change ‖GivenWickKernelAverage.weighted v weight n a‖ ≤ _
    have hfact : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    simp only [GivenWickKernelAverage.weighted, norm_smul, norm_mul,
      Real.norm_eq_abs ((n.factorial : ℝ)⁻¹), abs_of_nonneg hfact,
      PAM.WienerDiagonalTensor.norm_diagonal]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha hfact)
      (pow_le_pow_left₀ (norm_nonneg _) (hR a) n) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg lpNorm_nonneg hfact)
  have hG : MemLp G 2 (ν.prod (P n)) :=
    BochnerL2Sections.memLp_product ν (P n) F G hrep' (measurable_raw weight hw g hg n) _ hbound
  change J (∫ a, GivenWickKernelAverage.weighted v weight n a ∂ν) =ᵐ[P n] _
  rw [← J.integral_comp_comm hi]
  exact BochnerL2Sections.average_ae ν (P n) F G hrep' hF hG

end BCCK.WhiteWickTupleAverage
