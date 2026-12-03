module

public import BCCK.IsometricChronologicalRows
public import BCCK.WhiteWickTupleAverage

/-! # Physical tensor representatives of Wick averages under an actual spatial isometry -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IsometricWickTupleAverage
open PAM.OrderedWienerTensor

universe u
variable {H X : Type u} {A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (μ : Measure X) [SigmaFinite μ] (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "T" => TemporalNoise.Space H
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => IsometricChronologicalRows.physical μ J
local notation "B" => IsometricChronologicalRows.temporal μ J
local notation "raw" => WhiteWickTupleAverage.raw

omit [MeasurableSpace A] [CompleteSpace H] in
theorem diagonal_ae (n : ℕ) (u : T) (g : ℝ × X → ℝ)
    (hg : B u =ᵐ[WhiteHeatChainMeasure.base μ] g) :
    E n (PAM.WienerDiagonalTensor.diagonal T n u).val =ᵐ[P n]
      (fun w ↦ ∏ i, g (w i)) := by
  rw [PAM.WienerDiagonalTensor.val_diagonal]
  have hsec := ae_all_iff.mpr (fun i : Fin n ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ WhiteHeatChainMeasure.base μ) i)
      |>.ae_eq_comp hg)
  filter_upwards [IsometricChronologicalRows.pure_physical μ J n (fun _ ↦ u), hsec]
    with w hw hs
  exact hw.trans (Finset.prod_congr rfl (fun i _ ↦ hs i))

variable (ν : Measure A) [IsProbabilityMeasure ν]
  (v : A → TemporalNoise.Space H) (weight : A → ℝ) (g : A × (ℝ × X) → ℝ)

omit [MeasurableSpace A] [CompleteSpace H] in
theorem weighted_ae (n : ℕ) (a : A) (h : B (v a) =ᵐ[WhiteHeatChainMeasure.base μ]
    fun q ↦ g (a,q)) :
    E n (GivenWickKernelAverage.weighted v weight n a).val =ᵐ[P n]
      (fun w ↦ raw weight g n (a,w)) := by
  change E n ((weight a * (n.factorial : ℝ)⁻¹) •
    (PAM.WienerDiagonalTensor.diagonal T n (v a)).val) =ᵐ[P n] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (weight a * (n.factorial : ℝ)⁻¹)
    (E n (PAM.WienerDiagonalTensor.diagonal T n (v a)).val),
    diagonal_ae μ J n (v a) (fun q ↦ g (a,q)) h] with w hsm hw
  rw [hsm, Pi.smul_apply, smul_eq_mul, hw]
  rfl

omit [CompleteSpace H] in
theorem kernel_ae (hv : StronglyMeasurable v) (R : ℝ) (hR : ∀ a, ‖v a‖ ≤ R)
    (hw : Measurable weight) (hweight : MemLp weight ∞ ν) (hg : Measurable g)
    (hrep : ∀ a, B (v a) =ᵐ[WhiteHeatChainMeasure.base μ] fun q ↦ g (a,q))
    (n : ℕ) :
    E n (GivenWickKernelAverage.kernel ν v weight n).val =ᵐ[P n]
      (fun w ↦ ∫ a, raw weight g n (a,w) ∂ν) := by
  let L := ((E n).toContinuousLinearMap).comp (symmetricSubmodule T n).subtypeL
  let F (a : A) : Lp ℝ 2 (P n) := L (GivenWickKernelAverage.weighted v weight n a)
  let G := raw weight g n
  have hi := GivenWickKernelAverage.integrable_kernel ν v weight hv R hR hweight n
  have hF : Integrable F ν := L.integrable_comp hi
  have hrep' : ∀ᵐ a ∂ν, F a =ᵐ[P n] fun w ↦ G (a,w) :=
    Eventually.of_forall fun a ↦ weighted_ae μ J v weight g n a (hrep a)
  have hbound : ∀ᵐ a ∂ν, ‖F a‖ ≤ (lpNorm weight ∞ ν) * (n.factorial : ℝ)⁻¹ * R ^ n := by
    filter_upwards [ae_le_lpNorm_exponent_top hweight] with a ha
    change ‖E n (GivenWickKernelAverage.weighted v weight n a).val‖ ≤ _
    rw [LinearIsometry.norm_map]
    change ‖GivenWickKernelAverage.weighted v weight n a‖ ≤ _
    have hfact : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    simp only [GivenWickKernelAverage.weighted, norm_smul, norm_mul,
      Real.norm_eq_abs ((n.factorial : ℝ)⁻¹), abs_of_nonneg hfact,
      PAM.WienerDiagonalTensor.norm_diagonal]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha hfact)
      (pow_le_pow_left₀ (norm_nonneg _) (hR a) n) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg lpNorm_nonneg hfact)
  have hG : MemLp G 2 (ν.prod (P n)) :=
    BochnerL2Sections.memLp_product ν (P n) F G hrep'
      (WhiteWickTupleAverage.measurable_raw weight hw g hg n) _ hbound
  change L (∫ a, GivenWickKernelAverage.weighted v weight n a ∂ν) =ᵐ[P n] _
  rw [← L.integral_comp_comm hi]
  exact BochnerL2Sections.average_ae ν (P n) F G hrep' hF hG

end BCCK.IsometricWickTupleAverage
