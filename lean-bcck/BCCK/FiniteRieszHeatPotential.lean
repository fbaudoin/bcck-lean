module

public import BCCK.FiniteRieszHeatConvolution
public import BCCK.AdmissiblePotential
public import BCCK.SourceHeatKernelProperties

/-! # Positive heat smoothing of an actual finite-product Riesz potential -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.FiniteRieszHeatPotential

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (γ : ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (ε : ℝ) (hε : 0 < ε)
  (n : ℕ)
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ n
local notation "RK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p) n
local notation "HK" => FiniteSpatialHeatProduct.kernel (p ε) n
local notation "SK" => FiniteFactorKernel.kernel (K := RieszHeatConvolution.shifted γ p ε) n
local notation "hRK" => FiniteFactorKernel.measurable_kernel (RieszKernel.measurable γ p k.measurable) n

include k hε in
theorem eq_shifted (f : (Fin n → X) → ℝ) (hf : AdmissibleTests.Admissible P RK f)
    (hn : ∀ z, 0 ≤ f z) (x : Fin n → X)
    (hi : Integrable (fun z ↦ HK x z * AdmissiblePotential.potential P RK f z) P) :
    Integrable (fun z ↦ (SK x z).toReal * f z) P ∧
      (∫ z, HK x z * AdmissiblePotential.potential P RK f z ∂P) =
        ∫ z, (SK x z).toReal * f z ∂P := by
  let A := AdmissibleTests.absolutePotential P RK f
  have hA := AdmissibleTests.measurable_absolutePotential P hRK hf.1
  have hfin := AdmissibleTests.absolutePotential_ae_lt_top P hRK hf
  have hrep : AdmissiblePotential.potential P RK f =ᵐ[P] fun z ↦ (A z).toReal := by
    filter_upwards [hfin] with z hz
    have he := AdmissiblePotential.integral_norm_row P hRK hf.1 hz
    simpa only [AdmissiblePotential.potential,
      Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hn _))] using he
  have hH := FiniteSpatialHeatProduct.measurable_kernel (p ε)
    (k.measurable.comp (measurable_const.prodMk measurable_id)) n
  have hh (z : Fin n → X) : 0 ≤ HK x z :=
    Finset.prod_nonneg (fun i _ ↦ k.nonneg ε hε (x i) (z i))
  let F (z : Fin n → X) := ENNReal.ofReal (HK x z) * A z
  have hF : Measurable F :=
    ((hH.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul hA
  have hFrep : (fun z ↦ (F z).toReal) =ᵐ[P]
      (fun z ↦ HK x z * AdmissiblePotential.potential P RK f z) := by
    filter_upwards [hrep] with z hz
    simp only [F, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh z), hz]
  have hFi : Integrable (fun z ↦ (F z).toReal) P := hi.congr hFrep.symm
  have hFt : ∀ᵐ z ∂P, F z < ∞ := hfin.mono (fun z hz ↦
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.ne))
  let G (z : Fin n → X) := SK x z * ENNReal.ofReal (f z)
  have hS := FiniteFactorKernel.measurable_kernel
    (RieszHeatConvolution.measurable γ p k.measurable ε) n
  have hG : Measurable G :=
    (hS.comp (measurable_const.prodMk measurable_id)).mul hf.1.ennreal_ofReal
  have hFG : (∫⁻ z, F z ∂P) = ∫⁻ z, G z ∂P := by
    let L (q : (Fin n → X) × (Fin n → X)) :=
      ENNReal.ofReal (HK x q.1) * RK q.1 q.2 * ENNReal.ofReal (f q.2)
    have hL : Measurable L :=
      (((hH.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal).mul hRK).mul
        (hf.1.ennreal_ofReal.comp measurable_snd)
    calc
      _ = ∫⁻ z, ∫⁻ w, L (z,w) ∂P ∂P := by
        apply lintegral_congr
        intro z
        simp only [F, A, AdmissibleTests.absolutePotential, abs_of_nonneg (hn _), L, mul_assoc]
        exact (lintegral_const_mul _
          (((hRK).comp (measurable_const.prodMk measurable_id)).mul hf.1.ennreal_ofReal)).symm
      _ = ∫⁻ w, ∫⁻ z, L (z,w) ∂P ∂P := lintegral_lintegral_swap hL.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro w
        dsimp only [L, G]
        have hrow : Measurable (fun z ↦ ENNReal.ofReal (HK x z) * RK z w) :=
          ((hH.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
            ((hRK).comp (measurable_id.prodMk measurable_const))
        calc
          _ = (∫⁻ z, ENNReal.ofReal (HK x z) * RK z w ∂P) * ENNReal.ofReal (f w) :=
            lintegral_mul_const _ hrow
          _ = _ := by rw [FiniteRieszHeatConvolution.left μ p γ k.measurable k.nonneg k.chapman ε hε]
  have hGfin : (∫⁻ z, G z ∂P) ≠ ∞ := by
    rw [← hFG]
    have he : (fun z ↦ ENNReal.ofReal (F z).toReal) =ᵐ[P] F :=
      hFt.mono (fun z hz ↦ ENNReal.ofReal_toReal hz.ne)
    rw [← lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hFi
      (Eventually.of_forall (fun _ ↦ ENNReal.toReal_nonneg))]
    exact ENNReal.ofReal_ne_top
  have hGi := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hGfin
  have hGrep (z : Fin n → X) : (G z).toReal = (SK x z).toReal * f z := by
    simp only [G, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn z)]
  refine ⟨hGi.congr (Eventually.of_forall hGrep), ?_⟩
  rw [← integral_congr_ae hFrep, integral_toReal hF.aemeasurable hFt,
    hFG, ← integral_toReal hG.aemeasurable (ae_lt_top hG hGfin)]
  exact integral_congr_ae (Eventually.of_forall hGrep)

end BCCK.FiniteRieszHeatPotential
