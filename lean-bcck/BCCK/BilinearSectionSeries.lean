module
public import BCCK.BilinearSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated integration of the real Banach-valued full Cauchy product -/

@[expose] public section
open MeasureTheory Filter Finset
noncomputable section
namespace BCCK.BilinearSectionSeries

variable {A E F G : Type*} [MeasurableSpace A] (μ : Measure A)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  (L : E →L[ℝ] F →L[ℝ] G)
  (f : ℕ → A → E) (g : ℕ → A → F) (u : A → E) (v : A → F)

/-- A product of the actual absolute sums controls every term of the integrated double series. -/
theorem hasSum_integral_product
    (hf : ∀ a, HasSum (fun n ↦ f n a) (u a)) (hg : ∀ a, HasSum (fun n ↦ g n a) (v a))
    (hnf : ∀ a, Summable fun n ↦ ‖f n a‖) (hng : ∀ a, Summable fun n ↦ ‖g n a‖)
    (hmf : ∀ n, AEStronglyMeasurable (f n) μ) (hmg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : Integrable (fun a ↦ (∑' n, ‖f n a‖) * (∑' n, ‖g n a‖)) μ) :
    HasSum (fun k : ℕ × ℕ ↦ ∫ a, L (f k.1 a) (g k.2 a) ∂μ) (∫ a, L (u a) (v a) ∂μ) := by
  let majorant (k : ℕ × ℕ) (a : A) := ‖L‖ * (‖f k.1 a‖ * ‖g k.2 a‖)
  have hprod (a : A) : Summable (fun k : ℕ × ℕ ↦ ‖f k.1 a‖ * ‖g k.2 a‖) :=
    (hnf a).mul_of_nonneg (hng a) (fun n ↦ norm_nonneg (f n a)) (fun n ↦ norm_nonneg (g n a))
  apply hasSum_integral_of_dominated_convergence majorant
  · intro k
    exact L.continuous₂.comp_aestronglyMeasurable ((hmf k.1).prodMk (hmg k.2))
  · intro k
    apply ae_of_all
    intro a
    exact (L.le_opNorm₂ (f k.1 a) (g k.2 a)).trans_eq (mul_assoc _ _ _)
  · exact ae_of_all μ (fun a ↦ (hprod a).mul_left ‖L‖)
  · have hsum (a : A) : (∑' k, majorant k a) = ‖L‖ * ((∑' n, ‖f n a‖) * (∑' n, ‖g n a‖)) := by
      rw [show (∑' k, majorant k a) = ‖L‖ * ∑' k : ℕ × ℕ, ‖f k.1 a‖ * ‖g k.2 a‖ from
        tsum_mul_left]
      rw [← (hnf a).tsum_mul_tsum (hng a) (hprod a)]
    exact (hb.const_mul ‖L‖).congr (ae_of_all μ (fun a ↦ (hsum a).symm))
  · exact ae_of_all μ (fun a ↦ BilinearSeries.hasSum_product L (fun n ↦ f n a) (fun n ↦ g n a)
      (hf a) (hg a) (hnf a) (hng a))

/-- The integrated double series groups exactly by total source chaos degree. -/
theorem hasSum_integral_antidiagonal
    (hf : ∀ a, HasSum (fun n ↦ f n a) (u a)) (hg : ∀ a, HasSum (fun n ↦ g n a) (v a))
    (hnf : ∀ a, Summable fun n ↦ ‖f n a‖) (hng : ∀ a, Summable fun n ↦ ‖g n a‖)
    (hmf : ∀ n, AEStronglyMeasurable (f n) μ) (hmg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : Integrable (fun a ↦ (∑' n, ‖f n a‖) * (∑' n, ‖g n a‖)) μ) :
    HasSum (fun n ↦ ∑ k ∈ HasAntidiagonal.antidiagonal n,
      ∫ a, L (f k.1 a) (g k.2 a) ∂μ) (∫ a, L (u a) (v a) ∂μ) := by
  let e : (Σ n : ℕ, HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  have h := e.hasSum_iff.mpr (hasSum_integral_product μ L f g u v hf hg hnf hng hmf hmg hb)
  apply HasSum.sigma h
  intro n
  rw [← sum_finset_coe]
  exact hasSum_fintype _
end BCCK.BilinearSectionSeries
