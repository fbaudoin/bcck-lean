module

public import BCCK.WhiteHeatChainEnergy
public import BCCK.PowerConvolution

/-! # Exact white chaos energies for a constant doubled-time heat diagonal -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.FlatWhiteEnergy

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- The actual nonsymmetrized white chain's squared norm as an extended integral. -/
def energy (n : ℕ) (T : ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (WhiteHeatChainRecursion.chain p initial β n w T x ^ 2) ∂P n

local notation "E" => energy μ p initial β

include hp hi hsym hCK in
/-- Exact last-slot integration when the preceding energy is spatially constant. -/
theorem succ_eq (n : ℕ) (T : ℝ) (x : X) (M : ℝ → ℝ≥0∞)
    (hM : ∀ s ∈ Ioo (0:ℝ) T, ∀ y, E n s y = M s) :
    E (n+1) T x = ENNReal.ofReal (β^2) * ∫⁻ s in Ioo (0:ℝ) T,
      M s * ENNReal.ofReal (p (2*(T-s)) x x) := by
  let g := AdditiveHeatConvolution.kernel p T x
  let U := WhiteHeatChainEnergy.earlier p initial β n
  let F (q : (ℝ × (Fin n → ℝ × X)) × X) :=
    ENNReal.ofReal (g (q.1.1,q.2)^2) * ENNReal.ofReal (U q ^ 2)
  have hg := AdditiveHeatConvolution.measurable_kernel p hp T x
  have hU := WhiteHeatChainEnergy.measurable_earlier p initial β hp hi n
  have hm : Measurable F := (((hg.comp (measurable_fst.fst.prodMk measurable_snd)).pow_const 2).ennreal_ofReal).mul
    ((hU.pow_const 2).ennreal_ofReal)
  rw [energy, WhiteHeatChainEnergy.energy_reshape μ p initial β hp hi]
  congr 1
  have he (q : (ℝ × (Fin n → ℝ × X)) × X) :
      ENNReal.ofReal (WhiteHeatChainEnergy.weighted p initial β n T x q ^ 2) = F q := by
    simp only [WhiteHeatChainEnergy.weighted, RandomCovarianceEnergy.temporalWeighted,
      F, g, U, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [he]
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  have hcut : Ioo (0:ℝ) T ∩ Ioi 0 = Ioo 0 T := inter_eq_left.mpr (fun _ hs ↦ hs.1)
  rw [← hcut, ← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo (0:ℝ) T
  · rw [indicator_of_mem hs]
    have hma : Measurable (fun q : (Fin n → ℝ × X) × X ↦ F ((s,q.1),q.2)) :=
      hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hma.aemeasurable]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (g (s,y)^2) * M s ∂μ := by
        apply lintegral_congr
        intro y
        change ∫⁻ w, ENNReal.ofReal (g (s,y)^2) * ENNReal.ofReal (U ((s,w),y)^2) ∂P n = _
        have hUs : Measurable (fun w : Fin n → ℝ × X ↦ ENNReal.ofReal (U ((s,w),y)^2)) :=
          ((hU.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).pow_const 2).ennreal_ofReal
        rw [lintegral_const_mul _ hUs]
        exact congrArg (ENNReal.ofReal (g (s,y)^2) * ·) (hM s hs y)
      _ = _ := by
        have hMg : Measurable (fun y ↦ ENNReal.ofReal (g (s,y)^2)) :=
          ((hg.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
        rw [lintegral_mul_const _ hMg]
        have heq := WhiteHeatConvolution.integral_section_sq μ p hp hsym hCK T s x
        rw [indicator_of_mem hs] at heq
        rw [← ofReal_integral_eq_lintegral_ofReal
          (WhiteHeatConvolution.memLp_section μ p hp hsym hCK T s x).integrable_sq
          (ae_of_all _ (fun _ ↦ sq_nonneg _)), heq, mul_comm]
  · rw [indicator_of_notMem hs]
    simp only [F, g, AdditiveHeatConvolution.kernel, ite_eq_right hs,
      zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero, zero_mul, lintegral_zero]

end BCCK.FlatWhiteEnergy
