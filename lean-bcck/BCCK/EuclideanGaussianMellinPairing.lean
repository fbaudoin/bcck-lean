module
public import BCCK.EuclideanGaussianSemigroup
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Absolute space-time integrability for Gaussian Mellin pairings -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianMellinPairing

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "τ" => (volume.restrict (Ioi (0:ℝ)))
local notation "p" => sourceKernel n
local notation "C" => upperConstant n
local notation "ρ" => (n:ℝ)/2

/-- The literal heat Mellin pairing kernel with the original normalization still outside. -/
def mixed (γ : ℝ) (g : Xₙ → ℂ) (z : ℝ × Xₙ) : ℂ :=
  ((z.1^(γ-1) * p z.1 0 z.2 : ℝ) : ℂ) * g z.2

/-- The original heat Mellin pairing is absolutely integrable jointly in time and
space for any bounded integrable complex test and admissible positive order. -/
theorem integrable_mixed (γ : ℝ) (hγ : 0 < γ) (hsub : γ < ρ)
    (g : Xₙ → ℂ) (hg : Measurable g) (hgi : Integrable g νₙ) (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M) :
    Integrable (mixed n γ g) ((τ).prod νₙ) := by
  let Q := mixed n γ g
  have hMeas : Measurable Q := by
    unfold Q mixed
    exact (Complex.continuous_ofReal.measurable.comp ((measurable_fst.pow_const _).mul
      ((properties n).measurable.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))))).mul (hg.comp measurable_snd)
  have hn (t : ℝ) (ht : 0 < t) (x : Xₙ) :
      ‖Q (t,x)‖ = t^(γ-1) * p t 0 x * ‖g x‖ := by
    change ‖((t^(γ-1) * p t 0 x : ℝ) : ℂ)*g x‖ = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) ((properties n).nonneg t ht 0 x))]
  have hrow (t : ℝ) (ht : 0 < t) : Integrable (fun x ↦ p t 0 x) νₙ :=
    HeatL2Operator.integrable_kernel_row νₙ (p t) ((properties n).mass t ht) 0
  have hgprod (t : ℝ) (ht : 0 < t) : Integrable (fun x : Xₙ ↦ Q (t,x)) νₙ := by
    have h := ((hrow t ht).const_mul (t^(γ-1))).ofReal.mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall hM)
    exact h
  let L := fun t : ℝ ↦ ∫ x : Xₙ, ‖Q (t,x)‖ ∂νₙ
  have hLm : AEStronglyMeasurable L τ := hMeas.aestronglyMeasurable.norm.integral_prod_right'
  have hLnonneg (t : ℝ) : 0 ≤ L t := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hnear (t : ℝ) (ht : 0 < t) : L t ≤ M * t^(γ-1) := by
    calc
      _ ≤ ∫ x : Xₙ, (t^(γ-1)*p t 0 x)*M ∂νₙ := by
        apply integral_mono (hgprod t ht).norm (((hrow t ht).const_mul _).mul_const _)
        intro x
        change ‖Q (t,x)‖ ≤ t^(γ-1)*p t 0 x*M
        rw [hn t ht x]
        exact mul_le_mul_of_nonneg_left (hM x)
          (mul_nonneg (Real.rpow_nonneg ht.le _) ((properties n).nonneg t ht 0 x))
      _ = _ := by
        rw [integral_mul_const,integral_const_mul,(properties n).mass t ht, mul_one,mul_comm]
  have hfar (t : ℝ) (ht : 0 < t) :
      L t ≤ (C * ∫ x : Xₙ, ‖g x‖ ∂νₙ) * t^(γ-1-ρ) := by
    have hp (x : Xₙ) : t^(γ-1)*p t 0 x ≤ C*t^(γ-1-ρ) := by
      have h := mul_le_mul_of_nonneg_left (uniform_upper n t ht 0 x) (Real.rpow_nonneg ht.le (γ-1))
      rw [show γ-1-ρ = (γ-1)+(-ρ) by ring,Real.rpow_add ht]
      convert h using 1
      ring
    calc
      _ ≤ ∫ x : Xₙ, C*t^(γ-1-ρ)*‖g x‖ ∂νₙ := by
        apply integral_mono (hgprod t ht).norm (hgi.norm.const_mul _)
        intro x
        change ‖Q (t,x)‖ ≤ C*t^(γ-1-ρ)*‖g x‖
        rw [hn t ht x]
        exact mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; ring
  have hsplit : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)
  have hLnear : IntegrableOn L (Ioc (0:ℝ) 1) := by
    have hI : IntegrableOn (fun t : ℝ ↦ t^(γ-1)) (Ioc (0:ℝ) 1) := by
      rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    apply (hI.const_mul M).mono' (hLm.mono_measure (Measure.restrict_mono (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht ↦ ht.1) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hLnonneg t)]
    exact hnear t ht.1
  have hLfar : IntegrableOn L (Ioi (1:ℝ)) := by
    have hI := integrableOn_Ioi_rpow_of_lt (show γ-1-ρ < -1 by linarith) zero_lt_one
    apply (hI.const_mul (C * ∫ x : Xₙ, ‖g x‖ ∂νₙ)).mono'
      (hLm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hLnonneg t)]
    exact hfar t (zero_lt_one.trans ht)
  apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
  exact ⟨(ae_restrict_mem measurableSet_Ioi).mono hgprod, hsplit ▸ hLnear.union hLfar⟩

end BCCK.EuclideanGaussianMellinPairing
