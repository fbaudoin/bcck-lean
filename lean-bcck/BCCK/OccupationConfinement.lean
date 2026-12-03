module
public import BCCK.BallKilledLaw
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Literal occupation exponent on the actual surviving original paths -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.OccupationConfinement

variable {X A : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [mA : MeasurableSpace A]
  (Q : Measure A) [IsProbabilityMeasure Q] (B : ℝ≥0 → A → X)
  (hB : Measurable (Function.uncurry B)) (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ a ∂Q, Continuous (fun s ↦ B s a))
  (T : ℝ≥0) (z : X) (R : ℝ) (V : X → ℝ) (hV : Measurable V)
  (M : ℝ) (hb : ∀ y, ‖V y‖ ≤ M)
local notation "J" => fun a ↦ ∫ s in Ioo (0:ℝ) T, V (B (Real.toNNReal s) a)
local notation "S" => BallKilledLaw.survives Q B z R T
local notation "qc" => PAM.ProbabilityCompletion.forget Q

omit [SecondCountableTopology X] in
include hB hc hadapt hV hb in
/-- Integrating the original tilt over strict survival retains the exact surviving mass. -/
theorem lower (β : ℝ) (hβ : 0 ≤ β) (m : ℝ) (hm : ∀ y ∈ Metric.ball z R, m ≤ V y) :
    Real.exp (β*(T:ℝ)*m) * (Q.completion).real S ≤
      ∫ a, Real.exp (β*J a) ∂Q := by
  let ν := volume.restrict (Ioo (0:ℝ) T)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hJ (a : A) : ‖J a‖ ≤ M*(T:ℝ) := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (C := M)
      (Eventually.of_forall (fun t : ℝ ↦ hb (B t.toNNReal a)))
    simpa only [ν,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal T.coe_nonneg] using h
  have hMeas : Measurable (J : A → ℝ) := by
    have h : Measurable (Function.uncurry (fun t : ℝ ↦ fun a ↦ V (B t.toNNReal a))) :=
      hV.comp (hB.comp (measurable_fst.real_toNNReal.prodMk measurable_snd))
    exact h.stronglyMeasurable.integral_prod_left.measurable
  let G (a : A) := Real.exp (β*J a)
  have hG : Measurable G := (hMeas.const_mul β).exp
  have hInt : Integrable (G ∘ qc) Q.completion := by
    apply Integrable.of_bound (hG.comp (PAM.ProbabilityCompletion.measurable_forget Q)).aestronglyMeasurable
      (Real.exp (β*(M*T)))
    apply Eventually.of_forall
    intro a
    change ‖Real.exp (β*J (qc a))‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hJ (qc a))) hβ)
  have hS := BallKilledLaw.measurable_survives Q ℱ B hadapt z R T hc
  have hi : (∫ _ in S, Real.exp (β*(T:ℝ)*m) ∂Q.completion) =
      Real.exp (β*(T:ℝ)*m)*(Q.completion).real S := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [← hi, ← PAM.ProbabilityCompletion.integral_eq Q hG.aestronglyMeasurable]
  refine (integral_mono_ae (integrable_const _) hInt.integrableOn ?_).trans
    (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le)) hInt)
  filter_upwards [ae_restrict_mem hS] with a ha
  have hOcc : (T:ℝ)*m ≤ J (qc a) := by
    have hi : Integrable (fun t : ℝ ↦ V (B t.toNNReal (qc a))) ν :=
      Integrable.of_bound ((hV.comp (hB.comp
        (measurable_id.real_toNNReal.prodMk measurable_const))).aestronglyMeasurable) M
        (Eventually.of_forall (fun t ↦ hb (B t.toNNReal (qc a))))
    have hm' : ∀ᵐ t ∂ν, m ≤ V (B t.toNNReal (qc a)) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) T))]
        with t ht
      have ht0 : 0 < t := ht.1
      have ht' : t.toNNReal ≤ T := by
        exact_mod_cast (show (t.toNNReal:ℝ) ≤ T from
          (Real.coe_toNNReal t ht0.le).trans_le ht.2.le)
      exact hm _ (BallKilledLaw.state_mem_ball B z R t.toNNReal (qc a)
        ((WithTop.coe_le_coe.mpr ht').trans_lt ha))
    have h := integral_mono_ae (integrable_const _) hi hm'
    simpa only [ν,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,
      Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal T.coe_nonneg] using h
  exact Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hOcc hβ)
end BCCK.OccupationConfinement
