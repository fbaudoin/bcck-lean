module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra convolution bounds with integrable singular time kernels

The kernel is measurable, nonnegative on nonnegative time, locally integrable
up to zero and has a finite exponentially weighted integral. No bound or
continuity at zero is required. Every convolution section is proved integrable.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace PAM.VolterraLaplace

/-- The exponentially weighted half-line integral. -/
def laplace (k : ℝ → ℝ) (ρ : ℝ) : ℝ := ∫ r in Ioi 0, Real.exp (-ρ * r) * k r

/-- Causal convolution on the original positive time interval. -/
def convolution (k f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioc 0 t, k (t - s) * f s

/-- Integrated convolution powers, starting from the constant function one. -/
def iterate (k : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => convolution k (iterate k n)

/-- Nonnegative kernels have nonnegative Laplace integrals. -/
theorem laplace_nonneg (k : ℝ → ℝ) (ρ : ℝ) (hk : ∀ r ≥ 0, 0 ≤ k r) :
    0 ≤ laplace k ρ := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  exact mul_nonneg (Real.exp_pos _).le (hk r hr.le)

/-- A finite weighted half-line integral already gives integrability up to zero
on every bounded horizon. Multiplication by the reciprocal exponential is
bounded on that horizon; the kernel itself need not be bounded. -/
theorem integrableOn_of_integrable_laplace (k : ℝ → ℝ) (ρ t : ℝ) (ht : 0 ≤ t)
    (hi : IntegrableOn (fun r ↦ Real.exp (-ρ * r) * k r) (Ioi 0)) :
    IntegrableOn k (Ioc 0 t) := by
  have hlocal := hi.mono_set (show Ioc 0 t ⊆ Ioi 0 from fun _ h ↦ h.1)
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hlocal
  have h := hint.continuousOn_mul
    (show ContinuousOn (fun r ↦ Real.exp (ρ * r)) (uIcc 0 t) by fun_prop)
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h).congr_fun
  · intro r _
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, show ρ * r + -ρ * r = 0 by ring,
      Real.exp_zero, one_mul]
  · exact measurableSet_Ioc

/-- Reflection preserves actual interval integrability, including a singularity at zero. -/
theorem integrable_reflection (k : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hi : IntegrableOn k (Ioc 0 t)) : IntegrableOn (fun s ↦ k (t - s)) (Ioc 0 t) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi
  have h' := (h.comp_sub_left t).symm
  simp only [sub_zero, sub_self] at h'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h'

/-- The exponential test convolution is genuinely integrable on each horizon. -/
theorem integrable_exp_convolution (k : ℝ → ℝ) (ρ t : ℝ) (ht : 0 ≤ t)
    (hi : IntegrableOn k (Ioc 0 t)) :
    IntegrableOn (fun s ↦ k (t - s) * Real.exp (ρ * s)) (Ioc 0 t) := by
  have hr := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (integrable_reflection k t ht hi)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hr.mul_continuousOn (by fun_prop))

/-- Exponential conjugation and reflection give the exact truncated Laplace integral. -/
theorem convolution_exp_eq (k : ℝ → ℝ) (ρ t : ℝ) (ht : 0 ≤ t) :
    convolution k (fun s ↦ Real.exp (ρ * s)) t =
      Real.exp (ρ * t) * ∫ r in Ioc 0 t, Real.exp (-ρ * r) * k r := by
  rw [convolution, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht]
  calc
    _ = ∫ s in 0..t, Real.exp (ρ * t) *
        (Real.exp (-ρ * (t - s)) * k (t - s)) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add, show ρ * t + -ρ * (t - s) = ρ * s by ring]
      exact mul_comm _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun r ↦ Real.exp (-ρ * r) * k r) (a := 0) (b := t) t)

/-- Truncating a nonnegative weighted kernel can only decrease its Laplace integral. -/
theorem truncated_laplace_le (k : ℝ → ℝ) (ρ t : ℝ) (hk : ∀ r ≥ 0, 0 ≤ k r)
    (hi : IntegrableOn (fun r ↦ Real.exp (-ρ * r) * k r) (Ioi 0)) :
    (∫ r in Ioc 0 t, Real.exp (-ρ * r) * k r) ≤ laplace k ρ := by
  apply setIntegral_mono_set hi
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun r hr ↦ mul_nonneg (Real.exp_pos _).le (hk r hr.le))
  · exact Filter.Eventually.of_forall (fun r hr ↦ hr.1)

/-- The one-step Laplace estimate uses local integrability rather than boundedness. -/
theorem convolution_exp_le (k : ℝ → ℝ) (ρ t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ r ≥ 0, 0 ≤ k r)
    (hi : IntegrableOn (fun r ↦ Real.exp (-ρ * r) * k r) (Ioi 0)) :
    convolution k (fun s ↦ Real.exp (ρ * s)) t ≤ Real.exp (ρ * t) * laplace k ρ := by
  rw [convolution_exp_eq k ρ t ht]
  exact mul_le_mul_of_nonneg_left (truncated_laplace_le k ρ t hk hi) (Real.exp_pos _).le

/-- The convolution is measurable as an actual parameter integral. -/
theorem measurable_convolution (k f : ℝ → ℝ) (hk : Measurable k) (hf : Measurable f) :
    Measurable (convolution k f) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} := by
    measurability
  have h : StronglyMeasurable (fun p : ℝ × ℝ ↦
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
        (fun p ↦ k (p.1 - p.2) * f p.2) p) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)).stronglyMeasurable.indicator hm
  have hi := StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))
    (f := fun t s ↦ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
      (fun p ↦ k (p.1 - p.2) * f p.2) (t, s)) h
  convert hi.measurable using 1
  ext t
  rw [convolution, ← integral_indicator measurableSet_Ioc]
  congr 1

/-- Exponential domination proves the genuine integrability of a convolution section. -/
theorem integrable_convolution (k f : ℝ → ℝ) (ρ C t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ r ≥ 0, 0 ≤ k r) (hm : Measurable f)
    (hi : IntegrableOn k (Ioc 0 t))
    (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ C * Real.exp (ρ * s)) :
    IntegrableOn (fun s ↦ k (t - s) * f s) (Ioc 0 t) := by
  have hki := integrable_reflection k t ht hi
  apply ((integrable_exp_convolution k ρ t ht hi).const_mul C).mono'
    (hki.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro s hs
  change ‖k (t - s) * f s‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (hk _ (sub_nonneg.mpr hs.2))]
  calc
    _ ≤ k (t - s) * (C * Real.exp (ρ * s)) :=
      mul_le_mul_of_nonneg_left (hf s hs) (hk _ (sub_nonneg.mpr hs.2))
    _ = _ := by ring

/-- A nonnegative exponentially bounded input gives the sharp one-step majorant. -/
theorem convolution_le (k f : ℝ → ℝ) (ρ C t : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hk : ∀ r ≥ 0, 0 ≤ k r) (hm : Measurable f)
    (hi : IntegrableOn k (Ioc 0 t))
    (hLap : IntegrableOn (fun r ↦ Real.exp (-ρ * r) * k r) (Ioi 0))
    (hf0 : ∀ s ≥ 0, 0 ≤ f s) (hf : ∀ s ≥ 0, f s ≤ C * Real.exp (ρ * s)) :
    convolution k f t ≤ C * Real.exp (ρ * t) * laplace k ρ := by
  have hfi := integrable_convolution k f ρ C t ht hk hm hi (fun s hs ↦ by
    rw [Real.norm_of_nonneg (hf0 s hs.1.le)]
    exact hf s hs.1.le)
  calc
    _ ≤ ∫ s in Ioc 0 t, C * (k (t - s) * Real.exp (ρ * s)) := by
      apply setIntegral_mono_on hfi
        ((integrable_exp_convolution k ρ t ht hi).const_mul C) measurableSet_Ioc
      intro s hs
      calc
        _ ≤ k (t - s) * (C * Real.exp (ρ * s)) :=
          mul_le_mul_of_nonneg_left (hf s hs.1.le) (hk _ (sub_nonneg.mpr hs.2))
        _ = _ := by ring
    _ = C * convolution k (fun s ↦ Real.exp (ρ * s)) t := integral_const_mul _ _
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (convolution_exp_le k ρ t ht hk hLap) hC

/-- Integrated convolution powers are measurable. -/
theorem measurable_iterate (k : ℝ → ℝ) (hk : Measurable k) (n : ℕ) :
    Measurable (iterate k n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_convolution k _ hk ih

/-- Integrated convolution powers remain nonnegative. -/
theorem iterate_nonneg (k : ℝ → ℝ) (hk : ∀ r ≥ 0, 0 ≤ k r) (n : ℕ) (t : ℝ) :
    0 ≤ iterate k n t := by
  induction n generalizing t with
  | zero => exact zero_le_one
  | succ n ih =>
    apply setIntegral_nonneg measurableSet_Ioc
    intro s hs
    exact mul_nonneg (hk _ (sub_nonneg.mpr hs.2)) (ih s)

/-- The integrated convolution iteration obeys the exact Laplace-power bound.
The local hypothesis permits unbounded integrable singularities near zero. -/
theorem iterate_le (k : ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hm : Measurable k)
    (hk : ∀ r ≥ 0, 0 ≤ k r) (hi : ∀ t ≥ 0, IntegrableOn k (Ioc 0 t))
    (hLap : IntegrableOn (fun r ↦ Real.exp (-ρ * r) * k r) (Ioi 0))
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    iterate k n t ≤ Real.exp (ρ * t) * laplace k ρ ^ n := by
  induction n generalizing t with
  | zero => simpa only [iterate, pow_zero, mul_one] using
      (Real.one_le_exp_iff.mpr (mul_nonneg hρ ht))
  | succ n ih =>
    have h := convolution_le k (iterate k n) ρ (laplace k ρ ^ n) t ht
      (pow_nonneg (laplace_nonneg k ρ hk) n) hk (measurable_iterate k hm n) (hi t ht)
      hLap (fun s _ ↦ iterate_nonneg k hk n s)
      (fun s hs ↦ by simpa only [mul_comm] using ih s hs)
    simpa only [iterate, pow_succ, mul_assoc, mul_left_comm] using h

/-- Summing the Laplace-power bounds gives the geometric renewal refinement. -/
theorem tsum_le_geometric (a : ℕ → ℝ) (A c q t ρ : ℝ)
    (_hA : 0 ≤ A) (hc : 0 ≤ c) (hq : 0 ≤ q) (hsmall : c * q < 1)
    (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤ A * c ^ n * (Real.exp (ρ * t) * q ^ n)) :
    (∑' n, a n) ≤ A * Real.exp (ρ * t) / (1 - c * q) := by
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg hc hq) hsmall)
    |>.mul_left (A * Real.exp (ρ * t))
  have hb (n : ℕ) : a n ≤ (A * Real.exp (ρ * t)) * (c * q) ^ n := by
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hbound n
  have hs : Summable a := hg.summable.of_nonneg_of_le ha hb
  have h := hs.tsum_le_tsum hb hg.summable
  simpa only [hg.tsum_eq, div_eq_mul_inv] using h

end PAM.VolterraLaplace
