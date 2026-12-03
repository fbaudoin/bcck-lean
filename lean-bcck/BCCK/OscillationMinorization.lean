module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! The quantitative averaging step in the BGK oscillation argument.
This does not assume or assert that a supplied function is caloric. The two
supermean comparisons remain explicit until derived for the original heat process.
-/
open MeasureTheory Set
@[expose] public section
noncomputable section
namespace BCCK.OscillationMinorization

variable {X I : Type*} [MeasurableSpace X] (μ : Measure X)

/-- A true common minorant of the positive kernels bounds every nonnegative weighted average. -/
theorem lower_integral {E : Set X} (hE : MeasurableSet E) {a : ℝ}
    {k f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hk : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hminor : ∀ᵐ x ∂μ.restrict E, a ≤ k x)
    (hi : Integrable (fun x ↦ k x * f x) μ) (hfi : IntegrableOn f E μ) :
    a * (∫ x in E, f x ∂μ) ≤ ∫ x, k x * f x ∂μ := by
  rw [← integral_const_mul]
  rw [← integral_indicator hE]
  apply integral_mono_ae ((integrable_indicator_iff hE).mpr (hfi.const_mul a)) hi
  have hminor' : ∀ᵐ x ∂μ, x ∈ E → a ≤ k x := (ae_restrict_iff' hE).mp hminor
  filter_upwards [hf, hk, hminor'] with x hfx hx hax
  by_cases he : x ∈ E
  · simp only [indicator_of_mem he]
    exact mul_le_mul_of_nonneg_right (hax he) hfx
  · simp only [indicator_of_notMem he]
    exact mul_nonneg hx hfx

/-- Exact loss of oscillation from a common central slice. Neither the ambient measure nor
its total mass is required finite. Only the common central set has finite measure. -/
theorem contraction {E : Set X} (_hE : MeasurableSet E) (hfin : μ E < ⊤)
    (f : X → ℝ) (hfi : IntegrableOn f E μ) (m M a : ℝ) (u : I → ℝ)
    (hlo : ∀ i, a * (∫ x in E, f x - m ∂μ) ≤ u i - m)
    (hhi : ∀ i, a * (∫ x in E, M - f x ∂μ) ≤ M - u i) (i j : I) :
    |u i - u j| ≤ (1 - a * (μ E).toReal) * (M - m) := by
  have hfm : IntegrableOn (fun x ↦ f x - m) E μ :=
    hfi.sub (integrableOn_const hfin.ne)
  have hMf : IntegrableOn (fun x ↦ M - f x) E μ :=
    (integrableOn_const hfin.ne).sub hfi
  have he : (∫ x in E, f x - m ∂μ) + (∫ x in E, M - f x ∂μ) =
      (μ E).toReal * (M - m) := by
    rw [← integral_add hfm hMf]
    calc
      _ = ∫ _ : X in E, (M - m) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ by ring)
      _ = _ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
        rfl
  have hij := hlo j
  have hji := hhi i
  have hji' := hlo i
  have hij' := hhi j
  rw [abs_le]
  have hea := congrArg (a * ·) he
  constructor <;> nlinarith [hea]

/-- The BGK supermean inequalities and a common killed-kernel lower bound imply the
oscillation contraction, with the literal central-set mass. -/
theorem contraction_of_kernels {E : Set X} (hE : MeasurableSet E) (hfin : μ E < ⊤)
    (f : X → ℝ) (hfi : IntegrableOn f E μ) (m M a : ℝ)
    (hflo : ∀ᵐ x ∂μ, m ≤ f x) (hfhi : ∀ᵐ x ∂μ, f x ≤ M)
    (u : I → ℝ) (k : I → X → ℝ)
    (hkn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ k i x)
    (hkm : ∀ i, ∀ᵐ x ∂μ.restrict E, a ≤ k i x)
    (hil : ∀ i, Integrable (fun x ↦ k i x * (f x - m)) μ)
    (hih : ∀ i, Integrable (fun x ↦ k i x * (M - f x)) μ)
    (hlo : ∀ i, (∫ x, k i x * (f x - m) ∂μ) ≤ u i - m)
    (hhi : ∀ i, (∫ x, k i x * (M - f x) ∂μ) ≤ M - u i) (i j : I) :
    |u i - u j| ≤ (1 - a * (μ E).toReal) * (M - m) := by
  apply contraction μ hE hfin f hfi m M a u
  · intro i
    exact (lower_integral μ hE (hflo.mono (fun _ hx ↦ sub_nonneg.mpr hx))
      (hkn i) (hkm i) (hil i) (hfi.sub (integrableOn_const hfin.ne))).trans (hlo i)
  · intro i
    exact (lower_integral μ hE (hfhi.mono (fun _ hx ↦ sub_nonneg.mpr hx))
      (hkn i) (hkm i) (hih i) ((integrableOn_const hfin.ne).sub hfi)).trans (hhi i)

/-- Positive central mass gives a strict scale-independent contraction whenever its
minorized mass is bounded strictly below one. -/
theorem factor_range {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hav : a * v < 1) :
    0 < 1 - a * v ∧ 1 - a * v < 1 := by
  constructor <;> nlinarith [mul_pos ha hv]

end BCCK.OscillationMinorization
