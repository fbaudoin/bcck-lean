module
public import BCCK.ScalarL2BochnerFubini
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-! # Literal scalar sections of genuine probability-space L² Bochner integrals

A genuine integrable curve and its jointly measurable representatives derive
product L¹, almost-sure section integrability, and the actual integral's scalar
representative. No target scalar L² membership or Fubini identity is assumed.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ProbabilityL2BochnerSections
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  (ν : Measure A) [SFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]
  (F : A → Lp ℝ 2 P) (g : A × Ω → ℝ)
  (hF : Integrable F ν) (hg : Measurable g)
  (hrep : ∀ᵐ a ∂ν, F a =ᵐ[P] (fun ω ↦ g (a,ω)))

omit [SFinite ν] in
include hF hg hrep in
/-- Probability turns the genuine L¹(L²) curve into a genuine original scalar product L¹ field. -/
theorem integrable_product : Integrable g (ν.prod P) := by
  let one : Lp ℝ 2 P := Lp.const 2 P (1:ℝ)
  have h := ScalarL2BochnerFubini.integrable_pairing ν P F g hF hg hrep one
  have hOne (ω : Ω) : one ω = 1 := by
    change (AEEqFun.const Ω (1:ℝ) : Ω → ℝ) ω = 1
    exact AEEqFun.coeFn_const_eq Ω 1 ω
  apply h.congr
  exact Filter.Eventually.of_forall (fun q ↦ by
    change one q.2 * g q = g q
    rw [hOne,one_mul])

include hF hg hrep in
/-- Almost every original sample has a genuinely integrable spatial section. -/
theorem sections_integrable : ∀ᵐ ω ∂P, Integrable (fun a ↦ g (a,ω)) ν := by
  have hp := integrable_product ν P F g hF hg hrep
  exact ((integrable_prod_iff (hg.comp measurable_swap).aestronglyMeasurable).mp hp.swap).1

omit [IsProbabilityMeasure P] in
/-- A genuine indicator L² test reads the original set integral of any scalar function. -/
theorem integral_indicator_test (B : Set Ω) (hB : MeasurableSet B) (hfin : P B ≠ ∞)
    (q : Ω → ℝ) :
    (∫ ω, indicatorConstLp 2 hB hfin (1:ℝ) ω * q ω ∂P) = ∫ ω in B, q ω ∂P := by
  rw [← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := (2:ℝ≥0∞))
    (hs := hB) (hμs := hfin) (c := (1:ℝ))] with ω hω
  rw [hω]
  by_cases hb : ω ∈ B <;> simp [hb]

include hF hg hrep in
/-- The actual Bochner integral has the literal original scalar section integral representative.
Spatial section integrability is derived, rather than imposed as an extra hypothesis. -/
theorem integral_ae :
    (∫ a, F a ∂ν : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ ∫ a, g (a,ω) ∂ν) := by
  have hp := integrable_product ν P F g hF hg hrep
  have hq : Integrable (fun ω ↦ ∫ a, g (a,ω) ∂ν) P := hp.integral_prod_right
  let G : Lp ℝ 2 P := ∫ a, F a ∂ν
  have hG : Integrable (G : Ω → ℝ) P := (Lp.memLp G).integrable (by norm_num)
  apply Integrable.ae_eq_of_forall_setIntegral_eq G _ hG hq
  intro B hB hBfin
  let Z : Lp ℝ 2 P := indicatorConstLp 2 hB hBfin.ne (1:ℝ)
  have hPair := ScalarL2BochnerFubini.integrable_pairing ν P F g hF hg hrep Z
  calc
    _ = inner ℝ Z G := by
      rw [PAM.L2Pairing.inner_eq_integral_mul]
      exact (integral_indicator_test P B hB hBfin.ne G).symm
    _ = ∫ a, inner ℝ Z (F a) ∂ν := (integral_inner hF Z).symm
    _ = ∫ a, ∫ ω, Z ω * g (a,ω) ∂P ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with a ha
      rw [PAM.L2Pairing.inner_eq_integral_mul]
      exact integral_congr_ae (ha.mono (fun ω hω ↦ congrArg (Z ω * ·) hω))
    _ = ∫ ω, ∫ a, Z ω * g (a,ω) ∂ν ∂P := integral_integral_swap hPair
    _ = ∫ ω, Z ω * (∫ a, g (a,ω) ∂ν) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω ↦ integral_const_mul (Z ω) _)
    _ = _ := integral_indicator_test P B hB hBfin.ne _

end BCCK.ProbabilityL2BochnerSections
