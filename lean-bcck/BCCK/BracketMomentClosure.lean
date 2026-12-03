module
public import BCCK.MomentAbsorption
public import PAM.LpMomentComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Hölder and absorption for a real-order terminal bracket estimate -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.BracketMomentClosure
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The mixed bracket term is genuinely integrable, with its exact Hölder powers. -/
theorem mixed_le (p : ℝ) (hp : 2 < p) (U A : Ω → ℝ)
    (hU : ∀ ω, 0 ≤ U ω) (hA : ∀ ω, 0 ≤ A ω)
    (hUp : MemLp U (ENNReal.ofReal p) P) (hAp : MemLp A (ENNReal.ofReal (p/2)) P) :
    Integrable (fun ω ↦ U ω^(p-2)*A ω) P ∧
      (∫ ω, U ω^(p-2)*A ω ∂P) ≤ (∫ ω, U ω^p ∂P)^((p-2)/p) *
        (∫ ω, A ω^(p/2) ∂P)^(2/p) := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < p-2 := by linarith
  let q := p/(p-2)
  have hq : 1 < q := (lt_div_iff₀ ha0).mpr (by linarith)
  have hconj : q.HolderConjugate (p/2) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hq, ?_⟩
    dsimp [q]
    field_simp
    ring
  have he (ω : Ω) : (U ω^(p-2))^q = U ω^p := by
    rw [← Real.rpow_mul (hU ω)]
    congr 1
    dsimp [q]
    field_simp
  have hfU : AEStronglyMeasurable (fun ω ↦ U ω^(p-2)) P :=
    (hUp.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  have hUq : MemLp (fun ω ↦ U ω^(p-2)) (ENNReal.ofReal q) P := by
    apply (integrable_norm_rpow_iff hfU
      (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).mp
    have hi := PAM.LpMomentComparison.integrable_abs_rpow hp0 hUp
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ q by linarith),
      Real.norm_of_nonneg (Real.rpow_nonneg (hU _) _), abs_of_nonneg (hU _), he] using hi
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (p/2)) 1 := hconj.ennrealOfReal
  refine ⟨(hUq.mul (r := 1) hAp).integrable le_rfl,?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall (fun ω ↦ Real.rpow_nonneg (hU ω) (p-2)))
    (Eventually.of_forall hA) hUq hAp
  have hq' : 1/q = (p-2)/p := by dsimp [q]; field_simp
  have hp' : 1/(p/2) = 2/p := by field_simp
  simpa only [he,hq',hp'] using hh

/-- If the maximal moment is controlled by the terminal moment, the mixed bracket estimate closes. -/
theorem terminal_bound (p C K : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (X U A : Ω → ℝ) (hU : ∀ ω, 0 ≤ U ω) (hA : ∀ ω, 0 ≤ A ω)
    (hUp : MemLp U (ENNReal.ofReal p) P) (hAp : MemLp A (ENNReal.ofReal (p/2)) P)
    (hMax : (∫ ω, U ω^p ∂P) ≤ K * ∫ ω, |X ω|^p ∂P)
    (hStep : (∫ ω, |X ω|^p ∂P) ≤ C * ∫ ω, U ω^(p-2)*A ω + A ω^(p/2) ∂P) :
    (∫ ω, |X ω|^p ∂P) ≤
      (2*C+(2*(C*K^((p-2)/p)))^(1/(1-(p-2)/p))) * ∫ ω, A ω^(p/2) ∂P := by
  have hp0 : 0 < p := by linarith
  let x := ∫ ω, |X ω|^p ∂P
  let y := ∫ ω, A ω^(p/2) ∂P
  let θ := (p-2)/p
  have hx : 0 ≤ x := integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hy : 0 ≤ y := integral_nonneg (fun ω ↦ Real.rpow_nonneg (hA ω) _)
  have hθ : 0 ≤ θ := div_nonneg (by linarith) hp0.le
  have hθ₁ : θ < 1 := (div_lt_one hp0).mpr (by linarith)
  have hθ₂ : 1 - θ = 2/p := by dsimp [θ]; field_simp; ring
  have ⟨hI,hH⟩ := mixed_le p hp U A hU hA hUp hAp
  have hY : Integrable (fun ω ↦ A ω^(p/2)) P := by
    simpa only [abs_of_nonneg (hA _)] using
      PAM.LpMomentComparison.integrable_abs_rpow (by linarith : 0 < p/2) hAp
  have hPow : (∫ ω, U ω^p ∂P)^θ ≤ K^θ*x^θ := by
    rw [← Real.mul_rpow hK hx]
    exact Real.rpow_le_rpow (integral_nonneg (fun ω ↦ Real.rpow_nonneg (hU ω) _)) hMax hθ
  have hMix : x ≤ (C*K^θ)*x^θ*y^(1-θ)+C*y := by
    calc
      x ≤ C * ∫ ω, U ω^(p-2)*A ω + A ω^(p/2) ∂P := hStep
      _ = C * (∫ ω, U ω^(p-2)*A ω ∂P) + C*y := by rw [integral_add hI hY,mul_add]
      _ ≤ C * ((K^θ*x^θ)*y^(1-θ)) + C*y := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hC
        rw [hθ₂]
        exact hH.trans (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hy _))
      _ = _ := by ring
  exact MomentAbsorption.le_of_mixed x y _ C θ hx hy (by positivity) hC hθ₁ hMix

end BCCK.BracketMomentClosure
