module
public import BCCK.ColoredChaosConvolution

/-! # One absolute moment majorant for original canonical colored fields -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.ColoredChaosUniformWindow

/-- The explicit source chaos moment majorant on a finite window. -/
def bound (γ r C β p N : ℝ) (T : ℝ≥0) : ℝ :=
  let ρ := ColoredChaosHigherMoments.critical γ r C β p + 1
  (N * ∑' n : ℕ, (Real.sqrt (ColoredChaosHigherMoments.ratio γ r C β p ρ))^n)^p *
    Real.exp ((p*ρ/2)*(T:ℝ))

theorem bound_nonneg (γ r C β p N : ℝ) (hN : 0 ≤ N) (T : ℝ≥0) :
    0 ≤ bound γ r C β p N T := by
  unfold bound
  exact mul_nonneg (Real.rpow_nonneg
    (mul_nonneg hN (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))) _) (Real.exp_pos _).le

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, k t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable)))

local notation "U" => ColoredChaosConvolution.coefficient μ k heat r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- Every original canonical colored field obeys the same window cap
when its initial essential supremum is at most `N`. -/
theorem finite_window (T : ℝ≥0) (p : ℝ) (hp : 2 ≤ p) (N : ℝ) (hN : lpNorm u₀ ∞ μ ≤ N) :
    ∀ s ∈ Ioc (0:ℝ) T, ∀ y : X,
      Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P ∧
      (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ bound γ r C β p N T := by
  intro s hs y
  let sn : ℝ≥0 := ⟨s,hs.1.le⟩
  let ρ := ColoredChaosHigherMoments.critical γ r C β p + 1
  have hρ : ColoredChaosHigherMoments.critical γ r C β p < ρ := by dsimp [ρ]; linarith
  have hρ₀ := (ColoredChaosHigherMoments.critical_nonneg γ r C β p hp hγ hγr hC hD).trans_lt hρ
  have h := ColoredChaosMomentRate.moment_le_exp μ k heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis p hp ρ hρ sn hs.1 y
  have he : (fun ω ↦ |U ((s,ω),y)|^p) =ᵐ[P]
      (fun ω ↦ |ColoredSourceChaosSum.value μ k heat r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis s hs.1 y ω|^p) :=
    (ColoredChaosConvolution.coefficient_ae μ k heat r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis s hs.1 y).mono (fun ω h ↦ congrArg (fun a : ℝ ↦ |a|^p) h)
  refine ⟨h.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hcert := h.2
  rw [ColoredChaosMomentRate.moment, dite_eq_left (show 0 < (sn:ℝ) from hs.1)] at hcert
  apply hcert.trans
  let G := ∑' n : ℕ, (Real.sqrt (ColoredChaosHigherMoments.ratio γ r C β p ρ)) ^ n
  have hG : 0 ≤ G := tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
  have hA := Real.rpow_le_rpow (mul_nonneg lpNorm_nonneg hG)
    (mul_le_mul_of_nonneg_right hN hG) (by linarith : 0 ≤ p)
  have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2
    (div_nonneg (mul_nonneg (by linarith : 0 ≤ p) hρ₀.le) zero_le_two))
  exact mul_le_mul hA hE (Real.exp_pos _).le
    (Real.rpow_nonneg (mul_nonneg (lpNorm_nonneg.trans hN) hG) p)

end BCCK.ColoredChaosUniformWindow
