module

public import BCCK.WhiteChaosMomentRate

/-! # A uniform positive-window moment cap for the original white solution -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace BCCK.WhiteChaosUniformWindow

/-- A fixed distance above the exact damping threshold. -/
def damping (r C β p : ℝ) : ℝ :=
  (WhiteChaosHigherMoments.whiteConstant r C * (p-1) * β^2)^(1-r)⁻¹ + 1

/-- The original geometric-series bound at a common initial essential norm cap. -/
def cap (r C β p N T : ℝ) : ℝ :=
  let ρ := damping r C β p
  let a := (p-1)*(β^2*WhiteHeatChainEnergy.lagConstant r C ρ)
  (N * (∑' n : ℕ, (Real.sqrt a)^n))^p * Real.exp ((p*ρ/2)*T)

theorem cap_nonneg (r C β p N T : ℝ) (hN : 0 ≤ N) : 0 ≤ cap r C β p N T := by
  unfold cap
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hN
    (tsum_nonneg fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)) _) (Real.exp_nonneg _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (h : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C*t^(-r)) (hr : r < 1) (hC : 0 ≤ C)
  (β : ℝ) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (f : X → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
  (u : WhiteMildCompetitor.Solution μ p (h).measurable D basis f β)

include hu hr hC hf hfb in
/-- The actual original mild moment has the same fixed scalar cap for every
given noise realization, basis and profile below the essential norm cap. -/
theorem finite_window (q N : ℝ) (hq : 2 ≤ q) (hN : lpNorm f ∞ μ ≤ N)
    (T t : ℝ≥0) (ht : 0 < (t:ℝ)) (htT : t ≤ T) (x : X) :
    Integrable (fun ω ↦ |u.value ((t,x),ω)|^q) Q ∧
      (∫ ω, |u.value ((t,x),ω)|^q ∂Q) ≤ cap r C β q N T := by
  let ρ := damping r C β q
  have hρ : (WhiteChaosHigherMoments.whiteConstant r C * (q-1) * β^2)^(1-r)⁻¹ < ρ := by
    dsimp [ρ, damping]
    linarith
  have hρ0 := (WhiteChaosMomentRate.critical_nonneg r C β q hq hr hC).trans_lt hρ
  obtain ⟨hi, hb⟩ := WhiteChaosMomentRate.moment_le_exp μ p h.measurable h.nonneg h.mass
    h.symmetric h.chapman r C hu hr hC β f hf hfb D basis u q hq ρ hρ t ht x
  refine ⟨hi, hb.trans ?_⟩
  let A := ∑' n : ℕ,
    (Real.sqrt ((q-1)*(β^2*WhiteHeatChainEnergy.lagConstant r C ρ)))^n
  have hA : 0 ≤ A := tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
  change (lpNorm f ∞ μ * A)^q * Real.exp ((q*ρ/2)*(t:ℝ)) ≤
    (N*A)^q * Real.exp ((q*ρ/2)*(T:ℝ))
  apply mul_le_mul
  · exact Real.rpow_le_rpow (mul_nonneg lpNorm_nonneg hA)
      (mul_le_mul_of_nonneg_right hN hA) (by linarith)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (by positivity))
  · exact Real.exp_nonneg _
  · exact Real.rpow_nonneg (mul_nonneg (lpNorm_nonneg.trans hN) hA) _

end BCCK.WhiteChaosUniformWindow
