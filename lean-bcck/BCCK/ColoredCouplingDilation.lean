module
public import BCCK.HeatChainDilation

/-! # The actual ordered colored kernel under the effective change of coupling -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.ColoredCouplingDilation
variable {X : Type*}

private theorem chain_mul (p : ℝ → X → X → ℝ) (v : ℝ → X → ℝ)
    (c β : ℝ) (n : ℕ) (w : Fin n → ℝ × X) (t : ℝ) (x : X) :
    WhiteHeatChainRecursion.chain p v (c*β) n w t x =
      c^n * WhiteHeatChainRecursion.chain p v β n w t x := by
  induction n generalizing t x with
  | zero => simp only [WhiteHeatChainRecursion.chain, pow_zero, one_mul]
  | succ n ih =>
    simp only [WhiteHeatChainRecursion.chain]
    split
    · rw [ih, pow_succ]
      ring
    · exact (mul_zero _).symm

variable [MeasurableSpace X]
  (μ : Measure X) (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hs : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (f : X → ℝ)

include ha hb hm hs in
/-- The unnormalized coordinate dilation and the exact coupling factor hold at every tuple. -/
theorem raw (c β : ℝ) (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X)
    (u : Fin n → ℝ) (z : Fin n → X) :
    ColoredHeatTensor.raw μ p (f ∘ S) (c*(β*b⁻¹)) n t x (u,z) =
      c^n * ColoredHeatTensor.raw μ p f β n (a*t) (S x)
        ((fun i ↦ a*u i),fun i ↦ S (z i)) := by
  rw [HeatChainDilation.colored_raw μ S a b ha hb hm p hs f β n u z t ht x]
  exact chain_mul p (HeatInitialProfile.value μ p (f ∘ S)) c (β*b⁻¹) n
    (fun i ↦ (u i,z i)) t x

end BCCK.ColoredCouplingDilation
