module
public import BCCK.WhiteHeatChainRecursion
public import BCCK.ColoredHeatTensor
public import BCCK.MeasuredHeatDilation

/-! # Literal heat-chain dilation at every original time and ordered degree -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.HeatChainDilation
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (f : X → ℝ)

local notation "F" => HeatInitialProfile.value μ p f
local notation "G" => HeatInitialProfile.value μ p (f ∘ S)

include ha hb hm hscale

/-- The actual zero-degree heat average keeps the original initial profile under dilation. -/
theorem initial (t : ℝ) (ht : 0 < t) (x : X) : F (a*t) (S x) = G t x := by
  rw [HeatInitialProfile.value, HeatInitialProfile.value, ite_eq_left (mul_pos ha ht),
    ite_eq_left ht, HeatSpatialSmoothing.average, HeatSpatialSmoothing.average]
  exact MeasuredHeatDilation.integral_eq μ S b hb hm p ht hscale f x

/-- The actual raw time-ordered finite heat chains transform before noise renormalization. -/
theorem chain (β : ℝ) (n : ℕ) (w : Fin n → ℝ × X) (t : ℝ) (ht : 0 < t) (x : X) :
    WhiteHeatChainRecursion.chain p F β n (fun j ↦ (a*(w j).1,S (w j).2)) (a*t) (S x) =
      WhiteHeatChainRecursion.chain p G (β*b⁻¹) n w t x := by
  induction n generalizing t x with
  | zero => exact initial μ S a b ha hb hm p hscale f t ht x
  | succ n ih =>
    let s := (w (Fin.last n)).1
    let y := (w (Fin.last n)).2
    have he : (0 < a*s ∧ a*s < a*t) ↔ (0 < s ∧ s < t) := by
      rw [mul_pos_iff_of_pos_left ha, mul_lt_mul_iff_right₀ ha]
    simp only [WhiteHeatChainRecursion.chain]
    change (if 0 < a*s ∧ a*s < a*t then β * p (a*t-a*s) (S x) (S y) *
      WhiteHeatChainRecursion.chain p F β n (fun j ↦ (a*(w j.castSucc).1,S (w j.castSucc).2))
        (a*s) (S y) else 0) =
      if 0 < s ∧ s < t then β*b⁻¹ * p (t-s) x y *
        WhiteHeatChainRecursion.chain p G (β*b⁻¹) n (fun j ↦ w j.castSucc) s y else 0
    by_cases hs : 0 < s ∧ s < t
    · rw [ite_eq_left (he.mpr hs), ite_eq_left hs, ← mul_sub, hscale (t-s) (sub_pos.mpr hs.2) x y,
        ih (fun j ↦ w j.castSucc) s hs.1 y]
      ring
    · rw [ite_eq_right (fun h ↦ hs (he.mp h)), ite_eq_right hs]

/-- The exact original separated colored raw test has the same pointwise transport,
including every tuple outside the strict time simplex. -/
theorem colored_raw (β : ℝ) (n : ℕ) (u : Fin n → ℝ) (z : Fin n → X)
    (t : ℝ) (ht : 0 < t) (x : X) :
    ColoredHeatTensor.raw μ p f β n (a*t) (S x) ((fun j ↦ a*u j),fun j ↦ S (z j)) =
      ColoredHeatTensor.raw μ p (f ∘ S) (β*b⁻¹) n t x (u,z) :=
  chain μ S a b ha hb hm p hscale f β n (fun j ↦ (u j,z j)) t ht x

end BCCK.HeatChainDilation
