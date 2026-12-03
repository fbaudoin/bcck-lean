module

public import BCCK.GivenWickKernelAverage

/-! # An individual Wick path coefficient pairs as the exact occupation power -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GivenWickCoefficientPairing

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace A] (Q : Measure A) [IsFiniteMeasure Q]
  (g : A → TemporalNoise.Space H) (hg : StronglyMeasurable g)
  (R : ℝ) (hR : ∀ a, ‖g a‖ ≤ R) (w : A → ℝ) (hw : MemLp w ∞ Q)

local notation "T" => TemporalNoise.Space H
local notation "D" => PAM.WienerDiagonalTensor.diagonal T

omit [CompleteSpace H] in
include hg hR hw in
/-- This is a same-order identity for the actual integrated symmetric tensors. -/
theorem inner_kernel (n : ℕ) (v : T) :
    inner ℝ (GivenWickKernelAverage.kernel Q g w n) (D n v) =
      ∫ a, w a * (inner ℝ v (g a)) ^ n / n.factorial ∂Q := by
  let L := innerSL ℝ (D n v)
  change inner ℝ (∫ a, GivenWickKernelAverage.weighted g w n a ∂Q) (D n v) = _
  rw [real_inner_comm]
  change L (∫ a, GivenWickKernelAverage.weighted g w n a ∂Q) = _
  rw [← L.integral_comp_comm (GivenWickKernelAverage.integrable_kernel Q g w hg R hR hw n)]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  change inner ℝ (D n v) ((w a * (n.factorial : ℝ)⁻¹) • D n (g a)) = _
  rw [real_inner_smul_right]
  change (w a * (n.factorial : ℝ)⁻¹) * inner ℝ (D n v)
    (PAM.OrderedWienerCompatibility.symmetricPure T (fun _ : Fin n ↦ g a)) = _
  rw [PAM.WienerDiagonalTensor.inner_symmetricPure]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end BCCK.GivenWickCoefficientPairing
