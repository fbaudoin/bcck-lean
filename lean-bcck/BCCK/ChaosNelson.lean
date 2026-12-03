module
public import BCCK.HilbertWienerTransport
public import PAM.WienerAmbientHypercontractivity

/-! # Sharp real-order bounds for actual homogeneous Wiener integrals -/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.ChaosNelson
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "I" => HilbertWienerTransport.integral D basis

theorem eLpNorm_integral_le (q : ℝ) (hq : 2 ≤ q) (s : ℝ≥0)
    (hs : q ≤ 1 + Real.exp (2 * (s : ℝ))) (n : ℕ)
    (f : HilbertWienerTransport.Kernel H n) :
    eLpNorm (I n f) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * s)) * eLpNorm (I n f) 2 P := by
  let c : ℝ := Real.exp ((n : ℝ) * s)
  have hm := HilbertWienerTransport.aestronglyMeasurable_integral D basis n (c • f)
  have he := PAM.WienerAmbientHypercontractivity.eLpNorm_damping_le G D.indexedNoise q
    (by linarith) s hs (I n (c • f)) hm
  have hd : PAM.WienerDamping.damping G D.indexedNoise s (I n (c • f)) = I n f := by
    calc
      _ = Real.exp (-((n : ℝ) * s)) • I n (c • f) :=
        PAM.WienerAmbientHypercontractivity.damping_integral G D.indexedNoise s n
          (HilbertWienerTransport.kernelEquivalence D basis n (c • f))
      _ = _ := by
        rw [map_smul, smul_smul]
        have hc : Real.exp (-((n : ℝ) * s)) * c = 1 := by
          rw [show c = Real.exp ((n : ℝ) * s) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [hc, one_smul]
  rw [hd, map_smul] at he
  have ha := eLpNorm_congr_ae (Lp.coeFn_smul c (I n f)) (p := 2)
  rw [ha, eLpNorm_const_smul] at he
  simpa only [c, Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using he

/-- The original homogeneous integral obeys Nelson's exact real-order bound. -/
theorem eLpNorm_integral_le_rpow (q : ℝ) (hq : 2 ≤ q) (n : ℕ)
    (f : HilbertWienerTransport.Kernel H n) :
    eLpNorm (I n f) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) * eLpNorm (I n f) 2 P := by
  let s : ℝ≥0 := ⟨Real.log (q - 1) / 2, div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)⟩
  have hs : q ≤ 1 + Real.exp (2 * (s : ℝ)) := by
    change q ≤ 1 + Real.exp (2 * (Real.log (q - 1) / 2))
    rw [show 2 * (Real.log (q - 1) / 2) = Real.log (q - 1) by ring,
      Real.exp_log (by linarith : 0 < q - 1)]
    linarith
  have he : Real.exp ((n : ℝ) * s) = (q - 1) ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < q - 1)]
    congr 1
    change (n : ℝ) * (Real.log (q - 1) / 2) = _
    ring
  simpa only [he] using eLpNorm_integral_le D basis q hq s hs n f

/-- Every original homogeneous integral belongs to the corresponding finite L^q. -/
theorem memLp_integral (q : ℝ) (hq : 2 ≤ q) (n : ℕ)
    (f : HilbertWienerTransport.Kernel H n) :
    MemLp (I n f) (ENNReal.ofReal q) P := by
  exact (eLpNorm_integral_le_rpow D basis q hq n f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top (I n f)))

end BCCK.ChaosNelson
