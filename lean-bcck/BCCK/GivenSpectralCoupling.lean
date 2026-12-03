module

public import BCCK.HilbertWienerTransport
public import PAM.WienerDamping

/-! # Exact action of original spectral damping on homogeneous rescalings -/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GivenSpectralCoupling

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "I" => HilbertWienerTransport.integral D basis

theorem damping_homogeneous (s : ℝ≥0) (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    PAM.WienerDamping.damping G N s (I n (Real.exp (s : ℝ) ^ n • f)) = I n f := by
  have hd (h : HilbertWienerTransport.Kernel H n) :
      PAM.WienerDamping.damping G N s (I n h) = Real.exp (-((n : ℝ) * s)) • I n h :=
    PAM.WienerDamping.damping_integral G N s n (HilbertWienerTransport.kernelEquivalence D basis n h)
  rw [hd, map_smul, smul_smul]
  have he : Real.exp (-((n : ℝ) * s)) * Real.exp (s : ℝ) ^ n = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [he, one_smul]

theorem damping_sum (s : ℝ≥0) (f g : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (U V : Lp ℝ 2 P) (hf : HasSum (fun n ↦ I n (f n)) U)
    (hg : HasSum (fun n ↦ I n (g n)) V) (he : ∀ n, g n = Real.exp (s : ℝ) ^ n • f n) :
    PAM.WienerDamping.damping G N s V = U := by
  have hg' := (PAM.WienerDamping.damping G N s).hasSum hg
  have hterm (n : ℕ) :
      PAM.WienerDamping.damping G N s (I n (g n)) = I n (f n) := by
    rw [he n]
    exact damping_homogeneous D basis s n (f n)
  exact (show HasSum (fun n ↦ I n (f n)) _ by simpa only [Function.comp_apply, hterm] using hg').unique hf

end BCCK.GivenSpectralCoupling
