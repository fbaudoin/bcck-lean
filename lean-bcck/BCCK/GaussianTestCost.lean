module
public import BCCK.GivenWickAverage
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Exact Gaussian test cost on the original isonormal probability space -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GaussianTestCost

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

local notation "Z" => PAM.GaussianWickExponential.hilbert D.isometry

/-- The original compensated test has all positive finite real moments. -/
theorem memLp (h : TemporalNoise.Space H) (q : ℝ) (hq : 0 < q) :
    MemLp (Z h) (ENNReal.ofReal q) P := by
  have hm : Measurable (Z h) := by
    unfold PAM.GaussianWickExponential.hilbert
    exact ((Lp.stronglyMeasurable _).measurable.sub_const _).exp
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le]
  have hn (ω : Ω) : ‖Z h ω‖ = Z h ω := Real.norm_of_nonneg (Real.exp_pos _).le
  simp_rw [hn]
  exact PAM.GaussianWickExponential.integrable_hilbert_rpow D.isometry (GivenWickAverage.law D) h q

/-- Testing any nonnegative original (L^p) variable incurs the exact Hilbert cost. -/
theorem lower (F : Ω → ℝ) (h : TemporalNoise.Space H) (p : ℝ) (hp : 1 < p)
    (hf : MemLp F (ENNReal.ofReal p) P) (hF : 0 ≤ᵐ[P] F) :
    Real.exp (-(‖h‖^2 / (2*(p-1)))) * (∫ ω, F ω*Z h ω ∂P) ≤
      lpNorm F (ENNReal.ofReal p) P := by
  let q := p/(p-1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 := zero_lt_one.trans hp
  have hZ : 0 ≤ᵐ[P] Z h := ae_of_all P (fun _ ↦ (Real.exp_pos _).le)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hF hZ hf (memLp D h q hpq.symm.pos)
  have hnorm : (∫ ω, F ω ^ p ∂P)^(1/p) = lpNorm F (ENNReal.ofReal p) P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    rw [one_div]
    congr 1
    apply integral_congr_ae
    filter_upwards [hF] with ω hω
    rw [Real.norm_of_nonneg hω]
  have hcost : (∫ ω, Z h ω ^ q ∂P)^(1/q) = Real.exp (‖h‖^2/(2*(p-1))) := by
    rw [PAM.GaussianWickExponential.integral_hilbert_rpow D.isometry (GivenWickAverage.law D),
      ← Real.exp_mul]
    congr 1
    dsimp only [q]
    have hn : p ≠ 0 := hp0.ne'
    have hd : p-1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp
    ring
  rw [hnorm,hcost] at hh
  calc
    _ ≤ Real.exp (-(‖h‖^2/(2*(p-1)))) *
        (lpNorm F (ENNReal.ofReal p) P * Real.exp (‖h‖^2/(2*(p-1)))) :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
end BCCK.GaussianTestCost
