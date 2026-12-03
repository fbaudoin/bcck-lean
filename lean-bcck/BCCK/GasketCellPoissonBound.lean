module
public import BCCK.GasketCellTestPair
public import BCCK.GasketCompactHarmonicResidual
public import BCCK.GasketDyadicArithmetic

/-! # Pointwise size of the forced residual of harmonic replacement on a physical cell -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellPoissonBound
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketNormalizedMeasure GasketPhysicalZeroTest GasketDyadicCellPartition
open GasketCompactHarmonicResidual GasketScaledCellFormLimit GasketCellTestPair
open GasketContinuousEnergy GasketHeatEvaluation GasketDimensions GasketDyadicArithmetic

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion

/-- The original cell residual is controlled by the true bounded weak-generator
source, with the physical walk scale and no derivative of the spatial data. -/
theorem exists_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (n : ℕ) (w : Words n)
      (u : Domain) (g : Lp ℝ 2 μ) (B : ℝ),
      (∀ᵐ x ∂μ, |g x| ≤ B) →
      (∀ v : Domain, 𝓔 u v = -inner ℝ g (j v)) →
      ∀ z : Compact,
        |(residual (onCell m u n w)).val z| ≤ C*((2:ℝ)^m)^walk*B := by
  obtain ⟨M,hM,hMt,hMbound⟩ := GasketUnitCellMass.unit_mass_bounds
  refine ⟨M.toReal,ENNReal.toReal_pos hM.ne' hMt.ne,fun m n w u g B hg hw z ↦ ?_⟩
  let f := onCell m u n w
  let v := residual f
  have hf : formEnergy f < ∞ := onCell_finite m u n w
  have hv : formEnergy v.val < ∞ := residual_finite f hf
  let q := lift m n w v hv
  let K := scaledCellSet m n w
  let A := Real.sqrt (formEnergy v.val).toReal
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by
    have h : ∀ᵐ x ∂μ, 0 ≤ B :=
      hg.mono (fun x hx ↦ (abs_nonneg (g x)).trans hx)
    let : NeZero μ := ⟨fun hm ↦ by
      have h := compact_mass
      rw [hm] at h
      simp at h⟩
    obtain ⟨_,hB⟩ := h.exists
    exact hB
  have qAE : (j q : Space → ℝ) =ᵐ[μ] test m n w v := by
    have hq := evaluation_ae q
    exact hq.trans (Eventually.of_forall (profile_lift m n w v hv))
  have hqbound (x : Space) : |test m n w v x| ≤ A := by
    by_cases hx : x ∈ K
    · obtain ⟨a,rfl⟩ := hx
      rw [test_on_cell]
      exact pointwise_bound f hf a
    · rw [test_off_cell _ _ _ _ _ hx,abs_zero]
      exact hA
  have hm : (μ).real K ≤ (3:ℝ)^m*M.toReal := by
    change (μ).real (scaledCellSet m n w) ≤ _
    rw [Measure.real,scaledCellSet_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMt.ne (hMbound n w).2) (by positivity)
  have hmeasure : MeasurableSet K := measurable_scaledCellSet m n w
  have hpair := form_lift m n w v hv u
  rw [residual_pair f hf,hw q,PAM.L2Pairing.inner_eq_integral_mul] at hpair
  have he : (∫ x, g x * (j q) x ∂μ) = ∫ x in K, g x * test m n w v x ∂μ := by
    rw [← integral_indicator hmeasure]
    apply integral_congr_ae
    filter_upwards [qAE] with x hx
    rw [hx]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK,test_off_cell _ _ _ _ _ hxK,mul_zero]
  rw [he] at hpair
  have hbound : ‖∫ x in K, g x * test m n w v x ∂μ‖ ≤ (μ).real K*(B*A) := by
    have hK : μ K < ∞ := by
      change μ (scaledCellSet m n w) < ∞
      rw [scaledCellSet_mass]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hMbound n w).2.trans_lt hMt)
    let : IsFiniteMeasure ((μ).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hae : ∀ᵐ x ∂((μ).restrict K), ‖g x * test m n w v x‖ ≤ B*A := by
      apply ae_restrict_of_ae
      filter_upwards [hg] with x hx
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul hx (hqbound x) (abs_nonneg _) hB
    simpa only [Measure.real,Measure.restrict_apply_univ,mul_comm (B*A)] using
      norm_integral_le_of_norm_le_const hae
  have hE : A^2 = (formEnergy v.val).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hθ : 0 < (5/3:ℝ)^m := by positivity
  have hineq : A^2 ≤ (5/3:ℝ)^m*(((3:ℝ)^m*M.toReal)*(B*A)) := by
    rw [hE,← hpair]
    have hs : -(∫ x in K, g x * test m n w v x ∂μ) ≤
        (μ).real K*(B*A) := by
      exact (neg_le_abs _).trans (Real.norm_eq_abs _ ▸ hbound)
    exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hB hA))) hθ.le
  by_cases ha : A = 0
  · have hvz := pointwise_bound f hf z
    change |v.val z| ≤ A at hvz
    rw [ha] at hvz
    exact hvz.trans (by positivity)
  have ha' : 0 < A := lt_of_le_of_ne hA (Ne.symm ha)
  have hquot : A ≤ M.toReal * ((2:ℝ)^m)^walk * B := by
    have hfactors : (5/3:ℝ)^m*(3:ℝ)^m = (5:ℝ)^m := by
      rw [← mul_zpow]
      norm_num
    apply (mul_le_mul_iff_right₀ ha').mp
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hineq
      _ = A*(M.toReal * ((2:ℝ)^m)^walk * B) := by
        rw [scale_walk,← hfactors]
        ring
  exact (pointwise_bound f hf z).trans hquot

end BCCK.GasketCellPoissonBound
