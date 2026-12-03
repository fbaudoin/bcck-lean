module
public import BCCK.GasketEnergyProducts
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Compactly supported approximants with bounded form energy -/

@[expose] public section
open Filter Function MeasureTheory
open Set hiding inclusion
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyBoundedCore
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyDensity
open GasketEnergyCutoffs GasketEnergyProducts

local notation "ν" => normalized
local notation "E" => GasketInfiniteEnergy.energy

/-- Cutoffs and scalar truncations yield a compactly supported sequence converging in L²
with a common finite energy bound, even when the target function is unbounded. -/
theorem exists_bounded_approximants (u : Space → ℝ) (hu : Continuous u)
    (hu₂ : MemLp u 2 ν) (huE : E u < ∞) :
    ∃ (g : ℕ → C(Space,ℝ)) (hg : ∀ n, MemLp (g n) 2 ν) (M : ℝ≥0∞),
      M < ∞ ∧ (∀ n, HasCompactSupport (g n)) ∧ (∀ n, E (g n) ≤ M) ∧
      Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hu₂.toLp u)) := by
  let : IsFiniteMeasureOnCompacts ν := finiteOnCompacts
  obtain ⟨φ,C,hC,hφs,hφR,hφ1,hφE⟩ := exists_expanding_cutoffs
  have hk (n : ℕ) : ∃ k ≥ n, ENNReal.ofReal ((n:ℝ)^2)*E (φ k) ≤ 1 := by
    have h : Tendsto (fun k : ℕ ↦ (n:ℝ)^2 * (3/5:ℝ)^k * C.toReal) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)).const_mul ((n:ℝ)^2)).mul_const C.toReal
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
    refine ⟨k,hk,?_⟩
    rw [hφE,← ENNReal.ofReal_toReal hC.ne,← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^2*(3/5:ℝ)^k)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hk'.le
  choose k hk hsmall using hk
  let χ : ℕ → ℝ → ℝ := fun n t ↦ min (max t (-(n:ℝ))) n
  have hχ (n : ℕ) : LipschitzWith 1 (χ n) :=
    (LipschitzWith.id.max_const (-(n:ℝ))).min_const n
  have hχ0 (n : ℕ) : χ n 0 = 0 := by
    change min (max 0 (-(n:ℝ))) n = 0
    rw [max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg n)),min_eq_left (Nat.cast_nonneg n)]
  have hcon (n : ℕ) (x y : ℝ) : |χ n x - χ n y| ≤ |x-y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (hχ n).dist_le_mul x y
  have hχabs (n : ℕ) (x : ℝ) : |χ n x| ≤ |x| := by
    simpa only [hχ0,sub_zero] using hcon n x 0
  have hχbound (n : ℕ) (x : ℝ) : |χ n x| ≤ n := by
    apply abs_le.mpr
    exact ⟨le_min (le_max_right _ _) ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)),min_le_right _ _⟩
  let g : ℕ → C(Space,ℝ) := fun n ↦
    ⟨(χ n ∘ u) * (φ (k n) : Space → ℝ), ((hχ n).continuous.comp hu).mul (φ (k n)).continuous⟩
  have hgs (n : ℕ) : HasCompactSupport (g n) := by
    apply HasCompactSupport.of_support_subset_isCompact (hφs (k n))
    intro x hx
    apply subset_closure
    by_contra h
    apply hx
    have hz : φ (k n) x = 0 := Function.notMem_support.mp h
    change χ n (u x) * φ (k n) x = 0
    rw [hz,mul_zero]
  have hg (n : ℕ) : MemLp (g n) 2 ν := (g n).continuous.memLp_of_hasCompactSupport (hgs n)
  have hgE (n : ℕ) : E (g n) ≤ 2*(1+E u) := by
    have H := energy_product (χ n ∘ u) (φ (k n)) (n:ℝ) 1 (fun x ↦ hχbound n (u x))
      (fun x ↦ (abs_of_nonneg (hφR _ x).1).symm ▸ (hφR _ x).2)
    have H' := GasketInfiniteEnergy.energy_contraction (χ n) (hcon n) u
    have hle := mul_le_mul' (le_rfl (a := (2:ℝ≥0∞))) (add_le_add (hsmall n)
      (mul_le_mul' (le_rfl (a := ENNReal.ofReal ((1:ℝ)^2))) H'))
    exact H.trans (by simpa only [one_pow,ENNReal.ofReal_one,one_mul] using hle)
  refine ⟨g,hg,2*(1+E u),ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨by norm_num,huE⟩),hgs,hgE,?_⟩
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (g n : Space → ℝ)) hg u hu₂).mpr
  have hpoint (x : Space) : ∀ᶠ n in atTop, g n x = u x := by
    obtain ⟨N,hN⟩ := exists_nat_gt |u x|
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hφ1 x)
    filter_upwards [eventually_ge_atTop (max N L)] with n hn
    have hφ : φ (k n) x = 1 := hL _ ((le_max_right _ _).trans (hn.trans (hk n)))
    have h' : |u x| ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast ((le_max_left N L).trans hn))
    have h'' := abs_le.mp h'
    change min (max (u x) (-(n:ℝ))) n * φ (k n) x = u x
    rw [hφ,mul_one,max_eq_left h''.1,min_eq_left h''.2]
  have hpointwise (n : ℕ) (x : Space) : ‖(g n : Space → ℝ) x-u x‖ ≤ ‖((2:ℝ) • u) x‖ := by
    rw [Real.norm_eq_abs]
    change |χ n (u x) * φ (k n) x-u x| ≤ ‖2*u x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hgabs : |χ n (u x) * φ (k n) x| ≤ |u x| := by
      rw [abs_mul,abs_of_nonneg (hφR _ x).1]
      exact (mul_le_mul (hχabs n _) (hφR _ x).2 (hφR _ x).1 (abs_nonneg _)).trans_eq (mul_one _)
    exact (abs_sub _ _).trans (by linarith)
  let B : Space → ℝ≥0∞ := fun x ↦ ‖((2:ℝ) • u) x‖ₑ ^ (2:ℝ)
  let F : ℕ → Space → ℝ≥0∞ := fun n x ↦ ‖(g n : Space → ℝ) x-u x‖ₑ ^ (2:ℝ)
  have hB : (∫⁻ x, B x ∂ν) ≠ ∞ := by
    have ht := (hu₂.const_smul (2:ℝ)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hu₂.const_smul (2:ℝ)).aestronglyMeasurable] at ht
    apply ((ENNReal.rpow_lt_top_iff_of_pos (show 0 < 1/(2:ℝ) by norm_num)).mp _).ne
    simpa only [B, ENNReal.toReal_ofNat] using ht
  have hF := tendsto_lintegral_of_dominated_convergence (μ := ν) (F := F) (f := fun _ ↦ 0) B
    (by intro n; dsimp [F]; fun_prop)
    (fun n ↦ Eventually.of_forall fun x ↦ ENNReal.rpow_le_rpow
      (by rw [enorm_eq_nnnorm,enorm_eq_nnnorm]; exact_mod_cast hpointwise n x) (by norm_num)) hB
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hpoint x] with n hn
      simp [F,hn]))
  simp only [lintegral_zero] at hF
  have H : Tendsto (fun n ↦ (∫⁻ x, F n x ∂ν) ^ (1/(2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (show 0 < (1:ℝ)/2 by norm_num)] using
      ((ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).tendsto 0).comp hF
  have he (n : ℕ) : eLpNorm ((g n : Space → ℝ)-u) 2 ν = (∫⁻ x, F n x ∂ν) ^ (1/(2:ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hg n).sub hu₂).aestronglyMeasurable]
    norm_num [F]
  simpa only [he] using H

end BCCK.GasketEnergyBoundedCore
