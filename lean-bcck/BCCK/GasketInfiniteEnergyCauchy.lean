module
public import BCCK.GasketInfiniteEnergyL2

/-! # Form-Cauchy sequences converge uniformly on every literal enlarged compact -/

@[expose] public section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyCauchy
open GasketDilationSpace GasketAddresses GasketInfinitePaths GasketNormalizedMeasure

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy
local notation "P" => GasketInfiniteEnergyLimits.pullback

/-- The literal energy Cauchy condition, including the extended-energy bound. -/
def EnergyCauchy (u : ℕ → Space → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, E (u n-u k) ≤ ENNReal.ofReal ε

/-- Cauchy convergence in (L^2) and in the actual energy gives a uniform Cauchy
sequence on every original dilated compact gasket. -/
theorem compact_cauchy (u : ℕ → Space → ℝ) (hc : ∀ n, Continuous (u n))
    (hu : ∀ n, MemLp (u n) 2 μ)
    (hL : CauchySeq (fun n ↦ (hu n).toLp (u n))) (hE : EnergyCauchy u) (m : ℤ) :
    CauchySeq (fun n ↦ P (u n) (hc n) m) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  let a : ℝ := (5/3:ℝ)^m
  have ha : 0 ≤ a := zpow_nonneg (by norm_num) _
  let b : ℝ → ℝ := fun s ↦ Real.sqrt s + Real.sqrt (a*s)
  have hb : Continuous b :=
    Real.continuous_sqrt.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have hb0 : b 0 = 0 := by simp [b]
  obtain ⟨η,hη,hbη⟩ := Metric.continuousAt_iff.mp hb.continuousAt (ε/4) (by positivity : 0 < ε/4)
  obtain ⟨N,hN⟩ := hE (η/2) (by positivity)
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hL (ε/4) (by positivity)
  refine ⟨max N M,fun n hn k hk ↦ ?_⟩
  have henergy := hN n ((le_max_left N M).trans hn) k ((le_max_left N M).trans hk)
  have hfin := henergy.trans_lt ENNReal.ofReal_lt_top
  have hnorm := hM n ((le_max_right N M).trans hn) k ((le_max_right N M).trans hk)
  rw [dist_eq_norm,← MemLp.toLp_sub (hu n) (hu k)] at hnorm
  have hereal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ η/2)] at hereal
  have hδ : dist (E (u n-u k)).toReal 0 < η := by
    rw [dist_zero_right,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hereal.trans_lt (by linarith)
  have hsmall := hbη hδ
  rw [hb0,dist_zero_right,Real.norm_of_nonneg (by dsimp [b]; positivity)] at hsmall
  have hpoint : ∀ x : Compact, dist (P (u n) (hc n) m x) (P (u k) (hc k) m x) ≤ ε/2 := by
    intro x
    have hbound := GasketInfiniteEnergyL2.local_uniform_bound (u n-u k)
      ((hc n).sub (hc k)) ((hu n).sub (hu k)) hfin m x
    change |u n (dilation m (inclusion x)) - u k (dilation m (inclusion x))| ≤ _ at hbound
    change dist (u n (dilation m (inclusion x))) (u k (dilation m (inclusion x))) ≤ ε/2
    rw [Real.dist_eq]
    unfold b a at hsmall
    linarith
  exact ((ContinuousMap.dist_le (by positivity : 0 ≤ ε/2)).mpr hpoint).trans_lt (by linarith)

end BCCK.GasketInfiniteEnergyCauchy
