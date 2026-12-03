module
public import BCCK.GasketEnergyHilbert

/-! # Completeness for the actual sum of normalized L² and mesh energy -/

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace BCCK.GasketEnergyHilbertComplete
open GasketEnergyHilbert GasketEnergyLinearDomain GasketInfiniteEnergyDomain

local notation "D" => Domain
local notation "V" => GasketEnergyLinearDomain.submodule
local notation "E" => GasketInfiniteEnergy.energy

theorem ambient_dist_le (u v : D) : dist (inclusion u) (inclusion v) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ambient_norm_le (u-v)

theorem quadratic_le_norm_sq (u : D) : quadraticReal u ≤ ‖u‖^2 := by
  rw [norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem energy_dist_le (u v : D) :
    E (representative u - representative v) ≤ ENNReal.ofReal (dist u v)^2 := by
  change E (profiles (show V from u) - profiles (show V from v)) ≤ _
  rw [← map_sub,← energy_ofReal,dist_eq_norm,← ENNReal.ofReal_pow (norm_nonneg (u-v))]
  exact ENNReal.ofReal_le_ofReal (quadratic_le_norm_sq (u-v))

instance : CompleteSpace D := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hL : CauchySeq (fun n ↦ inclusion (f n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N,fun m hm n hn ↦ (ambient_dist_le _ _).trans_lt (hN m hm n hn)⟩
  have hE : GasketInfiniteEnergyCauchy.EnergyCauchy (fun n ↦ representative (f n)) := by
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N,fun m hm n hn ↦ (energy_dist_le _ _).trans ?_⟩
    rw [← ENNReal.ofReal_pow dist_nonneg,← Real.sq_sqrt hε.le]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hN m hm n hn).le 2)
  obtain ⟨g,hg,hge⟩ := GasketInfiniteEnergyDomain.complete (fun n ↦ f n) hL hE
  let v : D := g
  refine ⟨v, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hg (ε/2) (half_pos hε)
  obtain ⟨M,hM⟩ := hge ((ε/2)^2) (by positivity)
  refine ⟨max N M,fun n hn ↦ ?_⟩
  have hl := hN n ((le_max_left N M).trans hn)
  have he := hM n ((le_max_right N M).trans hn)
  have hq : quadraticReal (toSubmodule (f n-v)) ≤ (ε/2)^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ε/2))).mp
    rw [energy_ofReal,map_sub,map_sub]
    exact he
  change dist (ambientLinear (f n)) (ambientLinear v) < ε/2 at hl
  rw [dist_eq_norm,← map_sub] at hl
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [norm_sq]
  have hpow := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mpr hl
  nlinarith

end BCCK.GasketEnergyHilbertComplete
