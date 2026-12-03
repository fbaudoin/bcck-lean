module
public import BCCK.GasketCellMixedBound
public import BCCK.GasketPhysicalCellEvaluation
public import BCCK.GasketTruncatedWeightEnergy

/-! # Global mixed energy of the original gasket at unit length -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitMixedEnergy
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketPhysicalCellEnergy GasketContinuousEnergy GasketNormalizedMeasure
open GasketCellFormLimit GasketExponentialMultiplier GasketRegularDirichletForm
open GasketGlobalHarmonicWeight GasketHarmonicWeightBounds GasketUnitCellPartition

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "D" => diameterBound

def capped (x : Space) (L : ℝ) : C(Space,ℝ) :=
  ⟨GasketGlobalHarmonicWeight.weight x L,continuous_weight x L⟩

theorem capped_bound (x y : Space) {L : ℝ} (hL : 0 ≤ L) : |capped x L y| ≤ L := by
  have hy := weight_range x hL y
  exact (abs_of_nonneg hy.1).trans_le hy.2

theorem capped_finite (x : Space) (L : ℝ) : E (capped x L) < ∞ :=
  GasketTruncatedWeightEnergy.weight_energy_finite x L

private theorem capped_cell (x : Space) (L : ℝ) (n : ℕ) (w : Words n) :
    restriction (capped x L) n w = cellProfile x L n w := by
  rfl

private theorem sum_integral_sq (n : ℕ) (u : Domain) :
    (∑ v : Words n, ∫ x in cellSet n v, profile u x^2 ∂μ) ≤ ‖inclusion u‖^2 := by
  have hf := profile_memLp u
  have hi : (∫ x, profile u x^2 ∂μ) = ‖inclusion u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [GasketHeatEvaluation.evaluation_ae u] with x hx
    change (GasketHeatEvaluation.evaluation x u)^2 = _
    rw [← hx,sq]
  rw [← hi]
  have hI := hf.integrable_sq
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun x ↦ sq_nonneg (profile u x)))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _))]
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact sum_cellSet_lintegral_le n (fun x ↦ ENNReal.ofReal (profile u x^2))

/-- Small exponential twisting costs a uniform multiple of the actual L² norm. -/
theorem exists_mixed_bound :
    ∃ η ω : ℝ, 0 < η ∧ 0 ≤ ω ∧ ∀ (x : Space) (L : ℝ) (hL : 0 ≤ L) (u : Domain),
      -(ω * ‖inclusion u‖^2) ≤
        𝓔 (onForm (capped x L) L hL (fun y ↦ capped_bound x y hL) (capped_finite x L) (-η) u)
          (onForm (capped x L) L hL (fun y ↦ capped_bound x y hL) (capped_finite x L) η u) := by
  classical
  obtain ⟨c,hc,hcBound⟩ := GasketPhysicalCellEvaluation.unit_evaluation_sq
  let K := 6*Real.exp 1*D^2
  let η := 1/(1+D+8*K)
  let k := K*η^2
  have hD : 0 ≤ D := diameterBound_nonneg
  have hK : 0 ≤ K := by unfold K; positivity
  have hden : 0 < 1+D+8*K := by linarith
  have hη : 0 < η := one_div_pos.mpr hden
  have hη1 : η ≤ 1 := (div_le_iff₀ hden).2 (by nlinarith)
  have hηD : η*D ≤ 1 := by
    change (1/(1+D+8*K))*D ≤ 1
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).2 (by nlinarith)
  have hk : 0 ≤ k := by unfold k; positivity
  have hk8 : 8*k ≤ 1 := by
    calc
      8*k = (η*(8*K))*η := by unfold k; ring
      _ ≤ η*(8*K) := mul_le_of_le_one_right (mul_nonneg hη.le (by positivity)) hη1
      _ ≤ 1 := by
        change (1/(1+D+8*K))*(8*K) ≤ 1
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hden).2 (by nlinarith)
  refine ⟨η,k*c,hη,mul_nonneg hk hc.le,fun x L hL u ↦ ?_⟩
  let ψ := capped x L
  let a := onForm ψ L hL (fun y ↦ capped_bound x y hL) (capped_finite x L) (-η) u
  let b := onForm ψ L hL (fun y ↦ capped_bound x y hL) (capped_finite x L) η u
  change -((k*c)*‖inclusion u‖^2) ≤ 𝓔 a b
  have ht := sum_pair_tendsto a b
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := -((k*c)*‖inclusion u‖^2))) ht
  apply Eventually.of_forall
  intro n
  let e (w : Words n) := (formEnergy (restriction (profile u) n w)).toReal
  let I (w : Words n) := ∫ y in cellSet n w, profile u y^2 ∂μ
  let p (w : Words n) := GasketWeightedCompact.pair
    (planeVersion (restriction (profile a) n w)) (planeVersion (restriction (profile b) n w))
  have hlocal (w : Words n) : -(k*c)*I w ≤ p w := by
    have hI : 0 ≤ I w := integral_nonneg fun _ ↦ sq_nonneg _
    have he : 0 ≤ e w := ENNReal.toReal_nonneg
    let M := Real.sqrt (c*I w+8*e w)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hMsq : M^2 = c*I w+8*e w := Real.sq_sqrt (by positivity)
    have hbound (z : Compact) : |profile u (unitCell n w z)| ≤ M := by
      apply (sq_le_sq₀ (abs_nonneg _) hM).mp
      rw [sq_abs,hMsq]
      exact hcBound _ (profile_memLp u) n w ((cell_finite _ (profile_finite u) n w).lt_top) z
    have hosc (z s : Compact) : |η*(ψ (unitCell n w z)-ψ (unitCell n w s))| ≤ 1 := by
      rw [abs_mul,abs_of_pos hη]
      apply (mul_le_mul_of_nonneg_left _ hη.le).trans hηD
      change |restriction (capped x L) n w z-restriction (capped x L) n w s| ≤ D
      rw [capped_cell]
      exact cellProfile_oscillation x L n w z s
    have hweight : (formEnergy (restriction ψ n w)).toReal ≤ 3*D^2 := by
      change (formEnergy (restriction (capped x L) n w)).toReal ≤ _
      rw [capped_cell]
      rw [← ENNReal.toReal_ofReal (show 0 ≤ 3*D^2 by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (cellProfile_energy_le x L n w)
    have h := GasketCellMixedBound.local_bound ψ L hL (fun y ↦ capped_bound x y hL)
      (capped_finite x L) η u n w M hM hbound hosc
    change e w - (2*Real.exp 1*η^2*M^2)*(formEnergy (restriction ψ n w)).toReal ≤ p w at h
    have hp := mul_le_mul_of_nonneg_left hweight
      (show 0 ≤ 2*Real.exp 1*η^2*M^2 by positivity)
    have hfactor : (2*Real.exp 1*η^2*M^2)*(3*D^2) = k*(c*I w+8*e w) := by
      rw [hMsq]
      unfold k K
      ring
    rw [hfactor] at hp
    have hnon := mul_nonneg (sub_nonneg.mpr hk8) he
    linarith
  have hs : (∑ w : Words n, -(k*c)*I w) ≤ ∑ w : Words n, p w :=
    Finset.sum_le_sum (fun w _ ↦ hlocal w)
  rw [← Finset.mul_sum] at hs
  change -((k*c)*‖inclusion u‖^2) ≤ ∑ w : Words n, p w
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (sum_integral_sq n u) (neg_nonpos.mpr (mul_nonneg hk hc.le))).trans hs

end BCCK.GasketUnitMixedEnergy
