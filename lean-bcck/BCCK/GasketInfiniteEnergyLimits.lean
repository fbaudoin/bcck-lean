module
public import BCCK.GasketInfiniteEnergyQuadratic
public import BCCK.GasketEnergyClosedness
public import BCCK.GasketPathLength

/-! # Pointwise lower semicontinuity and local resistance bounds on the infinite gasket -/

@[expose] public section
open Filter Set Function
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyLimits
open GasketCompactSet GasketDilationSpace GasketAddresses GasketInfinitePaths

local notation "E" => GasketInfiniteEnergy.energy
local notation "Q" => GasketInfiniteEnergy.onCopy
local notation "S" => GasketInfiniteEnergy.sample
local notation "F" => GasketContinuousEnergy.formEnergy

/-- Genuine finite-gasket coordinate restriction of a continuous infinite-gasket function. -/
def pullback (u : Space → ℝ) (hu : Continuous u) (m : ℤ) : C(Compact,ℝ) :=
  ⟨u ∘ dilation m ∘ inclusion,
    hu.comp ((lipschitz_dilation m).continuous.comp lipschitz_inclusion.continuous)⟩

theorem formEnergy_pullback (u : Space → ℝ) (hu : Continuous u) (m : ℤ) :
    F (pullback u hu m) = GasketEnergyLimit.limitEnergy (S u m) := by
  unfold GasketContinuousEnergy.formEnergy
  apply GasketInfiniteEnergy.limit_congr
  intro x hx
  let z : Compact := ⟨x,hx⟩
  change GasketContinuousEnergy.planeVersion (pullback u hu m) z.val = S u m z.val
  rw [GasketContinuousEnergy.planeVersion_at,GasketInfiniteEnergy.sample_at]
  rfl

/-- Restriction resistance is bounded by the exact physical renormalization of global energy. -/
theorem formEnergy_pullback_le (u : Space → ℝ) (hu : Continuous u) (m : ℤ) :
    F (pullback u hu m) ≤ ENNReal.ofReal ((5/3:ℝ)^m)*E u := by
  have h : Q u m ≤ E u := le_iSup (Q u) m
  have hm := mul_le_mul' (le_rfl (a := ENNReal.ofReal ((5/3:ℝ)^m))) h
  rw [GasketInfiniteEnergy.onCopy,← mul_assoc,
    ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) _),
    ← mul_zpow,show (5/3:ℝ)*(3/5)=1 by norm_num,one_zpow,ENNReal.ofReal_one,one_mul] at hm
  exact (formEnergy_pullback u hu m).trans_le hm

/-- A global finite-energy continuous function satisfies the original compact resistance bound. -/
theorem oscillation (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (m : ℤ) (x : Compact) :
    |u (dilation m (inclusion x)) - u zero| ≤
      Real.sqrt (((5/3:ℝ)^m)*(E u).toReal) := by
  have h := formEnergy_pullback_le u hu m
  have hfin : ENNReal.ofReal ((5/3:ℝ)^m)*E u < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  have hn := GasketContinuousEnergy.value_bound (pullback u hu m) (h.trans_lt hfin) x
  have hzero : GasketCellGluing.corner 0 = GasketApproximatePaths.root := rfl
  change |u (dilation m (inclusion x)) - u (dilation m (inclusion (GasketCellGluing.corner 0)))| ≤ _ at hn
  rw [hzero,show inclusion GasketApproximatePaths.root = zero from rfl,dilation_zero] at hn
  refine hn.trans (Real.sqrt_le_sqrt ?_)
  have H := ENNReal.toReal_mono hfin.ne h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zpow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) _)] at H

/-- Local copy energies have closed sublevels under true pointwise limits on the carrier. -/
theorem energy_le_of_pointwise {A : Type*} {l : Filter A} [NeBot l]
    (u : A → Space → ℝ) (v : Space → ℝ)
    (hu : ∀ x : Space, Tendsto (fun a ↦ u a x) l (𝓝 (v x)))
    (M : ℝ≥0∞) (hM : ∀ᶠ a in l, E (u a) ≤ M) : E v ≤ M := by
  unfold GasketInfiniteEnergy.energy GasketInfiniteEnergy.onCopy GasketEnergyLimit.limitEnergy
  simp only [ENNReal.mul_iSup]
  apply iSup_le
  intro m
  apply iSup_le
  intro n
  have hraw := GasketEnergyClosedness.rawEnergy_tendsto n (fun a ↦ S (u a) m) (S v m) (by
    intro w j
    let x := GasketMeshWords.cellWord w (GasketCellGluing.corner j)
    have hx : x.val = GasketCellResistance.cellMap w (vertex j) := GasketMeshWords.cellWord_val _ _
    rw [← hx]
    simp only [GasketInfiniteEnergy.sample_at]
    exact hu (dilation m (inclusion x)))
  have he : Tendsto (fun a ↦ GasketEnergyLimit.energy n (S (u a) m)) l
      (𝓝 (GasketEnergyLimit.energy n (S v m))) := tendsto_const_nhds.mul hraw
  have hof := (ENNReal.continuous_ofReal.tendsto _).comp he
  have hs := ENNReal.Tendsto.const_mul hof
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ((3/5:ℝ)^m) ≠ ∞))
  apply le_of_tendsto hs
  filter_upwards [hM] with a ha
  have hlocal :=
    mul_le_mul' (le_rfl (a := ENNReal.ofReal ((3/5:ℝ)^m))) (GasketEnergyLimit.energy_le_limit n (S (u a) m))
  exact hlocal.trans ((le_iSup (Q (u a)) m).trans ha)

end BCCK.GasketInfiniteEnergyLimits
