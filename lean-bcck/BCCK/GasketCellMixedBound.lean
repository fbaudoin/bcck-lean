module
public import BCCK.GasketExponentialMultiplier

/-! # The weighted estimate on each physical unit cell -/

@[expose] public section
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellMixedBound
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketGlobalHarmonicWeight GasketPhysicalCellEnergy GasketContinuousEnergy
open GasketCellFormLimit GasketExponentialMultiplier GasketWeightedCompact

local notation "E" => GasketInfiniteEnergy.energy
local notation "W" => GasketWeightedMesh.weighted

theorem local_bound (ψ : C(Space,ℝ)) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ x, |ψ x| ≤ L) (hE : E ψ < ∞) (η : ℝ) (u : Domain)
    (n : ℕ) (w : Words n) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ t : Compact, |profile u (unitCell n w t)| ≤ M)
    (hη : ∀ t s : Compact, |η*(ψ (unitCell n w t)-ψ (unitCell n w s))| ≤ 1) :
    (formEnergy (restriction (profile u) n w)).toReal -
      (2*Real.exp 1*η^2*M^2)*(formEnergy (restriction ψ n w)).toReal ≤
    pair (planeVersion (restriction (profile (onForm ψ L hL hb hE (-η) u)) n w))
      (planeVersion (restriction (profile (onForm ψ L hL hb hE η u)) n w)) := by
  let f := planeVersion (restriction (profile u) n w)
  let g := planeVersion (restriction ψ n w)
  let a := onForm ψ L hL hb hE (-η) u
  let b := onForm ψ L hL hb hE η u
  let p := planeVersion (restriction (profile a) n w)
  let q := planeVersion (restriction (profile b) n w)
  have hfz (t : Compact) : f t.val = profile u (unitCell n w t) :=
    planeVersion_at _ t
  have hgz (t : Compact) : g t.val = ψ (unitCell n w t) := planeVersion_at _ t
  have hpa (t : Compact) : W (-η) g f t.val = p t.val := by
    rw [GasketWeightedMesh.weighted,hfz,hgz,show p t.val = _ from planeVersion_at _ t]
    exact (onForm_profile ψ L hL hb hE (-η) u _).symm
  have hqb (t : Compact) : W η g f t.val = q t.val := by
    rw [GasketWeightedMesh.weighted,hfz,hgz,show q t.val = _ from planeVersion_at _ t]
    exact (onForm_profile ψ L hL hb hE η u _).symm
  have hplus : GasketEnergyLimit.limitEnergy (W (-η) g f + W η g f) =
      formEnergy (restriction (profile (a+b)) n w) := by
    apply GasketInfiniteEnergy.limit_congr
    intro x hx
    let t : Compact := ⟨x,hx⟩
    simp only [Pi.add_apply]
    change W (-η) g f t.val + W η g f t.val =
      planeVersion (restriction (profile (a+b)) n w) t.val
    rw [hpa,hqb,show p t.val = _ from planeVersion_at _ t,
      show q t.val = _ from planeVersion_at _ t,planeVersion_at]
    exact (congrFun (GasketRegularDirichletForm.values.map_add a b) (unitCell n w t)).symm
  have hminus : GasketEnergyLimit.limitEnergy (W (-η) g f - W η g f) =
      formEnergy (restriction (profile (a-b)) n w) := by
    apply GasketInfiniteEnergy.limit_congr
    intro x hx
    let t : Compact := ⟨x,hx⟩
    simp only [Pi.sub_apply]
    change W (-η) g f t.val - W η g f t.val =
      planeVersion (restriction (profile (a-b)) n w) t.val
    rw [hpa,hqb,show p t.val = _ from planeVersion_at _ t,
      show q t.val = _ from planeVersion_at _ t,planeVersion_at]
    exact (congrFun (GasketRegularDirichletForm.values.map_sub a b) (unitCell n w t)).symm
  have h := pair_lower η M g f hM
    (fun x hx ↦ by rw [hfz (⟨x,hx⟩ : Compact)]; exact hf _)
    (fun x hx y hy ↦ by
      rw [hgz (⟨x,hx⟩ : Compact),hgz (⟨y,hy⟩ : Compact)]; exact hη _ _)
    (cell_finite _ (profile_finite u) n w) (cell_finite _ hE n w)
    (hplus ▸ cell_finite _ (profile_finite (a+b)) n w)
    (hminus ▸ cell_finite _ (profile_finite (a-b)) n w)
  change _ ≤ pair p q
  rw [show pair p q = _ from cell_pair_eq a b n w]
  unfold pair at h
  rw [hplus,hminus] at h
  exact h

end BCCK.GasketCellMixedBound
