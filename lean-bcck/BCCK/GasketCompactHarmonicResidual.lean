module
public import BCCK.GasketHarmonicMeshWeight
public import BCCK.GasketCompactPair
public import BCCK.GasketCellZeroTest

/-! # The zero-corner residual of exact harmonic replacement on the compact gasket -/

@[expose] public section
open Set
open scoped ENNReal
noncomputable section

namespace BCCK.GasketCompactHarmonicResidual
open GasketCompactSet GasketAddresses GasketCellGluing GasketContinuousEnergy
open GasketHarmonicMeshWeight GasketCellZeroTest GasketCompactPair

local notation "E" => GasketEnergyLimit.limitEnergy
local notation "pair" => GasketWeightedCompact.pair

def replace (f : C(Compact,ℝ)) : C(Compact,ℝ) :=
  (harmonic (planeVersion f)).value

theorem replace_corner (f : C(Compact,ℝ)) (i : Fin 3) :
    replace f (corner i) = f (corner i) :=
  ((harmonic (planeVersion f)).boundary i).trans (planeVersion_at f (corner i))

def residual (f : C(Compact,ℝ)) : ZeroCorner :=
  ⟨f-replace f,fun i ↦ by
    change f (corner i)-replace f (corner i) = 0
    rw [replace_corner,sub_self]⟩

theorem replace_finite (f : C(Compact,ℝ)) : formEnergy (replace f) < ∞ := by
  rw [replace,harmonic_energy]
  exact ENNReal.ofReal_lt_top

theorem residual_finite (f : C(Compact,ℝ)) (hf : formEnergy f < ∞) :
    formEnergy (residual f).val < ∞ := by
  have hEq : formEnergy (residual f).val = E (planeVersion f-planeVersion (replace f)) := by
    apply GasketInfiniteEnergy.limit_congr
    intro z hz
    let w : Compact := ⟨z,hz⟩
    change planeVersion (residual f).val w.val =
      (planeVersion f-planeVersion (replace f)) w.val
    rw [Pi.sub_apply,planeVersion_at,planeVersion_at,planeVersion_at]
    rfl
  rw [hEq]
  exact (finite_add_sub _ _ hf (replace_finite f)).2

theorem residual_pair (f : C(Compact,ℝ)) (hf : formEnergy f < ∞) :
    pair (planeVersion f) (planeVersion (residual f).val) =
      (formEnergy (residual f).val).toReal := by
  let H := planeVersion (replace f)
  let V := planeVersion (residual f).val
  have hv : E V < ∞ := residual_finite f hf
  have hh : E H < ∞ := replace_finite f
  have hboundary : GasketCellEnergy.boundaryEnergy H =
      GasketCellEnergy.boundaryEnergy (planeVersion f) := by
    have h (i : Fin 3) : H (vertex i) = planeVersion f (vertex i) := by
      change planeVersion (replace f) (corner i).val = planeVersion f (corner i).val
      rw [planeVersion_at,planeVersion_at,replace_corner]
    simp only [GasketCellEnergy.boundaryEnergy,h]
  have hmin : E H = ENNReal.ofReal (GasketCellEnergy.boundaryEnergy H) := by
    rw [hboundary]
    exact harmonic_energy (planeVersion f)
  have hzero (i : Fin 3) : V (vertex i) = 0 := by
    change planeVersion (residual f).val (corner i).val = 0
    rw [planeVersion_at]
    exact (residual f).property i
  have hcongr : pair (planeVersion f) V = pair (H+V) V := by
    apply pair_congr
    · intro z hz
      let w : Compact := ⟨z,hz⟩
      change planeVersion f w.val = (H+V) w.val
      change planeVersion f w.val = planeVersion (replace f) w.val + planeVersion (residual f).val w.val
      rw [planeVersion_at,planeVersion_at,planeVersion_at]
      change f w = replace f w+(f w-replace f w)
      ring
    · exact fun _ _ ↦ rfl
  rw [hcongr,add_left _ _ _ hh hv hv,GasketCompactHarmonicOrthogonal.limiting_orthogonality _ _ hmin hv hzero,
    zero_add,diagonal _ hv]
  rfl

theorem pointwise_bound (f : C(Compact,ℝ)) (hf : formEnergy f < ∞) (z : Compact) :
    |(residual f).val z| ≤ Real.sqrt (formEnergy (residual f).val).toReal := by
  have h := value_bound _ (residual_finite f hf) z
  rwa [(residual f).property 0,sub_zero] at h

end BCCK.GasketCompactHarmonicResidual
