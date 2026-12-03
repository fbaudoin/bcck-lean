module
public import BCCK.GasketBilinearEnergy

/-! # The original finite-energy classes as a form Hilbert space -/

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyHilbert
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyLinearDomain

local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "V" => GasketEnergyLinearDomain.submodule

/-- These are the same finite-energy L² classes, with the stronger form norm. -/
def Domain := ↥V

instance : AddCommGroup Domain := inferInstanceAs (AddCommGroup V)
instance : Module ℝ Domain := inferInstanceAs (Module ℝ V)

/-- The identity from the form-norm type to its underlying submodule. -/
def toSubmodule : Domain →ₗ[ℝ] V where
  toFun u := u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The original inclusion, before equipping the domain with the form norm. -/
def ambientLinear : Domain →ₗ[ℝ] H :=
  (Submodule.subtype GasketEnergyLinearDomain.submodule).comp toSubmodule

theorem ambient_injective : Function.Injective ambientLinear := Subtype.val_injective

/-- The scalar product adds the original energy to the ambient scalar product. -/
def pairing (u v : Domain) : ℝ :=
  inner ℝ (ambientLinear u) (ambientLinear v) + GasketBilinearEnergy.form (toSubmodule u) (toSubmodule v)

theorem pairing_diagonal (u : Domain) :
    pairing u u = ‖ambientLinear u‖^2 + quadraticReal (toSubmodule u) := by
  rw [pairing,GasketBilinearEnergy.diagonal,real_inner_self_eq_norm_sq]

/-- The genuine scalar product supplies the Hilbert-space structure. -/
@[instance_reducible] def core : InnerProductSpace.Core ℝ Domain where
  inner := pairing
  conj_inner_symm u v := by
    change pairing v u = pairing u v
    rw [pairing,pairing,real_inner_comm (ambientLinear u) (ambientLinear v),
      GasketBilinearEnergy.symmetric (toSubmodule u) (toSubmodule v)]
  re_inner_nonneg u := by
    change 0 ≤ pairing u u
    rw [pairing_diagonal]
    exact add_nonneg (sq_nonneg _) (quadraticReal_nonneg u)
  add_left u v w := by
    change pairing (u+v) w = pairing u w + pairing v w
    simp only [pairing,map_add,inner_add_left,LinearMap.add_apply]
    ring
  smul_left u v a := by
    change pairing (a • u) v = a * pairing u v
    simp only [pairing,map_smul,real_inner_smul_left,LinearMap.smul_apply,smul_eq_mul]
    ring
  definite u hu := by
    change pairing u u = 0 at hu
    rw [pairing_diagonal] at hu
    have hsq : ‖ambientLinear u‖^2 = 0 := by
      linarith [quadraticReal_nonneg (toSubmodule u), sq_nonneg ‖ambientLinear u‖]
    have hz := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hsq
    exact ambient_injective ((norm_eq_zero.mp hz).trans ambientLinear.map_zero.symm)

instance : NormedAddCommGroup Domain := core.toNormedAddCommGroup
instance : InnerProductSpace ℝ Domain := InnerProductSpace.ofCore core.toCore

theorem norm_sq (u : Domain) :
    ‖u‖^2 = ‖ambientLinear u‖^2 + quadraticReal (toSubmodule u) :=
  (real_inner_self_eq_norm_sq u).symm.trans (pairing_diagonal u)

theorem ambient_norm_le (u : Domain) : ‖ambientLinear u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact le_add_of_nonneg_right (quadraticReal_nonneg u)

/-- Normalized L² inclusion is a contraction in the actual form norm. -/
def inclusion : Domain →L[ℝ] H :=
  ambientLinear.mkContinuous 1 (fun u ↦ by simpa only [one_mul] using ambient_norm_le u)

theorem inclusion_injective : Function.Injective inclusion := ambient_injective

theorem original_energy (u v : Domain) :
    inner ℝ u v - inner ℝ (inclusion u) (inclusion v) = GasketBilinearEnergy.form (toSubmodule u) (toSubmodule v) := by
  change pairing u v - inner ℝ (ambientLinear u) (ambientLinear v) = _
  rw [pairing]
  ring

end BCCK.GasketEnergyHilbert
