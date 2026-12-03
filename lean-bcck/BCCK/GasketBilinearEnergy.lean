module
public import BCCK.GasketEnergyLinearDomain
public import BCCK.GasketFiniteQuadratic
public import BCCK.BilinearPointwiseLimit

/-! # The bilinear form from the original physical mesh energies -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketBilinearEnergy
open GasketDilationSpace GasketInfiniteEnergy GasketEnergyLinearDomain

local notation "V" => GasketEnergyLinearDomain.submodule

/-- Linear restriction to a physical copy, in compact coordinates. -/
def sampleLinear (m : ℤ) : (Space → ℝ) →ₗ[ℝ] (GasketCompactSet.Plane → ℝ) where
  toFun u := sample u m
  map_add' u v := by
    classical
    funext x
    simp only [sample, planeVersion, Pi.add_apply]
    split <;> simp_all
  map_smul' a u := by
    classical
    funext x
    simp only [sample, planeVersion, Pi.smul_apply, RingHom.id_apply]
    split <;> simp_all

/-- The finite-mesh model uses both exact physical renormalization factors. -/
def approximation (m : ℤ) (n : ℕ) : QuadraticMap ℝ V ℝ :=
  (3/5:ℝ)^m • (GasketFiniteQuadratic.mesh n).comp ((sampleLinear m).comp profiles)

theorem approximation_eq (m : ℤ) (n : ℕ) (u : V) :
    approximation m n u =
      (3/5:ℝ)^m * GasketEnergyLimit.energy n (sample (profiles u) m) := by
  simp only [approximation,smul_apply,smul_eq_mul,QuadraticMap.comp_apply,
    LinearMap.comp_apply,GasketFiniteQuadratic.mesh_eq]
  rfl

theorem sample_limit_finite (m : ℤ) (u : V) :
    GasketEnergyLimit.limitEnergy (sample (profiles u) m) ≠ ∞ := by
  have hl := le_iSup (fun k : ℤ ↦ onCopy (profiles u) k) m
  have hE : energy (profiles u) < ∞ := GasketInfiniteEnergyDomain.quadratic_finite u
  have hp : 0 < (3/5:ℝ)^m := zpow_pos (by norm_num) _
  intro h
  have hinf : onCopy (profiles u) m = ∞ := by
    rw [onCopy,h,ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  exact (hl.trans_lt hE).ne hinf

theorem approximation_tendsto (m : ℤ) (u : V) :
    Tendsto (fun n ↦ approximation m n u) atTop (𝓝 ((onCopy (profiles u) m).toReal)) := by
  have h0 := tendsto_atTop_iSup (GasketEnergyLimit.extended_monotone (sample (profiles u) m))
  have h := (ENNReal.tendsto_toReal (sample_limit_finite m u)).comp h0
  have h' := h.const_mul ((3/5:ℝ)^m)
  simp only [Function.comp_def, ENNReal.toReal_ofReal
    (GasketEnergyLimit.energy_nonneg _ _)] at h'
  rw [onCopy,ENNReal.toReal_mul,ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _)]
  simpa only [approximation_eq] using h'

theorem copy_tendsto (u : V) :
    Tendsto (fun m : ℕ ↦ (onCopy (profiles u) (m:ℤ)).toReal) atTop (𝓝 (quadraticReal u)) := by
  have hmono : Monotone (fun m : ℕ ↦ onCopy (profiles u) (m:ℤ)) :=
    fun _ _ h ↦ onCopy_monotone _ (Int.ofNat_le.mpr h)
  have h := tendsto_atTop_iSup hmono
  rw [← energy_eq_nat] at h
  exact (ENNReal.tendsto_toReal (GasketInfiniteEnergyDomain.quadratic_finite u).ne).comp h

/-- The unique bilinear polarization of the real energy of a fixed physical copy. -/
def copyMixed (m : ℤ) : LinearMap.BilinForm ℝ V := by
  let B n := QuadraticMap.associatedHom ℝ (approximation m n)
  let b (u v : V) := (2:ℝ)⁻¹ * ((onCopy (profiles (u+v)) m).toReal -
    (onCopy (profiles u) m).toReal - (onCopy (profiles v) m).toReal)
  refine BilinearPointwiseLimit.build (l := atTop) B b (fun u v ↦ ?_)
  have h := (((approximation_tendsto m (u+v)).sub
    (approximation_tendsto m u)).sub (approximation_tendsto m v)).const_mul (2:ℝ)⁻¹
  have hB (n : ℕ) : B n u v = (2:ℝ)⁻¹ *
      (approximation m n (u+v) - approximation m n u - approximation m n v) := by
    change QuadraticMap.associatedHom ℝ (approximation m n) u v = _
    rw [QuadraticMap.associated_apply]
    change ⅟(2 : Module.End ℝ ℝ)
      (approximation m n (u+v) - approximation m n u - approximation m n v) = _
    rw [QuadraticMap.half_moduleEnd_apply_eq_half_smul,invOf_eq_inv,smul_eq_mul]
  simpa only [hB,b] using h

theorem copyMixed_eq (m : ℤ) (u v : V) :
    copyMixed m u v = (2:ℝ)⁻¹ * ((onCopy (profiles (u+v)) m).toReal -
      (onCopy (profiles u) m).toReal - (onCopy (profiles v) m).toReal) := rfl

/-- The original continuous-domain energy, polarized by taking the actual mesh limits. -/
def form : LinearMap.BilinForm ℝ V := by
  let b (u v : V) := (2:ℝ)⁻¹ * (quadraticReal (u+v) - quadraticReal u - quadraticReal v)
  refine BilinearPointwiseLimit.build (l := atTop) (fun m : ℕ ↦ copyMixed (m:ℤ)) b (fun u v ↦ ?_)
  have h := (((copy_tendsto (u+v)).sub (copy_tendsto u)).sub (copy_tendsto v)).const_mul (2:ℝ)⁻¹
  simpa only [copyMixed_eq,b] using h

theorem form_eq (u v : V) :
    form u v = (2:ℝ)⁻¹ * (quadraticReal (u+v) - quadraticReal u - quadraticReal v) := rfl

theorem symmetric (u v : V) : form u v = form v u := by
  rw [form_eq,form_eq, add_comm u v]
  ring

theorem quadratic_smul (a : ℝ) (u : V) :
    quadraticReal (a • u) = a^2 * quadraticReal u := by
  change (energy (profiles (a • u))).toReal = a^2 * (energy (profiles u)).toReal
  rw [map_smul,GasketInfiniteEnergyQuadratic.energy_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg a)]

theorem diagonal (u : V) : form u u = quadraticReal u := by
  rw [form_eq,← two_smul ℝ,quadratic_smul]
  ring

end BCCK.GasketBilinearEnergy
