module
public import BCCK.GasketInfiniteEnergyDomain

/-! # The linear structure of the original finite-energy domain -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyLinearDomain
open GasketDilationSpace GasketNormalizedMeasure GasketInfiniteEnergyDomain

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) μ
local notation "E" => GasketInfiniteEnergy.energy

private theorem smul_toLp (a : ℝ) {f : Space → ℝ} (hf : MemLp f 2 μ) :
    (hf.const_smul a).toLp (a • f) = a • hf.toLp f := by
  apply Lp.ext
  filter_upwards [(hf.const_smul a).coeFn_toLp, Lp.coeFn_smul a (hf.toLp f),
    hf.coeFn_toLp] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,hz]

/-- The actual L² classes with continuous finite-energy representatives form a submodule. -/
def submodule : Submodule ℝ H where
  carrier := domain
  zero_mem' := ⟨0, MemLp.zero, continuous_const, by
    change E (fun _ ↦ 0) < ∞
    rw [GasketInfiniteEnergyQuadratic.energy_const]
    exact ENNReal.zero_lt_top, MemLp.toLp_zero _⟩
  add_mem' {x y} hx hy := by
    obtain ⟨u,hum,huc,hue,hur⟩ := hx
    obtain ⟨v,hvm,hvc,hve,hvr⟩ := hy
    refine ⟨u+v, hum.add hvm, huc.add hvc, ?_, ?_⟩
    · exact (GasketInfiniteEnergyQuadratic.energy_add_le u v).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hue,
          ENNReal.mul_lt_top ENNReal.ofNat_lt_top hve⟩)
    · rw [MemLp.toLp_add hum hvm,hur,hvr]
  smul_mem' a f hf := by
    obtain ⟨u,hum,huc,hue,hur⟩ := hf
    refine ⟨a • u, hum.const_smul a, continuous_const.smul huc, ?_, ?_⟩
    · rw [GasketInfiniteEnergyQuadratic.energy_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hue
    · rw [smul_toLp a hum,hur]

/-- The canonical representative map respects the actual L² linear operations. -/
def profiles : submodule →ₗ[ℝ] (Space → ℝ) where
  toFun f := representative f
  map_add' f g := by
    obtain ⟨hf,hcf,_,hef⟩ := representative_spec f
    obtain ⟨hg,hcg,_,heg⟩ := representative_spec g
    obtain ⟨hfg,hcfg,_,hefg⟩ := representative_spec (f+g : submodule)
    apply representative_unique _ _ hcfg (hcf.add hcg) hfg (hf.add hg)
    rw [hefg,MemLp.toLp_add hf hg,hef,heg]
    rfl
  map_smul' a f := by
    obtain ⟨hf,hcf,_,hef⟩ := representative_spec f
    obtain ⟨haf,hcaf,_,heaf⟩ := representative_spec (a • f : submodule)
    change representative (a • f : submodule) = a • representative f
    apply representative_unique _ _ hcaf (show Continuous (a • representative f) from continuous_const.smul hcf) haf (hf.const_smul a)
    exact heaf.trans ((smul_toLp a hf).trans (congrArg (a • ·) hef)).symm

/-- The finite energy as a real quadratic function on the original domain. -/
def quadraticReal (f : submodule) : ℝ := (quadratic f).toReal

theorem energy_ofReal (f : submodule) : ENNReal.ofReal (quadraticReal f) = E (profiles f) :=
  ENNReal.ofReal_toReal (quadratic_finite f).ne

theorem quadraticReal_nonneg (f : submodule) : 0 ≤ quadraticReal f :=
  ENNReal.toReal_nonneg

end BCCK.GasketEnergyLinearDomain
