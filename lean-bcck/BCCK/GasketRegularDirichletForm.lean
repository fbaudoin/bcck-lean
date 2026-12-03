module
public import BCCK.GasketEnergyFormCore
public import BCCK.GasketEnergyL2Density
public import BCCK.GasketEnergyLocality
public import BCCK.GasketEnergyMarkov

/-! # The closed regular strongly local Dirichlet form on the original infinite gasket -/

@[expose] public section
open Filter Function MeasureTheory
open Set hiding inclusion
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketRegularDirichletForm
open GasketDilationSpace GasketNormalizedMeasure GasketInfiniteEnergyDomain
open GasketEnergyLinearDomain GasketEnergyHilbert

local notation "μ" => normalized
local notation "D" => Domain
local notation "V" => GasketEnergyLinearDomain.submodule
local notation "E" => GasketInfiniteEnergy.energy
local notation "𝓔" => ClosedFormAssociation.energy inclusion

/-- Real continuous representatives of the original form Hilbert space. -/
def values : D →ₗ[ℝ] (Space → ℝ) := profiles.comp toSubmodule

/-- The concrete form Hilbert space has the original finite-energy classes as its carrier. -/
def underlying : D ≃ₗ[ℝ] V where
  toLinearMap := toSubmodule
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inclusion into the actual normalized L² space has dense range. -/
theorem dense_inclusion : DenseRange inclusion := by
  have he : range inclusion = domain := by
    ext f
    constructor
    · rintro ⟨u,rfl⟩
      exact (toSubmodule u).property
    · intro h
      exact ⟨(show D from (⟨f,h⟩ : V)),rfl⟩
  unfold DenseRange
  rw [he]
  exact GasketEnergyL2Density.dense_domain

/-- Compactly supported domain members are dense in the actual closed form norm. -/
theorem compact_core_dense : Dense {u : D | HasCompactSupport (values u)} :=
  GasketEnergyFormCore.form_core_dense underlying inclusion (fun _ ↦ rfl) norm_sq

/-- The concrete continuous representative is forced by its normalized L² class. -/
theorem values_of_representative (f : Space → ℝ) (hf : Continuous f) (hm : MemLp f 2 μ)
    (he : E f < ∞) :
    values (show D from (⟨hm.toLp f,⟨f,hm,hf,he,rfl⟩⟩ : V)) = f := by
  let u : V := ⟨hm.toLp f,⟨f,hm,hf,he,rfl⟩⟩
  obtain ⟨hv,hcv,_,hh⟩ := representative_spec u
  exact representative_unique _ _ hcv hf hv hm hh

/-- The same compactly supported core approximates every compactly supported continuous
function uniformly, giving regularity in both of its required topologies. -/
theorem compact_core_uniform_approximation (f : C(Space,ℝ)) (hf : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : D, HasCompactSupport (values u) ∧ ∀ x, |values u x-f x| < ε := by
  let : IsFiniteMeasureOnCompacts μ := GasketEnergyDensity.finiteOnCompacts
  obtain ⟨K,hK,_,happ⟩ := GasketEnergyDensity.exists_uniform_approximation f hf
  obtain ⟨g,hgE,hgK,hgε⟩ := happ (ε/2) (half_pos hε)
  have hg : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK hgK
  let hm : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport hg
  let u : D := (⟨hm.toLp g,⟨g,hm,g.continuous,hgE,rfl⟩⟩ : V)
  have hu : values u = g := values_of_representative g g.continuous hm hgE
  rw [← hu] at hg
  exact ⟨u,hg,fun x ↦ (congrFun hu x ▸ hgε x).trans_lt (half_lt_self hε)⟩

/-- The unshifted form is the symmetric bilinear polarization of the original energy. -/
theorem symmetric (u v : D) : 𝓔 u v = 𝓔 v u := by
  rw [ClosedFormAssociation.energy,original_energy,ClosedFormAssociation.energy,original_energy]
  exact GasketBilinearEnergy.symmetric _ _

theorem diagonal (u : D) : 𝓔 u u = (E (values u)).toReal := by
  rw [ClosedFormAssociation.energy,original_energy,GasketBilinearEnergy.diagonal]
  rfl

theorem nonnegative (u : D) : 0 ≤ 𝓔 u u := by
  rw [diagonal]
  exact ENNReal.toReal_nonneg

/-- Strong locality for the actual bilinear form on its actual closed Hilbert domain. -/
theorem strongly_local (u v : D) (hv : HasCompactSupport (values v))
    (U : Set Space) (hU : IsOpen U) (hsub : tsupport (values v) ⊆ U)
    (c : ℝ) (hc : ∀ x ∈ U, values u x = c) : 𝓔 u v = 0 := by
  have hp := GasketEnergyLocality.energy_add_eq_sub (values u) (values v) hv U hU hsub c hc
  rw [← values.map_add,← values.map_sub] at hp
  have he := congrArg ENNReal.toReal hp
  rw [← diagonal,← diagonal] at he
  rw [ClosedFormAssociation.energy,original_energy]
  rw [ClosedFormAssociation.energy,original_energy,ClosedFormAssociation.energy,original_energy] at he
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at he
  rw [GasketBilinearEnergy.symmetric (toSubmodule v) (toSubmodule u)] at he
  linarith

/-- The concrete form has the unit truncation property on its original domain. -/
theorem markov (u : D) : ∃ v : D,
    values v = (fun x ↦ max 0 (min (values u x) 1)) ∧ 𝓔 v v ≤ 𝓔 u u :=
  GasketEnergyMarkov.unit_truncation u

/-- The actual regular form admits compactly supported unit cutoffs which eventually
equal one at every point and whose unshifted form energies converge to zero. -/
theorem recurrent_cutoffs :
    ∃ f : ℕ → D, (∀ n, HasCompactSupport (values (f n))) ∧
      (∀ n x, values (f n) x ∈ Icc 0 1) ∧ (∀ x, ∀ᶠ n in atTop, values (f n) x = 1) ∧
      Tendsto (fun n ↦ 𝓔 (f n) (f n)) atTop (𝓝 0) := by
  let : IsFiniteMeasureOnCompacts μ := GasketEnergyDensity.finiteOnCompacts
  obtain ⟨φ,C,hC,hφs,hφR,hφ1,hφE⟩ := GasketEnergyCutoffs.exists_expanding_cutoffs
  have hm (n : ℕ) : MemLp (φ n) 2 μ := (φ n).continuous.memLp_of_hasCompactSupport (hφs n)
  have he (n : ℕ) : E (φ n) < ∞ := by
    rw [hφE]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  let f : ℕ → D := fun n ↦ (⟨(hm n).toLp (φ n),⟨φ n,hm n,(φ n).continuous,he n,rfl⟩⟩ : V)
  have hv (n : ℕ) : values (f n) = φ n :=
    values_of_representative (φ n) (φ n).continuous (hm n) (he n)
  refine ⟨f,fun n ↦ hv n ▸ hφs n,fun n x ↦ hv n ▸ hφR n x,?_ ,?_⟩
  · intro x
    simpa only [hv] using hφ1 x
  · have hdiag (n : ℕ) : 𝓔 (f n) (f n) = (3/5:ℝ)^n * C.toReal := by
      rw [diagonal,hv,hφE,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simpa only [hdiag,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (3/5:ℝ) by norm_num) (by norm_num)).mul_const C.toReal

end BCCK.GasketRegularDirichletForm
