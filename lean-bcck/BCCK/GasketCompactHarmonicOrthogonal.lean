module
public import BCCK.GasketFiniteQuadratic
public import BCCK.GasketWeightedCompact
public import BCCK.GasketInfiniteEnergyQuadratic

/-! # Exact compact harmonic orthogonality for the original finite meshes and limit -/

@[expose] public section
open scoped ENNReal Topology
open Filter
noncomputable section

namespace BCCK.GasketCompactHarmonicOrthogonal
open GasketCompactSet GasketEnergyLimit GasketCellEnergy GasketWeightedCompact

local notation "E" => GasketEnergyLimit.limitEnergy
local notation "q" => GasketEnergyLimit.energy

theorem initial_le (n : ℕ) (f : Plane → ℝ) : boundaryEnergy f ≤ q n f := by
  have h := (energy_monotone f) (Nat.zero_le n)
  simpa only [energy,rawEnergy,pow_zero,one_mul] using h

theorem mesh_eq_initial (n : ℕ) (f : Plane → ℝ)
    (h : E f = ENNReal.ofReal (boundaryEnergy f)) :
    q n f = boundaryEnergy f := by
  apply le_antisymm _ (initial_le n f)
  have he := energy_le_limit n f
  rw [h] at he
  have h0 : q 0 f = boundaryEnergy f := by simp [energy,rawEnergy]
  rw [← h0] at he ⊢
  exact (ENNReal.ofReal_le_ofReal_iff (energy_nonneg 0 f)).mp he

private theorem min_quadratic (b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ s*b+s^2*c) : b = 0 := by
  by_contra hb
  have hC : 0 < 2*(c+1) := by linarith
  let t := -b/(2*(c+1))
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hC.ne'
  have he : t*b+t^2*c = -(t^2*(c+2)) := by
    dsimp [t]
    field_simp [ne_of_gt (show 0 < c+1 by linarith)]
    ring
  have hneg : t*b+t^2*c < 0 := by
    rw [he]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero ht) (by linarith))
  exact (not_lt_of_ge (h t)) hneg

theorem meshPolar_zero (n : ℕ) (f g : Plane → ℝ)
    (hf : E f = ENNReal.ofReal (boundaryEnergy f))
    (hg : ∀ i : Fin 3, g (vertex i) = 0) :
    QuadraticMap.polar (GasketFiniteQuadratic.mesh n) f g = 0 := by
  let Q := GasketFiniteQuadratic.mesh n
  apply min_quadratic _ (Q g)
  · rw [GasketFiniteQuadratic.mesh_eq]
    exact energy_nonneg n g
  · intro a
    have h0 : boundaryEnergy (f+a • g) = boundaryEnergy f := by
      simp only [boundaryEnergy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg,mul_zero,add_zero]
    have h1 : Q f ≤ Q (f+a • g) := by
      dsimp [Q]
      simp only [GasketFiniteQuadratic.mesh_eq]
      rw [mesh_eq_initial n f hf]
      exact h0 ▸ initial_le n (f+a • g)
    have hx : Q (f+a • g) = Q f + a * QuadraticMap.polar Q f g + a^2*Q g := by
      rw [QuadraticMap.map_add Q f (a • g),QuadraticMap.polar_smul_right,Q.map_smul]
      simp only [smul_eq_mul]
      ring
    rw [hx] at h1
    linarith

/-- The actual compact renormalized pair vanishes against every finite-energy
test with zero corner values, for the genuine minimal extension. -/
theorem limiting_orthogonality (f g : Plane → ℝ)
    (hf : E f = ENNReal.ofReal (boundaryEnergy f)) (hg : E g < ∞)
    (h0 : ∀ i : Fin 3, g (vertex i) = 0) : pair f g = 0 := by
  have hsum : E (f+g)+E (f-g) < ∞ := by
    rw [GasketInfiniteEnergyQuadratic.compact_parallelogram,hf]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top,
       ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg⟩
  have h := pair_tendsto f g
    ((le_self_add.trans_lt hsum).ne) ((le_add_self.trans_lt hsum).ne)
  have he (n : ℕ) : meshPair n f g = 0 := by
    have hzero := meshPolar_zero n f g hf h0
    have hneg : QuadraticMap.polar (GasketFiniteQuadratic.mesh n) f (-g) = 0 := by
      rw [QuadraticMap.polar_neg_right,hzero,neg_zero]
    unfold QuadraticMap.polar at hzero hneg
    simp only [GasketFiniteQuadratic.mesh_eq,sub_eq_add_neg] at hzero hneg
    rw [← GasketFiniteQuadratic.mesh_eq n (-g),QuadraticMap.map_neg,GasketFiniteQuadratic.mesh_eq] at hneg
    rw [meshPair_polar,show f-g = f + -g from sub_eq_add_neg f g]
    linarith
  exact tendsto_nhds_unique (h.congr (fun n ↦ he n)) tendsto_const_nhds

end BCCK.GasketCompactHarmonicOrthogonal
