module
public import BCCK.GasketInterpolationBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Continuous extension of arbitrary finite-energy literal mesh data. Raw data need not
be continuous. The continuous barycentric approximants need not themselves have finite
limiting gasket energy; only their uniform convergence is used here. -/
@[expose] public section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.GasketContinuousExtension
open GasketCompactSet GasketAddresses GasketInterpolants
  GasketCellGluing GasketMeshWords
  GasketInterpolationBounds GasketEnergyLimit
  GasketCellResistance GasketFiniteTrace

/-- A real bound is derived from the actual finite extended mesh energy. -/
theorem bound_of_finite (f : Plane → ℝ) (hf : limitEnergy f < ⊤) :
    EnergyBound f (limitEnergy f).toReal := by
  intro n
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hf.ne]
  exact energy_le_limit n f

private theorem sqrt_power (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    Real.sqrt ((3/5 : ℝ)^n*M) = (Real.sqrt (3/5 : ℝ))^n * Real.sqrt M := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by norm_num),Real.sq_sqrt hM]

/-- The actual continuous approximants are Cauchy in the uniform norm. -/
theorem interpolants_cauchy (f : Plane → ℝ) (M : ℝ) (h₀ : 0 ≤ M)
    (hM : EnergyBound f M) : CauchySeq (fun n ↦ (interpolant n f).value) := by
  have hr : Real.sqrt (3/5 : ℝ) < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/5),Real.sqrt_nonneg (3/5 : ℝ)]
  apply SeminormedAddCommGroup.cauchySeq_of_le_geometric (C := 2*Real.sqrt M) hr
  intro n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change |(interpolant n f).value x - (interpolant (n+1) f).value x| ≤ _
  calc
    _ ≤ 2*Real.sqrt ((3/5 : ℝ)^n*M) := interpolant_step n f M h₀ hM x
    _ = _ := by rw [sqrt_power n M h₀]; ring

/-- Every literal mesh value is retained by all sufficiently fine continuous interpolants. -/
theorem interpolant_eventually_word (f : Plane → ℝ) (w : List (Fin 3)) (j : Fin 3) :
    ∀ᶠ n : ℕ in atTop, (interpolant n f).value (cellWord w (corner j)) =
      f (cellMap w (vertex j)) := by
  filter_upwards [eventually_ge_atTop w.length] with n hn
  rw [show n = w.length+(n-w.length) from (Nat.add_sub_of_le hn).symm,
    interpolant_word,interpolant_corner]
  rfl

/-- The uniform limit is an actual continuous function with every original mesh value. -/
theorem exists_extension (f : Plane → ℝ) (hf : limitEnergy f < ⊤) :
    ∃ u : C(Compact,ℝ), Tendsto (fun n ↦ (interpolant n f).value) atTop (𝓝 u) ∧
      ∀ w : List (Fin 3), ∀ j : Fin 3, u (cellWord w (corner j)) = f (cellMap w (vertex j)) := by
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete
    (interpolants_cauchy f (limitEnergy f).toReal ENNReal.toReal_nonneg (bound_of_finite f hf))
  refine ⟨u,hu,?_⟩
  intro w j
  have hlim := (continuous_eval_const (cellWord w (corner j))).tendsto u |>.comp hu
  have hconst : Tendsto (fun n ↦ (interpolant n f).value (cellWord w (corner j))) atTop
      (𝓝 (f (cellMap w (vertex j)))) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (interpolant_eventually_word f w j))
  exact tendsto_nhds_unique hlim hconst

/-- The actual continuous extension, selected only AFTER its uniform-limit construction. -/
def extension (f : Plane → ℝ) (hf : limitEnergy f < ⊤) : C(Compact,ℝ) :=
  (exists_extension f hf).choose

theorem extension_tendsto (f : Plane → ℝ) (hf : limitEnergy f < ⊤) :
    Tendsto (fun n ↦ (interpolant n f).value) atTop (𝓝 (extension f hf)) :=
  (exists_extension f hf).choose_spec.1

theorem extension_word (f : Plane → ℝ) (hf : limitEnergy f < ⊤)
    (w : List (Fin 3)) (j : Fin 3) :
    extension f hf (cellWord w (corner j)) = f (cellMap w (vertex j)) :=
  (exists_extension f hf).choose_spec.2 w j

/-- Density of the genuine original mesh makes the continuous extension unique. -/
theorem extension_unique (f : Plane → ℝ) (hf : limitEnergy f < ⊤) (v : C(Compact,ℝ))
    (hv : ∀ w : List (Fin 3), ∀ j : Fin 3, v (cellWord w (corner j)) = f (cellMap w (vertex j))) :
    v = extension f hf := by
  have hmesh : mesh ⊆ {x | v x = extension f hf x} := by
    rintro x ⟨w,j,rfl⟩
    exact (hv w j).trans (extension_word f hf w j).symm
  apply ContinuousMap.ext
  intro x
  exact (closure_minimal hmesh (isClosed_eq v.continuous (extension f hf).continuous)) (dense_mesh x)

/-- Quantitative uniform control is inherited from the raw energy, not postulated. -/
theorem extension_bound (f : Plane → ℝ) (hf : limitEnergy f < ⊤) (x : Compact) :
    |extension f hf x - f (vertex 0)| ≤ Real.sqrt (limitEnergy f).toReal := by
  have hu := (continuous_eval_const x).tendsto (extension f hf) |>.comp (extension_tendsto f hf)
  have hsub : Tendsto (fun n ↦ (interpolant n f).value x - f (vertex 0)) atTop
      (𝓝 (extension f hf x - f (vertex 0))) := hu.sub tendsto_const_nhds
  have hlim := continuous_abs.continuousAt.tendsto.comp hsub
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall fun n ↦
    interpolant_bound n f (limitEnergy f).toReal (bound_of_finite f hf) x

end BCCK.GasketContinuousExtension
