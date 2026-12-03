module

public import PAM.LocallyFiniteGraph
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.Ring

/-!
# Weighted complex ℓ² through mass-scaled coordinates

`G.Hilbert` uses Mathlib's ordinary complex `lp` space with exponent two. Its coordinates are
`√(μ(x)) * f(x)`, where `μ` is the original graph mass. The physical vertex function is
`G.value u`. This change of coordinates needs positive individual masses, with no uniform
lower or upper bound. In particular, coordinates are not the manuscript's unscaled values.

The weighted norm and inner product below use genuine summable infinite series. Every
weighted square-summable physical function has a unique representative. No transition or
generator operator on this space is constructed here.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*}

/-- The complete Hilbert space in mass-scaled coordinates, representing `ℓ²(V, μ)`. -/
abbrev Hilbert (_G : WeightedGraph V) := lp (fun _ : V ↦ ℂ) 2

variable (G : WeightedGraph V)

/-- Square root of the original vertex mass. -/
def rootMass (x : V) : ℝ := Real.sqrt (G.mass x)

/-- The square root of each original vertex mass is strictly positive. -/
theorem rootMass_pos (x : V) : 0 < G.rootMass x := Real.sqrt_pos.2 (G.mass_pos x)

/-- Each mass-scaling factor is nonzero. -/
theorem rootMass_ne_zero (x : V) : G.rootMass x ≠ 0 := ne_of_gt (G.rootMass_pos x)

/-- Squaring the mass-scaling factor recovers the original mass. -/
theorem rootMass_sq (x : V) : G.rootMass x ^ 2 = G.mass x :=
  Real.sq_sqrt (G.mass_pos x).le

/-- Completeness is inherited from Mathlib's complex Hilbert sum. -/
theorem hilbert_complete : CompleteSpace G.Hilbert := inferInstance

/-- The manuscript's physical vertex values, obtained by undoing the mass scaling. -/
def value (u : G.Hilbert) (x : V) : ℂ := u x / (G.rootMass x : ℂ)

/-- Rescaling a physical value recovers its Hilbert coordinate. -/
theorem rootMass_mul_value (u : G.Hilbert) (x : V) :
    (G.rootMass x : ℂ) * G.value u x = u x := by
  unfold value
  exact mul_div_cancel₀ _ (by exact_mod_cast G.rootMass_ne_zero x)

/-- Physical vertex values distinguish Hilbert vectors. -/
theorem value_injective : Function.Injective G.value := by
  intro u v h
  apply lp.ext
  funext x
  rw [← G.rootMass_mul_value u x, ← G.rootMass_mul_value v x, h]

/-- The weighted squared physical value equals the squared coordinate norm. -/
theorem mass_mul_norm_value_sq (u : G.Hilbert) (x : V) :
    G.mass x * ‖G.value u x‖ ^ 2 = ‖u x‖ ^ 2 := by
  have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (G.rootMass_mul_value u x)
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (G.rootMass_pos x), mul_pow, G.rootMass_sq] using h

/-- The weighted product of physical values is exactly the coordinate inner product. -/
theorem mass_mul_conj_value_mul_value (u v : G.Hilbert) (x : V) :
    (G.mass x : ℂ) * conj (G.value u x) * G.value v x = conj (u x) * v x := by
  rw [← G.rootMass_mul_value u x, ← G.rootMass_mul_value v x, map_mul,
    Complex.conj_ofReal]
  have h : (G.mass x : ℂ) = (G.rootMass x : ℂ) ^ 2 := by
    exact_mod_cast (G.rootMass_sq x).symm
  rw [h]
  ring

/-- Physical values have summable weighted square norms. -/
theorem summable_mass_norm_value_sq (u : G.Hilbert) :
    Summable (fun x ↦ G.mass x * ‖G.value u x‖ ^ 2) := by
  simp_rw [G.mass_mul_norm_value_sq]
  convert (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal) using 1
  simp

/-- Weighted physical inner products are summable. -/
theorem summable_weighted_value_inner (u v : G.Hilbert) :
    Summable (fun x ↦ (G.mass x : ℂ) * conj (G.value u x) * G.value v x) := by
  simp_rw [G.mass_mul_conj_value_mul_value]
  simpa only [RCLike.inner_apply'] using lp.summable_inner (𝕜 := ℂ) u v

/-- The Hilbert inner product is the original weighted physical inner product. -/
theorem inner_eq_tsum_weighted (u v : G.Hilbert) :
    inner ℂ u v = ∑' x, (G.mass x : ℂ) * conj (G.value u x) * G.value v x := by
  simp_rw [G.mass_mul_conj_value_mul_value]
  simpa only [RCLike.inner_apply'] using lp.inner_eq_tsum (𝕜 := ℂ) u v

/-- The squared Hilbert norm is the manuscript's weighted square sum. -/
theorem norm_sq_eq_tsum_weighted (u : G.Hilbert) :
    ‖u‖ ^ 2 = ∑' x, G.mass x * ‖G.value u x‖ ^ 2 := by
  simp_rw [G.mass_mul_norm_value_sq]
  convert lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u using 1 <;>
    simp

/-- Any physical function with summable weighted squares has Hilbert coordinates. -/
def ofFunction (f : V → ℂ) (hf : Summable (fun x ↦ G.mass x * ‖f x‖ ^ 2)) : G.Hilbert :=
  ⟨fun x ↦ (G.rootMass x : ℂ) * f x, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (G.rootMass_pos _), mul_pow, G.rootMass_sq] using hf⟩

/-- Encoding a weighted square-summable physical function preserves every vertex value. -/
theorem value_ofFunction (f : V → ℂ) (hf : Summable (fun x ↦ G.mass x * ‖f x‖ ^ 2)) :
    G.value (G.ofFunction f hf) = f := by
  funext x
  exact mul_div_cancel_left₀ _ (by exact_mod_cast G.rootMass_ne_zero x)

/-- Re-encoding the physical values of a Hilbert vector recovers the original vector. -/
theorem ofFunction_value (u : G.Hilbert) :
    G.ofFunction (G.value u) (G.summable_mass_norm_value_sq u) = u := by
  apply G.value_injective
  exact G.value_ofFunction _ _

/-- A physical function is represented precisely when its weighted square sum is summable. -/
theorem exists_value_iff (f : V → ℂ) :
    (∃ u : G.Hilbert, G.value u = f) ↔ Summable (fun x ↦ G.mass x * ‖f x‖ ^ 2) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact G.summable_mass_norm_value_sq u
  · intro hf
    exact ⟨G.ofFunction f hf, G.value_ofFunction f hf⟩

end

end PAM.LocallyFiniteGraph.WeightedGraph
