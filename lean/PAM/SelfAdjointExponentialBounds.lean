module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Exponential bounds for actual self-adjoint Hilbert operators

The lower bound is the spectral Jensen inequality proved from the scalar tangent-line
inequality and continuous functional calculus. No eigenvectors or spectral-measure
representation are assumed. The construction is independent of graph and noise models.
-/

@[expose] public section

noncomputable section

namespace PAM.SelfAdjointExponentialBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : ContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := E →L[ℂ] E)

local instance : NormedAlgebra ℝ (E →L[ℂ] E) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : StarModule ℝ (E →L[ℂ] E) where
  star_smul r T := by
    change star ((r : ℂ) • T) = (r : ℂ) • star T
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

omit [CompleteSpace E] in
/-- Real scalar operators retain their exact real quadratic form. -/
theorem inner_scalar (r : ℝ) (u : E) :
    (inner ℂ u ((algebraMap ℝ (E →L[ℂ] E) r) u)).re = r * ‖u‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  change (inner ℂ u ((r : ℂ) • u)).re = _
  rw [inner_smul_right]
  simp [Complex.mul_re, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

omit [CompleteSpace E] in
/-- Loewner domination gives domination of the actual real quadratic forms. -/
theorem inner_le_of_le {A B : E →L[ℂ] E} (h : A ≤ B) (u : E) :
    (inner ℂ u (A u)).re ≤ (inner ℂ u (B u)).re := by
  have hp := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right u
  change 0 ≤ (inner ℂ u (B u - A u)).re at hp
  rwa [inner_sub_right, Complex.sub_re, sub_nonneg] at hp

/-- The scalar exponential lies above each of its tangent lines, for all real inputs. -/
theorem tangent_le (q r : ℝ) : Real.exp q * ((1 - q) + r) ≤ Real.exp r := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r - q)) (Real.exp_pos q).le
  rw [← Real.exp_add] at h
  convert h using 1 <;> congr 1 <;> ring

/-- The actual operator exponential satisfies the spectral Jensen lower bound
on every unit vector. -/
theorem exp_inner_le_inner_exp (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (u : E) (hu : ‖u‖ = 1) :
    Real.exp ((inner ℂ u (A u)).re) ≤ (inner ℂ u (NormedSpace.exp A u)).re := by
  let q := (inner ℂ u (A u)).re
  have he : cfc (fun r : ℝ ↦ Real.exp q * ((1 - q) + r)) A =
      Real.exp q • (algebraMap ℝ (E →L[ℂ] E) (1 - q) + A) := by
    rw [cfc_const_mul (Real.exp q) (fun r : ℝ ↦ (1 - q) + r) A (by fun_prop),
      cfc_const_add (1 - q) (fun r : ℝ ↦ r) A continuousOn_id hA, cfc_id' ℝ A hA]
  have hl : cfc (fun r : ℝ ↦ Real.exp q * ((1 - q) + r)) A ≤ cfc Real.exp A := by
    exact (cfc_le_iff _ _ A (by fun_prop) Real.continuous_exp.continuousOn hA).mpr
      (fun r _ ↦ tangent_le q r)
  rw [he, CFC.real_exp_eq_normedSpace_exp hA] at hl
  have hb := inner_le_of_le hl u
  have hreal (r : ℝ) (v : E) : (inner ℂ u (r • v)).re = r * (inner ℂ u v).re := by
    change (inner ℂ u ((r : ℂ) • v)).re = _
    rw [inner_smul_right]
    simp
  rw [smul_apply, hreal, add_apply, inner_add_right, Complex.add_re, inner_scalar, hu] at hb
  dsimp only [q] at hb
  nlinarith

/-- The actual operator exponential is bounded above by the exponential spectral envelope. -/
theorem inner_exp_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (M : ℝ)
    (hM : ∀ r ∈ spectrum ℝ A, r ≤ M) (u : E) :
    (inner ℂ u (NormedSpace.exp A u)).re ≤ Real.exp M * ‖u‖ ^ 2 := by
  have he : cfc Real.exp A ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp M) :=
    cfc_le_algebraMap Real.exp _ A (fun r hr ↦ Real.exp_le_exp.mpr (hM r hr))
      Real.continuous_exp.continuousOn hA
  rw [CFC.real_exp_eq_normedSpace_exp hA] at he
  exact (inner_le_of_le he u).trans_eq (inner_scalar _ _)

/-- Exact Jensen comparison for a real-time exponential of the actual operator. -/
theorem exp_smul_inner_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (u : E) (hu : ‖u‖ = 1) :
    Real.exp (t * (inner ℂ u (A u)).re) ≤ (inner ℂ u (NormedSpace.exp (t • A) u)).re := by
  have htA : IsSelfAdjoint (t • A) := by
    change IsSelfAdjoint ((t : ℂ) • A)
    exact IsSelfAdjoint.smul (R := ℂ) (A := E →L[ℂ] E)
      (show IsSelfAdjoint (t : ℂ) by simp [isSelfAdjoint_iff]) hA
  have h := exp_inner_le_inner_exp (t • A) htA u hu
  have he : (inner ℂ u ((t • A) u)).re = t * (inner ℂ u (A u)).re := by
    change (inner ℂ u ((t : ℂ) • A u)).re = _
    rw [inner_smul_right]
    simp
  rwa [he] at h

/-- The exact nonnegative-time spectral exponential envelope for every Hilbert vector. -/
theorem inner_exp_smul_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (M : ℝ)
    (hM : ∀ r ∈ spectrum ℝ A, r ≤ M) (t : ℝ) (ht : 0 ≤ t) (u : E) :
    (inner ℂ u (NormedSpace.exp (t • A) u)).re ≤ Real.exp (t * M) * ‖u‖ ^ 2 := by
  have htA : IsSelfAdjoint (t • A) := by
    change IsSelfAdjoint ((t : ℂ) • A)
    exact IsSelfAdjoint.smul (R := ℂ) (A := E →L[ℂ] E)
      (show IsSelfAdjoint (t : ℂ) by simp [isSelfAdjoint_iff]) hA
  have hc : cfc (fun r : ℝ ↦ Real.exp (t * r)) A = NormedSpace.exp (t • A) := by
    rw [cfc_comp_const_mul t Real.exp A Real.continuous_exp.continuousOn hA,
      CFC.real_exp_eq_normedSpace_exp htA]
  have he : cfc (fun r : ℝ ↦ Real.exp (t * r)) A ≤
      algebraMap ℝ (E →L[ℂ] E) (Real.exp (t * M)) :=
    cfc_le_algebraMap _ _ A
      (fun r hr ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM r hr) ht))
      (by fun_prop) hA
  rw [hc] at he
  exact (inner_le_of_le he u).trans_eq (inner_scalar _ _)

end PAM.SelfAdjointExponentialBounds
