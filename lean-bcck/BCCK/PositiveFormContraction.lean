module
public import BCCK.BoundedLogConvex
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! # Genuine bounded-power contractions in a positive bilinear form

Positive-form Cauchy–Schwarz derives log-convexity of the actual power energies.
An actual uniform power bound therefore forces contraction, including degenerate
forms, without spectral calculus or a supplied target contraction premise.
-/

@[expose] public section
namespace BCCK.PositiveFormContraction
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hs : ∀ u v, b u v = b v u) (hn : ∀ u, 0 ≤ b u u)

include hs hn in
theorem cauchy_schwarz (u v : V) : (b u v)^2 ≤ b u u * b v v := by
  have hp (t : ℝ) : 0 ≤ b u u*(t*t) + (2*b u v)*t + b v v := by
    have h := hn (t • u+v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hs v u] at h
    nlinarith only [h]
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  nlinarith

include hs hn in
theorem apply_le_of_bounded_powers (B : V →ₗ[ℝ] V)
    (hb : ∀ u v, b (B u) v = b u (B v)) (u : V)
    (M : ℝ) (hM : ∀ n : ℕ, b ((B^n) u) ((B^n) u) ≤ M) : b (B u) (B u) ≤ b u u := by
  have hp (n : ℕ) : (B^(n+1)) u = B ((B^n) u) := by rw [pow_succ']; rfl
  have hl (n : ℕ) : (b ((B^(n+1)) u) ((B^(n+1)) u))^2 ≤
      b ((B^n) u) ((B^n) u) * b ((B^(n+2)) u) ((B^(n+2)) u) := by
    have he : b ((B^(n+1)) u) ((B^(n+1)) u) = b ((B^n) u) ((B^(n+2)) u) := by
      rw [hp n, hb, ← hp n, ← hp (n+1)]
    rw [he]
    exact cauchy_schwarz b hs hn _ _
  have h := BoundedLogConvex.first_le (fun n ↦ b ((B^n) u) ((B^n) u))
    (fun n ↦ hn _) hl M hM
  simpa only [pow_one, pow_zero, one_apply_eq_self] using h
end BCCK.PositiveFormContraction
