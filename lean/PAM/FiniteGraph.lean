module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

/-!
# The energy identity on a finite weighted graph

This module formalizes the finite-vertex specialization of `eq:graph-energy` in `paper/main.tex`.
Conductances are real, symmetric, and nonnegative. Loops are allowed and vertex masses are
strictly positive. Functions are complex-valued. The weighted pairing conjugates its first
argument, and the identity uses the manuscript's order `⟨-Δ f, f⟩`.

Connectivity is unnecessary for this identity. No countable-graph operator or semigroup is built.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace PAM.FiniteGraph

variable {V : Type*} [Fintype V]

/-- A finite weighted graph, allowing loops, with the manuscript's positive-mass convention. -/
structure WeightedGraph (V : Type*) [Fintype V] where
  conductance : V → V → ℝ
  symmetric : ∀ x y, conductance x y = conductance y x
  nonneg : ∀ x y, 0 ≤ conductance x y
  mass_pos : ∀ x, 0 < ∑ y, conductance x y

namespace WeightedGraph

noncomputable section

variable (G : WeightedGraph V)

/-- Vertex mass, including the diagonal conductance of a loop. -/
def mass (x : V) : ℝ := ∑ y, G.conductance x y

/-- The normalized transition coefficients `P(x,y) = c(x,y) / μ(x)`. -/
def transition (x y : V) : ℝ := G.conductance x y / G.mass x

/-- The rate-one normalized graph generator on complex-valued functions. -/
def laplacian (f : V → ℂ) (x : V) : ℂ :=
  ∑ y, (G.transition x y : ℂ) * (f y - f x)

/-- The finite weighted pairing, conjugate-linear in its first argument. -/
def weightedInner (f g : V → ℂ) : ℂ := ∑ x, (G.mass x : ℂ) * conj (f x) * g x

/-- The real Dirichlet energy, with ordered pairs and the manuscript's factor `1/2`. -/
def dirichletEnergy (f : V → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, G.conductance x y * ‖f y - f x‖ ^ 2

/-- Multiplying a transition coefficient by its vertex mass recovers the conductance. -/
theorem mass_mul_transition (x y : V) : G.mass x * G.transition x y = G.conductance x y := by
  exact mul_div_cancel₀ _ (ne_of_gt (G.mass_pos x))

/-- Removing the mass normalization from the generator. -/
theorem mass_mul_laplacian (f : V → ℂ) (x : V) :
    (G.mass x : ℂ) * G.laplacian f x =
      ∑ y, (G.conductance x y : ℂ) * (f y - f x) := by
  simp only [laplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, ← Complex.ofReal_mul, G.mass_mul_transition]

private theorem weightedInner_neg_laplacian_eq_sum (f : V → ℂ) :
    G.weightedInner (fun x ↦ -G.laplacian f x) f =
      ∑ x, ∑ y, (G.conductance x y : ℂ) * conj (f x - f y) * f x := by
  unfold weightedInner
  apply Finset.sum_congr rfl
  intro x _
  have h : (G.mass x : ℂ) * (-G.laplacian f x) =
      ∑ y, (G.conductance x y : ℂ) * (f x - f y) := by
    rw [mul_neg, G.mass_mul_laplacian, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  calc
    (G.mass x : ℂ) * conj (-G.laplacian f x) * f x =
        conj ((G.mass x : ℂ) * (-G.laplacian f x)) * f x := by simp
    _ = conj (∑ y, (G.conductance x y : ℂ) * (f x - f y)) * f x := by rw [h]
    _ = ∑ y, (G.conductance x y : ℂ) * conj (f x - f y) * f x := by
      simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]

/-- The finite-graph specialization of `eq:graph-energy`, with complex-valued functions.
The equality is in `ℂ`; its right-hand side is the real Dirichlet energy embedded in `ℂ`. -/
theorem graph_energy (f : V → ℂ) :
    G.weightedInner (fun x ↦ -G.laplacian f x) f = (G.dirichletEnergy f : ℂ) := by
  rw [G.weightedInner_neg_laplacian_eq_sum]
  have hswap :
      (∑ x, ∑ y, (G.conductance x y : ℂ) * conj (f x - f y) * f x) =
        ∑ x, ∑ y, (G.conductance x y : ℂ) * conj (f y - f x) * f y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [G.symmetric y x]
  have hdouble :
      2 * (∑ x, ∑ y, (G.conductance x y : ℂ) * conj (f x - f y) * f x) =
        ∑ x, ∑ y, (G.conductance x y : ℂ) * (Complex.normSq (f y - f x) : ℂ) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sub]
    ring
  have henergy : (G.dirichletEnergy f : ℂ) =
      (1 / 2 : ℂ) * ∑ x, ∑ y,
        (G.conductance x y : ℂ) * (Complex.normSq (f y - f x) : ℂ) := by
    simp only [dirichletEnergy, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [henergy, ← hdouble]
  ring

/-- The Dirichlet energy of every complex-valued function is nonnegative. -/
theorem dirichletEnergy_nonneg (f : V → ℂ) : 0 ≤ G.dirichletEnergy f := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (G.nonneg x y) (sq_nonneg _)

end

end WeightedGraph

end PAM.FiniteGraph
