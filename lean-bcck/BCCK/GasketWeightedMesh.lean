module
public import BCCK.GasketFiniteQuadratic
public import BCCK.GasketEdges
public import PAM.ExponentialJensenGap

/-! # Exponential weights in the exact gasket cell energy -/

@[expose] public section
open scoped BigOperators
noncomputable section

namespace BCCK.GasketWeightedMesh
open GasketCompactSet

/-- The symmetric two-sided exponential correction is at most quadratic. -/
theorem exponential_pair_bound (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ Real.exp z + Real.exp (-z) - 2 ∧
    Real.exp z + Real.exp (-z) - 2 ≤ 2*Real.exp 1*z^2 := by
  have hp := Real.add_one_le_exp z
  have hm := Real.add_one_le_exp (-z)
  have hp' := PAM.ExponentialJensenGap.exp_le_one_add_self_add_sq_exp_abs z
  have hm' := PAM.ExponentialJensenGap.exp_le_one_add_self_add_sq_exp_abs (-z)
  rw [abs_neg, neg_sq] at hm'
  have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (sq_nonneg z)
  constructor <;> linarith

/-- A single unordered edge retains the exact symmetric weighted expansion. -/
theorem edge_identity (η a b u v : ℝ) :
    (Real.exp (-η*a)*u - Real.exp (-η*b)*v) *
      (Real.exp (η*a)*u - Real.exp (η*b)*v) =
        (u-v)^2-u*v*(Real.exp (η*(a-b)) + Real.exp (-η*(a-b))-2) := by
  have h₁ : Real.exp (-η*a)*Real.exp (η*a) = 1 := by
    rw [← Real.exp_add, show -η*a+η*a=0 by ring, Real.exp_zero]
  have h₂ : Real.exp (-η*b)*Real.exp (η*b) = 1 := by
    rw [← Real.exp_add, show -η*b+η*b=0 by ring, Real.exp_zero]
  have h₃ : Real.exp (-η*a)*Real.exp (η*b) = Real.exp (-η*(a-b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₄ : Real.exp (-η*b)*Real.exp (η*a) = Real.exp (η*(a-b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination u^2*h₁+v^2*h₂-u*v*h₃-u*v*h₄

theorem weighted_edge_lower (η a b u v M : ℝ) (hM : 0 ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hη : |η*(a-b)| ≤ 1) :
    (u-v)^2-(2*Real.exp 1*η^2*M^2)*(a-b)^2 ≤
      (Real.exp (-η*a)*u-Real.exp (-η*b)*v) *
        (Real.exp (η*a)*u-Real.exp (η*b)*v) := by
  rw [edge_identity]
  obtain ⟨h0,h1⟩ := exponential_pair_bound (η*(a-b)) hη
  have hp : u*v ≤ M^2 := by
    calc
      u*v ≤ |u*v| := le_abs_self _
      _ = |u| * |v| := abs_mul u v
      _ ≤ M*M := mul_le_mul hu hv (abs_nonneg _) hM
      _ = M^2 := (sq M).symm
  have hq := mul_le_mul hp h1 h0 (sq_nonneg M)
  rw [mul_pow] at hq
  have he : M^2*(2*Real.exp 1*(η^2*(a-b)^2)) =
      (2*Real.exp 1*η^2*M^2)*(a-b)^2 := by ring
  rw [he] at hq
  rw [neg_mul]
  exact sub_le_sub_left hq ((u-v)^2)

def edgePair (i k : Fin 3) (f g : Plane → ℝ) : ℝ :=
  (f (vertex i)-f (vertex k))*(g (vertex i)-g (vertex k))

/-- The literal polarized mesh sum before the physical depth renormalization. -/
def rawPair : ℕ → (Plane → ℝ) → (Plane → ℝ) → ℝ
  | 0, f, g => edgePair 0 1 f g + edgePair 1 2 f g + edgePair 2 0 f g
  | n+1, f, g => ∑ i : Fin 3, rawPair n (f ∘ map i) (g ∘ map i)

theorem rawPair_eq_polarization (n : ℕ) (f g : Plane → ℝ) :
    rawPair n f g =
      (GasketEnergyLimit.rawEnergy n (f+g)-GasketEnergyLimit.rawEnergy n (f-g))/4 := by
  induction n generalizing f g with
  | zero =>
    simp only [rawPair,edgePair,GasketEnergyLimit.rawEnergy,GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy,Pi.add_apply,Pi.sub_apply]
    ring
  | succ n ih =>
    simp only [rawPair,GasketEnergyLimit.rawEnergy,ih]
    rw [← Finset.sum_sub_distrib,Finset.sum_div]
    rfl

def weighted (η : ℝ) (ψ f : Plane → ℝ) : Plane → ℝ := fun x ↦ Real.exp (η*ψ x)*f x

/-- On a single cell, the finite-mesh error is bounded by its actual weight energy. -/
theorem rawPair_lower (n : ℕ) (η M : ℝ) (ψ f : Plane → ℝ)
    (hM : 0 ≤ M) (hf : ∀ x ∈ compact, |f x| ≤ M)
    (hη : ∀ x ∈ compact, ∀ y ∈ compact, |η*(ψ x-ψ y)| ≤ 1) :
    GasketEnergyLimit.rawEnergy n f -
      (2*Real.exp 1*η^2*M^2)*GasketEnergyLimit.rawEnergy n ψ ≤
        rawPair n (weighted (-η) ψ f) (weighted η ψ f) := by
  induction n generalizing ψ f with
  | zero =>
    have h (i k : Fin 3) :=
      weighted_edge_lower η (ψ (vertex i)) (ψ (vertex k)) (f (vertex i)) (f (vertex k)) M
        hM (hf _ (GasketEdges.vertex_mem i)) (hf _ (GasketEdges.vertex_mem k))
          (hη _ (GasketEdges.vertex_mem i) _ (GasketEdges.vertex_mem k))
    simp only [rawPair,weighted,edgePair,GasketEnergyLimit.rawEnergy,GasketCellEnergy.boundaryEnergy,
      PAM.GasketHarmonicExtension.boundaryEnergy]
    linarith only [h 0 1,h 1 2,h 2 0]
  | succ n ih =>
    simp only [GasketEnergyLimit.rawEnergy,rawPair,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact ih (ψ ∘ map i) (f ∘ map i)
      (fun x hx ↦ hf _ (GasketEdges.map_mem i hx))
      (fun x hx y hy ↦ hη _ (GasketEdges.map_mem i hx) _ (GasketEdges.map_mem i hy))

end BCCK.GasketWeightedMesh
