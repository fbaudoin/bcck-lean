module

public import PAM.LocallyFiniteGraph

/-! # Uniformization of a finite symmetric conductance row with killing -/

@[expose] public section

open scoped BigOperators ENNReal Classical
noncomputable section

namespace BCCK.FiniteUniformizedDrift

variable {V : Type*} [Fintype V]
  (w : V → V → ℝ) (m d : V → ℝ) (K : ℝ)

def activeDegree (x : V) : ℝ := ∑ y, w x y

def augmented (x y : V) : ℝ :=
  w x y + if x = y then K * m x - activeDegree w x else 0

theorem sum_augmented (x : V) : ∑ y, augmented w m K x y = K * m x := by
  simp only [augmented, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, activeDegree]
  ring

def graph (hK : 0 < K) (hm : ∀ x, 0 < m x) (hws : ∀ x y, w x y = w y x)
    (hwp : ∀ x y, 0 ≤ w x y) (hdeg : ∀ x, activeDegree w x ≤ K * m x) :
    PAM.LocallyFiniteGraph.WeightedGraph V where
  conductance x := Finsupp.equivFunOnFinite.symm (augmented w m K x)
  symmetric x y := by
    change augmented w m K x y = augmented w m K y x
    by_cases h : x = y
    · subst y
      rfl
    · simp [augmented, h, Ne.symm h, hws x y]
  nonneg x y := by
    change 0 ≤ augmented w m K x y
    exact add_nonneg (hwp x y) (by split <;> simp_all [sub_nonneg])
  mass_pos x := by
    rw [Finsupp.equivFunOnFinite_symm_sum, sum_augmented]
    exact mul_pos hK (hm x)

variable (hK : 0 < K) (hm : ∀ x, 0 < m x) (hws : ∀ x y, w x y = w y x)
  (hwp : ∀ x y, 0 ≤ w x y) (hdeg : ∀ x, activeDegree w x ≤ K * m x)

local notation "G" => graph w m K hK hm hws hwp hdeg

theorem mass_eq (x : V) : (G).mass x = K * m x := by
  change (Finsupp.equivFunOnFinite.symm (augmented w m K x)).sum (fun _ t ↦ t) = _
  rw [Finsupp.equivFunOnFinite_symm_sum, sum_augmented]

def potential (x : V) : ℝ := (activeDegree w x - d x) / (K * m x)

def normalizedRow (u : V → ℝ) (x : V) : ℝ :=
  ∑ y, (G).transition x y * u y + (potential w m d K x - 1) * u x

theorem row_eq (u : V → ℝ) (x : V) :
    K * normalizedRow w m d K hK hm hws hwp hdeg u x =
      ((∑ y, w x y * u y) - d x * u x) / m x := by
  rw [normalizedRow]
  have htrans (y : V) : (G).transition x y = augmented w m K x y / (K * m x) := by
    rw [PAM.LocallyFiniteGraph.WeightedGraph.transition, mass_eq]
    rfl
  simp only [htrans, potential]
  have hrewrite (y : V) :
      augmented w m K x y / (K * m x) * u y =
        w x y * u y / (K * m x) +
          if x = y then (K * m x - activeDegree w x) * u x / (K * m x) else 0 := by
    by_cases h : x = y
    · subst y
      simp only [augmented, ite_true]
      ring
    · simp only [augmented, h, ite_false, add_zero]
      ring
  have hsum : (∑ y, w x y * u y / (K * m x)) =
      (∑ y, w x y * u y) / (K * m x) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hsum]
  field_simp [(ne_of_gt hK), (ne_of_gt (hm x))]
  ring

end BCCK.FiniteUniformizedDrift
