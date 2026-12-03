module
public import BCCK.WhiteHeatDamping
public import BCCK.ColoredHeatDamping

/-! Weighted supremum closure for the bounded second-moment class on a fixed window. -/

@[expose] public section
open Set
noncomputable section
namespace BCCK.BoundedRestartContraction

theorem vanishes {X : Type*} (m : ℝ → X → ℝ) (a b ρ k K : ℝ)
    (ha : 0 ≤ a) (hρ : 0 < ρ) (hk₀ : 0 ≤ k) (hk : k < 1) (hK : 0 ≤ K)
    (hm₀ : ∀ t ∈ Ioc a b, ∀ x, 0 ≤ m t x) (hm : ∀ t ∈ Ioc a b, ∀ x, m t x ≤ K)
    (step : ∀ B ≥ 0, (∀ t ∈ Ioc a b, ∀ x, m t x ≤ B*Real.exp (ρ*t)) →
      ∀ t ∈ Ioc a b, ∀ x, m t x ≤ (k*B)*Real.exp (ρ*t)) :
    ∀ t ∈ Ioc a b, ∀ x, m t x = 0 := by
  let S : Set ℝ := insert 0 {q | ∃ t ∈ Ioc a b, ∃ x, q = m t x * Real.exp (-(ρ*t))}
  let B := sSup S
  have hn : S.Nonempty := ⟨0,mem_insert _ _⟩
  have hbd : BddAbove S := by
    refine ⟨K,?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨t,ht,x,rfl⟩
    · exact hK
    have hExpo : Real.exp (-(ρ*t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le (ha.trans ht.1.le)))
    exact (mul_le_mul_of_nonneg_left hExpo (hm₀ t ht x)).trans (by simpa only [mul_one] using hm t ht x)
  have hB : 0 ≤ B := le_csSup hbd (mem_insert _ _)
  have hcancel (t : ℝ) :
      Real.exp (-(ρ*t)) * Real.exp (ρ*t) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hun (t : ℝ) (ht : t ∈ Ioc a b) (x : X) : m t x ≤ B*Real.exp (ρ*t) := by
    have hs : m t x*Real.exp (-(ρ*t)) ≤ B :=
      le_csSup hbd (mem_insert_of_mem _ ⟨t,ht,x,rfl⟩)
    have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (ρ*t)).le
    rwa [mul_assoc,hcancel,mul_one] at h
  have hs : B ≤ k*B := by
    apply csSup_le hn
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨t,ht,x,rfl⟩
    · exact mul_nonneg hk₀ hB
    have h := mul_le_mul_of_nonneg_right (step B hB hun t ht x) (Real.exp_pos (-(ρ*t))).le
    rwa [mul_assoc,mul_comm (Real.exp (ρ*t)),hcancel,mul_one] at h
  have hzero : B = 0 := by
    by_contra hn₀
    have hlt := mul_lt_mul_of_pos_right hk (lt_of_le_of_ne hB (Ne.symm hn₀))
    rw [one_mul] at hlt
    exact (not_lt_of_ge hs) hlt
  intro t ht x
  exact le_antisymm (by simpa only [hzero,zero_mul] using hun t ht x) (hm₀ t ht x)

end BCCK.BoundedRestartContraction
