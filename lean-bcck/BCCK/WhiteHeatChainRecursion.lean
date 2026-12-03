module

public import BCCK.HeatChaosKernelMeasurable

/-! # Literal last-slot recursion of the original ordered heat-chain kernel

Order zero is the original initial heat profile. Each positive order appends
the actual latest time-space slot with its strict source cutoff. The recursion
is proved equal to the source finite heat-chain formula, not assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace BCCK.WhiteHeatChainRecursion
variable {X : Type*} (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)

/-- The actual all-order scalar chain, retaining the original zero-order initial profile. -/
def chain : (k : ℕ) → (Fin k → ℝ × X) → ℝ → X → ℝ
  | 0, _, t, x => initial t x
  | k + 1, w, t, x => if 0 < (w (Fin.last k)).1 ∧ (w (Fin.last k)).1 < t then
      β * p (t - (w (Fin.last k)).1) x (w (Fin.last k)).2 *
        chain k (fun i ↦ w i.castSucc) (w (Fin.last k)).1 (w (Fin.last k)).2 else 0

/-- Exact source chronology decomposes into the original prefix and latest strict cutoff. -/
theorem chronological_succ (k : ℕ) (s : Fin (k + 1) → ℝ) (t : ℝ) :
    HeatChaosKernel.chronological s t ↔
      HeatChaosKernel.chronological (fun i : Fin k ↦ s i.castSucc) (s (Fin.last k)) ∧
        0 < s (Fin.last k) ∧ s (Fin.last k) < t := by
  constructor
  · rintro ⟨hmono, hbounds⟩
    refine ⟨⟨fun _ _ hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij), ?_⟩, hbounds _⟩
    intro i
    exact ⟨(hbounds _).1, hmono (Fin.castSucc_lt_last i)⟩
  · rintro ⟨⟨hmono, hbounds⟩, hlast⟩
    constructor
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨b, rfl⟩ | rfl
        · exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
        · exact (hbounds a).2
      · exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
      · exact ⟨(hbounds a).1, (hbounds a).2.trans hlast.2⟩
      · exact hlast

/-- The original finite product has its literal beta-times-last-heat-factor recursion. -/
theorem product_succ (n : ℕ) (s : Fin (n + 2) → ℝ) (y : Fin (n + 2) → X)
    (t : ℝ) (x : X) :
    HeatChaosKernel.product p initial β (n + 1) s y t x =
      β * p (t - s (Fin.last (n + 1))) x (y (Fin.last (n + 1))) *
        HeatChaosKernel.product p initial β n (fun i ↦ s i.castSucc)
          (fun i ↦ y i.castSucc) (s (Fin.last (n + 1))) (y (Fin.last (n + 1))) := by
  unfold HeatChaosKernel.product
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ]
  rw [pow_succ]
  ring

/-- The source positive-order ordered kernel has its actual last-slot recursion on every tuple. -/
theorem ordered_succ (n : ℕ) (s : Fin (n + 2) → ℝ) (y : Fin (n + 2) → X)
    (t : ℝ) (x : X) :
    HeatChaosKernel.ordered p initial β (n + 1) s y t x =
      if 0 < s (Fin.last (n + 1)) ∧ s (Fin.last (n + 1)) < t then
        β * p (t - s (Fin.last (n + 1))) x (y (Fin.last (n + 1))) *
          HeatChaosKernel.ordered p initial β n (fun i ↦ s i.castSucc)
            (fun i ↦ y i.castSucc) (s (Fin.last (n + 1))) (y (Fin.last (n + 1))) else 0 := by
  classical
  simp only [HeatChaosKernel.ordered, chronological_succ, product_succ]
  split_ifs <;> simp_all

/-- The constructed all-order chain is exactly the original positive-order source expression. -/
theorem chain_eq_ordered (n : ℕ) (w : Fin (n + 1) → ℝ × X) (t : ℝ) (x : X) :
    chain p initial β (n + 1) w t x =
      HeatChaosKernel.ordered p initial β n (fun i ↦ (w i).1) (fun i ↦ (w i).2) t x := by
  induction n generalizing t x with
  | zero =>
    have hc : HeatChaosKernel.chronological (fun i : Fin 1 ↦ (w i).1) t ↔
        0 < (w 0).1 ∧ (w 0).1 < t := by
      rw [chronological_succ]
      simp [HeatChaosKernel.chronological, StrictMono]
    simp only [chain, HeatChaosKernel.ordered, hc, HeatChaosKernel.product,
      Nat.zero_add, pow_one, Fin.prod_univ_zero, mul_one]
    rfl
  | succ n ih =>
    rw [chain, ordered_succ, ih]

variable [MeasurableSpace X]
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))
include hp hi

/-- Every terminal time/point and every original coordinate remains jointly measurable. -/
theorem measurable_chain (k : ℕ) :
    Measurable (fun q : (ℝ × X) × (Fin k → ℝ × X) ↦ chain p initial β k q.2 q.1.1 q.1.2) := by
  cases k with
  | zero => exact hi.comp measurable_fst
  | succ n =>
    simp_rw [chain_eq_ordered]
    exact HeatChaosKernelMeasurable.measurable_ordered p initial β hp hi n

end BCCK.WhiteHeatChainRecursion
