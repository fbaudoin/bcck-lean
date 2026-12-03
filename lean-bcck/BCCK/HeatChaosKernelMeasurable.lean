module

public import BCCK.HeatChaosKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Joint original time-space measurability of physical heat-chaos kernels -/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.HeatChaosKernelMeasurable

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ)
  (initial : ℝ → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))

include hp hi in
/-- Measurability includes the terminal time/point and every original time-space slot. -/
theorem measurable_product (n : ℕ) :
    Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
      HeatChaosKernel.product p initial β n (fun i ↦ (q.2 i).1)
        (fun i ↦ (q.2 i).2) q.1.1 q.1.2) := by
  unfold HeatChaosKernel.product
  apply Measurable.mul
  · apply Measurable.mul
    · exact measurable_const.mul (hp.comp (show Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
        (q.1.1 - (q.2 (Fin.last n)).1, (q.1.2, (q.2 (Fin.last n)).2))) by fun_prop))
    · apply Finset.measurable_prod
      intro i _
      exact hp.comp (show Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
        ((q.2 i.succ).1 - (q.2 i.castSucc).1, ((q.2 i.succ).2, (q.2 i.castSucc).2))) by fun_prop)
  · exact hi.comp (by fun_prop)

/-- The literal strict time simplex is jointly measurable in original time coordinates. -/
theorem measurableSet_chronological (n : ℕ) :
    MeasurableSet {q : (ℝ × X) × (Fin (n + 1) → ℝ × X) |
      HeatChaosKernel.chronological (fun i ↦ (q.2 i).1) q.1.1} := by
  unfold HeatChaosKernel.chronological StrictMono
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
      MeasurableSet.iInter (fun (_ : i < j) ↦ measurableSet_lt (by fun_prop) (by fun_prop))))
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter (fun i ↦
      (measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))

include hp hi in
/-- The chronological physical product has a jointly measurable original representative. -/
theorem measurable_ordered (n : ℕ) :
    Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
      HeatChaosKernel.ordered p initial β n (fun i ↦ (q.2 i).1)
        (fun i ↦ (q.2 i).2) q.1.1 q.1.2) := by
  exact (measurable_product p initial β hp hi n).ite
    (measurableSet_chronological (X := X) n) measurable_const

include hp hi in
/-- Finite exact symmetrization preserves joint original time-space measurability. -/
theorem measurable_kernel (n : ℕ) :
    Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
      HeatChaosKernel.kernel p initial β n (fun i ↦ (q.2 i).1)
        (fun i ↦ (q.2 i).2) q.1.1 q.1.2) := by
  classical
  unfold HeatChaosKernel.kernel
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro a _
  exact (measurable_ordered p initial β hp hi n).comp
    (show Measurable (fun q : (ℝ × X) × (Fin (n + 1) → ℝ × X) ↦
      (q.1, fun i ↦ q.2 (a i))) by fun_prop)

end BCCK.HeatChaosKernelMeasurable
