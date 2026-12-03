module
public import BCCK.DyadicGridLaw

/-! # The dyadic coordinate marginal and successive coordinate pair laws -/

@[expose] public section
open Finset Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
set_option maxHeartbeats 600000

namespace BCCK.DyadicGridPairs
open DiscreteMarkovGrid (Prefix step)
open DyadicGridLaw

variable {X : Type*} [MeasurableSpace X]

private theorem law_from_dirac (K : Kernel X X) [IsMarkovKernel K] (x : X) :
    DiscreteMarkovGrid.law K x = VaryingGridLaw.law (Measure.dirac x) (fun _ ↦ K) := by
  let e : Prefix X 0 ≃ᵐ X := MeasurableEquiv.piUnique _
  let κ := fun n ↦ step K n
  have hconst : e.symm x = fun _ : Finset.Iic 0 ↦ x := by
    funext i
    have hi : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2))
    subst i
    rfl
  change Kernel.traj (X := fun _ ↦ X) κ 0 (fun _ ↦ x) =
    Kernel.traj (X := fun _ ↦ X) κ 0 ∘ₘ ((Measure.dirac x).map e.symm)
  rw [Measure.map_dirac' e.symm.measurable, Measure.dirac_bind (Kernel.measurable _), hconst]

/-- The adjacent pair in a point-started grid has the exact transition at its first state. -/
theorem map_law_adjacent (K : Kernel X X) [IsMarkovKernel K] (x : X) (n : ℕ) :
    (DiscreteMarkovGrid.law K x).map (fun a : ℕ → X ↦ (a n,a (n+1))) =
      ((K^n) x) ⊗ₘ K := by
  have h := VaryingGridLaw.map_eval_pair (Measure.dirac x) (fun _ ↦ K) n
  rw [← law_from_dirac K x, DiscreteGridMarginals.map_law_eval K x n] at h
  exact h

/-- A grid step iterates to the transition at its literal elapsed time. -/
theorem transition_pow (T : ℝ≥0 → Kernel X X)
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (h : ℝ≥0) (k : ℕ) : (T h)^k = T ((k:ℝ≥0)*h) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact hzero.symm
  | succ k ih =>
    rw [Kernel.pow_add, pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ih, hcomp, add_comm]

variable [StandardBorelSpace X] [Nonempty X]

/-- The coordinate represented by a grid index has the transition law at its actual time. -/
theorem map_observe_grid (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) (n k : ℕ) :
    (ensemble T x).map (observe (time n k)) = T (clock n k) x := by
  rw [Measure.map_congr ((ae_observe_time_eq T hcomp x).mono (fun _ ha ↦ ha n k))]
  change (ensemble T x).map ((fun a : ℕ → X ↦ a k) ∘ (fun a : ℕ → ℕ → X ↦ a n)) = _
  rw [← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply n),
    map_ensemble_level T hcomp x n]
  unfold gridLaw
  rw [DiscreteGridMarginals.map_law_eval, transition_pow T hzero hcomp, clock]

/-- The law of the measurable observation at any dyadic time is the original transition. -/
theorem map_observe (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) (t : Time) :
    (ensemble T x).map (observe t) = T t.val x := by
  obtain ⟨⟨n,k⟩, hk⟩ := t.property
  have ht : time n k = t := Subtype.ext hk
  rw [← ht]
  exact map_observe_grid T hzero hcomp x n k

/-- Two consecutive observations at any mesh level have the exact transition pair law on the
common dyadic probability space. -/
theorem map_observe_adjacent (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) (n k : ℕ) :
    (ensemble T x).map (fun a ↦ (observe (time n k) a, observe (time n (k+1)) a)) =
      (T (clock n k) x) ⊗ₘ T (mesh n) := by
  have h :
      (fun a ↦ (observe (time n k) a, observe (time n (k+1)) a)) =ᵐ[ensemble T x]
        (fun a ↦ (a n k,a n (k+1))) :=
    (ae_observe_time_eq T hcomp x).mono (fun _ ha ↦ Prod.ext (ha n k) (ha n (k+1)))
  rw [Measure.map_congr h]
  let f : (ℕ → X) → X × X := fun a ↦ (a k,a (k+1))
  have hf : Measurable f := (measurable_pi_apply k).prodMk (measurable_pi_apply (k+1))
  change (ensemble T x).map (f ∘ (fun a : ℕ → ℕ → X ↦ a n)) = _
  rw [← Measure.map_map hf (measurable_pi_apply n), map_ensemble_level T hcomp x n]
  unfold gridLaw f
  rw [map_law_adjacent, transition_pow T hzero hcomp, clock]

end BCCK.DyadicGridPairs
