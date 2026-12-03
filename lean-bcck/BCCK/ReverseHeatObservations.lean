module

public import BCCK.HeatCylinderTerminal

/-! # Exact forward path steps for reversed original noise observation times -/

@[expose] public section
open MeasureTheory
open scoped NNReal BoundedContinuousFunction BigOperators
noncomputable section
namespace BCCK.ReverseHeatObservations
open HeatCylinderMarkov HeatCylinderTerminal

variable {X Ω : Type*} [MetricSpace X]

/-- Process the latest noise slot first, which is the earliest positive path observation. -/
def steps : {n : ℕ} → (Fin n → ℝ≥0) → ℝ≥0 → (Fin n → (X →ᵇ ℝ)) → List (Step X)
  | 0, _, _, _ => []
  | n+1, s, T, f =>
    if h : s (Fin.last n) < T then
      (⟨T - s (Fin.last n), tsub_pos_iff_lt.mpr h⟩, f (Fin.last n)) ::
        steps (fun i : Fin n ↦ s i.castSucc) (s (Fin.last n)) (fun i : Fin n ↦ f i.castSucc)
    else []

/-- The terminal time after the last forward observation is the earliest noise time. -/
def terminalGap : {n : ℕ} → (Fin n → ℝ≥0) → ℝ≥0 → ℝ≥0
  | 0, _, T => T
  | _+1, s, _ => s 0

theorem duration_add_gap {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0)
    (f : Fin n → (X →ᵇ ℝ)) (hmono : StrictMono s) (hT : ∀ i, s i < T) :
    duration (steps s T f) + terminalGap s T = T := by
  induction n generalizing T with
  | zero => simp [steps, terminalGap, duration]
  | succ n ih =>
    have hlast := hT (Fin.last n)
    have hpref : ∀ i : Fin n, s i.castSucc < s (Fin.last n) :=
      fun i ↦ hmono (Fin.castSucc_lt_last i)
    have he := ih (fun i ↦ s i.castSucc) (s (Fin.last n)) (fun i ↦ f i.castSucc)
      (fun _ _ hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)) hpref
    have hGap : terminalGap (fun i : Fin n ↦ s i.castSucc) (s (Fin.last n)) =
        terminalGap s T := by
      cases n <;> rfl
    simp only [steps, dite_eq_left hlast, duration_cons]
    rw [← hGap, add_assoc, he, tsub_add_cancel_of_le hlast.le]

theorem sample_steps (B : ℝ≥0 → Ω → X) {n : ℕ} (s : Fin n → ℝ≥0)
    (T : ℝ≥0) (f : Fin n → (X →ᵇ ℝ)) (hmono : StrictMono s) (hT : ∀ i, s i < T)
    (t : ℝ≥0) (ω : Ω) :
    sample B (steps s T f) t ω = ∏ i, f i (B (t + (T - s i)) ω) := by
  induction n generalizing t T with
  | zero => simp only [steps, sample, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    have hlast := hT (Fin.last n)
    have hpref : ∀ i : Fin n, s i.castSucc < s (Fin.last n) :=
      fun i ↦ hmono (Fin.castSucc_lt_last i)
    have htime (i : Fin n) :
        t + (T - s (Fin.last n)) + (s (Fin.last n) - s i.castSucc) =
          t + (T - s i.castSucc) := by
      rw [add_assoc, tsub_add_tsub_cancel hlast.le (hpref i).le]
    simp only [steps, dite_eq_left hlast, sample]
    rw [ih (fun i ↦ s i.castSucc) (s (Fin.last n)) (fun i ↦ f i.castSucc)
      (fun _ _ hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)) hpref]
    simp only [htime, Fin.prod_univ_castSucc]
    exact mul_comm _ _

end BCCK.ReverseHeatObservations
