module
public import Mathlib.Probability.Martingale.OptionalStopping

/-! # Finite grid hitting bound for a nonnegative supermartingale -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section

namespace BCCK.FiniteSupermartingaleHit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {f : ℕ → Ω → ℝ}

/-- A nonnegative supermartingale bounds the threshold times the probability
that the original grid has reached that threshold, by its initial expectation. -/
theorem measure_hit_le (hf : Supermartingale f G P) (hn : ∀ j ω, 0 ≤ f j ω)
    (N : ℕ) (a : ℝ) :
    a * P.real {ω | ∃ j ≤ N, a ≤ f j ω} ≤ ∫ ω, f 0 ω ∂P := by
  let S : Set Ω := {ω | ∃ j ≤ N, a ≤ f j ω}
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn f (Ici a) 0 N ω : ℕ)
  have hτ : IsStoppingTime G τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτN (ω : Ω) : τ ω ≤ N := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hτ0 : (fun _ : Ω ↦ (0 : WithTop ℕ)) ≤ τ := by
    intro ω
    exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
  have hS : MeasurableSet S := by
    have he : S = ⋃ j : {j : ℕ // j ≤ N}, {ω | a ≤ f j ω} := by
      ext ω
      simp only [S, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨j,hj,ha⟩ ↦ ⟨j,hj,ha⟩,fun ⟨j,hj,ha⟩ ↦ ⟨j,hj,ha⟩⟩
    rw [he]
    exact MeasurableSet.iUnion (fun j ↦ measurableSet_le measurable_const
      ((hf.stronglyMeasurable j).measurable.mono (G.le j) le_rfl))
  have hhit (ω : Ω) (hω : ω ∈ S) : a ≤ stoppedValue f τ ω := by
    apply stoppedValue_hittingBtwn_mem (s := Ici a)
    obtain ⟨j,hj,ha⟩ := hω
    exact ⟨j,⟨Nat.zero_le j,hj⟩,ha⟩
  have hi : Integrable (stoppedValue f τ) P :=
    integrable_stoppedValue ℕ hτ hf.integrable hτN
  have hs (ω : Ω) : 0 ≤ stoppedValue f τ ω := hn _ _
  have hstop := hf.neg.expected_stoppedValue_mono (isStoppingTime_const G (0 : ℕ)) hτ hτ0 hτN
  have hl : (∫ ω, stoppedValue f τ ω ∂P) ≤ ∫ ω, f 0 ω ∂P := by
    have he : stoppedValue (-f) τ = -(stoppedValue f τ) := rfl
    rw [he,stoppedValue_const] at hstop
    change (∫ ω, -(f 0 ω) ∂P) ≤ ∫ ω, -(stoppedValue f τ ω) ∂P at hstop
    rw [integral_neg,integral_neg,neg_le_neg_iff] at hstop
    exact hstop
  calc
    a * P.real S ≤ ∫ ω in S, stoppedValue f τ ω ∂P := by
      simpa only [mul_comm] using setIntegral_ge_of_const_le_real hS (measure_ne_top P S) hhit hi.integrableOn
    _ ≤ ∫ ω, stoppedValue f τ ω ∂P := by
      rw [← integral_indicator hS]
      apply integral_mono (hi.indicator hS) hi
      intro ω
      exact indicator_le_self' (fun _ _ ↦ hs _) _
    _ ≤ _ := hl

end BCCK.FiniteSupermartingaleHit
