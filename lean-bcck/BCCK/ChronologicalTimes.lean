module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Tied physical time tuples form a Lebesgue-null set

The proof splits off a genuine original coordinate and uses atomlessness of
Lebesgue time in the remaining coordinate. It applies also to restricted
positive time, without a probability normalization.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.ChronologicalTimes

/-- Distinct original coordinates are almost surely unequal under finite product Lebesgue time. -/
theorem ae_ne (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∀ᵐ s : Fin (n + 1) → ℝ ∂Measure.pi (fun _ ↦ volume), s i ≠ s j := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij.symm
  have hp : ∀ᵐ q : ℝ × (Fin n → ℝ)
      ∂(volume.prod (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)))), q.1 ≠ q.2 a := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × (Fin n → ℝ) ↦ q.1 ≠ q.2 a)
      (by
        simpa only [Function.comp_apply, Set.compl_ofPred] using
          (measurableSet_eq_fun (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
            ((measurable_pi_apply a).comp measurable_snd)).compl)).mpr
    exact Filter.Eventually.of_forall (fun r ↦
      (Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℝ)) a r).mono
        (fun _ h ↦ h.symm))
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦
    (volume : Measure ℝ)) i).quasiMeasurePreserving.ae hp
  simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth, ha] using h

/-- The full finite tuple has distinct times almost everywhere, including the one-slot case. -/
theorem ae_injective (n : ℕ) :
    ∀ᵐ s : Fin (n + 1) → ℝ ∂Measure.pi (fun _ ↦ volume), Function.Injective s := by
  have h : ∀ᵐ s : Fin (n + 1) → ℝ ∂Measure.pi (fun _ ↦ volume),
      ∀ i j, i ≠ j → s i ≠ s j := by
    exact ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h ↦ (h hij).elim)
      · exact (ae_ne n i j hij).mono (fun _ hs _ ↦ hs)))
  filter_upwards [h] with s hs
  intro i j he
  by_contra hij
  exact hs i j hij he

/-- The paper's sorting permutation strictly orders the original time tuple almost everywhere. -/
theorem ae_strictMono_sort (n : ℕ) :
    ∀ᵐ s : Fin (n + 1) → ℝ ∂Measure.pi (fun _ ↦ volume),
      StrictMono (s ∘ Tuple.sort s) := by
  filter_upwards [ae_injective n] with s hs
  exact (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)

end BCCK.ChronologicalTimes
