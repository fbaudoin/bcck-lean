module
public import BCCK.WhiteHeatChainMeasure
public import BCCK.WhiteHeatChainRecursion
public import Mathlib.Data.Fin.Rev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Time reversal on the exact finite box and ordered heat simplex -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.FundamentalTimeReversal

/-- Reversal preserves the actual restricted Lebesgue measure of the observation interval. -/
theorem time_measurePreserving (T : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ T-u)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 T)) := by
  have h := volume.measurePreserving_sub_left T
  have he : (fun u : ℝ ↦ T-u) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext u
    change (0 < T-u ∧ T-u < T) ↔ (0 < u ∧ u < T)
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩
  refine ⟨h.measurable,?_⟩
  rw [← he,← Measure.restrict_map h.measurable measurableSet_Ioo,h.map_eq,he]

variable {X : Type*}

/-- The actual paired time and space variables reverse together. -/
def reverse (T : ℝ) {n : ℕ} (w : Fin n → ℝ × X) (i : Fin n) : ℝ × X :=
  (T-(w i.rev).1,(w i.rev).2)

/-- The full finite observation box, with the original spatial measure. -/
def box [MeasurableSpace X] (μ : Measure X) (T : ℝ) (n : ℕ) : Measure (Fin n → ℝ × X) :=
  Measure.pi fun _ ↦ (volume.restrict (Ioo 0 T)).prod μ

/-- Reversal is involutive on all time-space tuples. -/
theorem reverse_reverse (T : ℝ) {n : ℕ} (w : Fin n → ℝ × X) :
    reverse T (reverse T w) = w := by
  funext i
  simp [reverse]

/-- Reversal preserves every originally ordered tuple and its strict endpoints. -/
theorem chronological_reverse (T : ℝ) {n : ℕ} (w : Fin n → ℝ × X) :
    HeatChaosKernel.chronological (fun i ↦ (reverse T w i).1) T ↔
      HeatChaosKernel.chronological (fun i ↦ (w i).1) T := by
  have forward (v : Fin n → ℝ × X)
      (h : HeatChaosKernel.chronological (fun i ↦ (v i).1) T) :
      HeatChaosKernel.chronological (fun i ↦ (reverse T v i).1) T := by
    constructor
    · intro i j hij
      change T-(v i.rev).1 < T-(v j.rev).1
      exact sub_lt_sub_left (h.1 (Fin.rev_lt_rev.mpr hij)) _
    · intro i
      have hi := h.2 i.rev
      exact ⟨sub_pos.mpr hi.2,sub_lt_self _ hi.1⟩
  exact ⟨fun h ↦ reverse_reverse T w ▸ forward (reverse T w) h,forward w⟩

/-- Reflecting the times and reversing the coordinate order preserves the entire original box. -/
theorem box_measurePreserving [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (T : ℝ) (n : ℕ) :
    MeasurePreserving (reverse (X := X) T (n := n)) (box μ T n) (box μ T n) := by
  let b := (volume.restrict (Ioo 0 T)).prod μ
  let f : ℝ × X → ℝ × X := fun u ↦ (T-u.1,u.2)
  have hf : MeasurePreserving f b b :=
    (time_measurePreserving T).prod (MeasurePreserving.id μ)
  have hp := measurePreserving_pi (fun _ : Fin n ↦ b) (fun _ : Fin n ↦ b) (fun _ ↦ hf)
  have hr := measurePreserving_piCongrLeft (fun _ : Fin n ↦ b) (Fin.revPerm (n := n))
  have hrev : MeasurePreserving (fun (w : Fin n → ℝ × X) i ↦ w i.rev) (box μ T n) (box μ T n) := by
    have he : (fun (w : Fin n → ℝ × X) i ↦ w i.rev) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × X) Fin.revPerm) := by
      funext w i
      simpa only [Fin.revPerm_apply,Fin.rev_rev] using
        (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ ↦ ℝ × X) w i.rev).symm
    rw [he]
    exact hr
  exact hp.comp hrev

/-- The two half regions cover the original simplex, including a possible overlap. -/
theorem half_cover (T : ℝ) (n : ℕ) (w : Fin (n+1) → ℝ × X)
    (h : HeatChaosKernel.chronological (fun i ↦ (w i).1) T) :
    T/2 ≤ (w (Fin.last n)).1 ∨ (w 0).1 ≤ T/2 := by
  have hle := h.1.monotone (show (0 : Fin (n+1)) ≤ Fin.last n from bot_le)
  exact (le_total (T/2) (w (Fin.last n)).1).imp id (fun hh ↦ hle.trans hh)

/-- Reversal exchanges the early-first and late-last regions without changing their closed cutoffs. -/
theorem late_reverse_iff (T : ℝ) (n : ℕ) (w : Fin (n+1) → ℝ × X) :
    T/2 ≤ (reverse T w (Fin.last n)).1 ↔ (w 0).1 ≤ T/2 := by
  simp only [reverse,Fin.rev_last]
  constructor <;> intro h <;> linarith

end BCCK.FundamentalTimeReversal
