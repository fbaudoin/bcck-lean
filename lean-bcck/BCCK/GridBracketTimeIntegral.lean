module
public import BCCK.GivenGridBracket
public import PAM.HilbertStepEnergy

/-! # Exact original time-energy integral for a finite grid bracket -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace BCCK.GridBracketTimeIntegral

variable {Ω H J : Type*} [NormedAddCommGroup H]
  (t : ℕ → ℝ≥0) (ht : Monotone t) (u : ℕ → J → H) (L : ℕ → Ω → J)

open PAM.HilbertStepEnergy (timeMeasure)

include ht in
/-- Actual time energy of any literal cell field is its finite bracket. -/
theorem eq_integral (n : ℕ) (ω : Ω) (f : ℝ≥0 → H)
    (hi : IntegrableOn (fun s ↦ ‖f s‖^2) (Ioc (t 0) (t n)) timeMeasure)
    (he : ∀ k < n, ∀ s ∈ Ioc (t k) (t (k+1)), f s = u k (L k ω)) :
    GivenGridBracket.bracket t u L n ω =
      ∫ s in Ioc (t 0) (t n), ‖f s‖^2 ∂timeMeasure := by
  have h : ∀ m ≤ n, GivenGridBracket.bracket t u L m ω =
      ∫ s in Ioc (t 0) (t m), ‖f s‖^2 ∂timeMeasure := by
    intro m
    induction m with
    | zero => intro _; simp [GivenGridBracket.bracket]
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := (Nat.le_succ m).trans hm
      have hmt := ht hm'
      have hms := ht (Nat.le_succ m)
      have hUnit : IntegrableOn (fun s ↦ ‖f s‖^2) (Ioc (t m) (t (m+1))) timeMeasure :=
        hi.mono_set (Ioc_subset_Ioc (ht (Nat.zero_le m)) (ht hm))
      have hPrefix : IntegrableOn (fun s ↦ ‖f s‖^2) (Ioc (t 0) (t m)) timeMeasure :=
        hi.mono_set (Ioc_subset_Ioc le_rfl hmt)
      have hconst : (∫ s in Ioc (t m) (t (m+1)), ‖f s‖^2 ∂timeMeasure) =
          ((t (m+1) : ℝ)-t m)*‖u m (L m ω)‖^2 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ congrArg (fun z : H ↦ ‖z‖^2)
          (he m (Nat.lt_of_succ_le hm) s hs)), setIntegral_const,
          PAM.HilbertStepEnergy.timeMeasure_real_Ioc _ _ hms, smul_eq_mul]
      have hsplit : (∫ s in Ioc (t 0) (t (m+1)), ‖f s‖^2 ∂timeMeasure) =
          (∫ s in Ioc (t 0) (t m), ‖f s‖^2 ∂timeMeasure) +
            ∫ s in Ioc (t m) (t (m+1)), ‖f s‖^2 ∂timeMeasure := by
        rw [← Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le m)) hms,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hPrefix hUnit]
      rw [hsplit, hconst, ← ih hm']
      unfold GivenGridBracket.bracket
      rw [Finset.sum_range_succ, GivenGaussianGrid.variance, GivenGaussianSteps.coe_variance _ _ hms]
  exact h n le_rfl

end BCCK.GridBracketTimeIntegral
