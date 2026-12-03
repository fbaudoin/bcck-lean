module
public import BCCK.GivenGridIto
public import BCCK.GridBracketTimeIntegral
public import BCCK.FinitePredictableGrid
public import Mathlib.Order.Interval.Set.Union

/-! # Literal paths, time integrals and transformations of finite predictable grids -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace BCCK.GivenGridPathBracket
variable {Ω H J : Type*} [NormedAddCommGroup H] (t : ℕ → ℝ≥0) (ht : Monotone t)
  (u : ℕ → J → H) (L : ℕ → Ω → J)

include ht in
theorem field_eq_on_cell (n : ℕ) (k : Fin n) (s : ℝ≥0)
    (hs : s ∈ Ioc (t k) (t ((k : ℕ)+1))) (ω : Ω) :
    GivenGridIto.field t u L n (s,ω) = u k (L k ω) := by
  classical
  unfold GivenGridIto.field
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem hs _
  · intro j _ hj
    apply indicator_of_notMem
    intro hj'
    rcases lt_or_gt_of_ne hj with hjk | hkj
    · have hle := ht (show (j : ℕ)+1 ≤ k from hjk)
      exact (not_le_of_gt hs.1) (hj'.2.trans hle)
    · have hle := ht (show (k : ℕ)+1 ≤ j from hkj)
      exact (not_le_of_gt hj'.1) (hs.2.trans hle)
  · simp

include ht in
theorem field_eq_zero_off (n : ℕ) (s : ℝ≥0) (hs : s ∉ Ioc (t 0) (t n)) (ω : Ω) :
    GivenGridIto.field t u L n (s,ω) = 0 := by
  classical
  unfold GivenGridIto.field
  apply Finset.sum_eq_zero
  intro k _
  apply indicator_of_notMem
  intro hk
  exact hs ⟨(ht (Nat.zero_le k)).trans_lt hk.1,(hk.2.trans (ht (Nat.succ_le_of_lt k.isLt)))⟩

theorem integrable_path (n : ℕ) (ω : Ω) :
    Integrable (fun s : ℝ≥0 ↦ ‖GivenGridIto.field t u L n (s,ω)‖^2) PAM.HilbertStepEnergy.timeMeasure := by
  have hm : MemLp (fun s : ℝ≥0 ↦ GivenGridIto.field t u L n (s,ω)) 2
      PAM.HilbertStepEnergy.timeMeasure := by
    unfold GivenGridIto.field
    apply memLp_finsetSum
    intro k _
    change MemLp ((Ioc (t k) (t ((k : ℕ)+1))).indicator (fun _ ↦ u k (L k ω))) 2 _
    apply memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
    rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

include ht in
/-- The exact bracket is the original pathwise squared time norm of the literal grid. -/
theorem bracket_eq (n : ℕ) (ω : Ω) :
    GivenGridBracket.bracket t u L n ω =
      ∫ s in Ioc (t 0) (t n), ‖GivenGridIto.field t u L n (s,ω)‖^2
        ∂PAM.HilbertStepEnergy.timeMeasure := by
  apply GridBracketTimeIntegral.eq_integral t ht u L n ω _
    (integrable_path t u L n ω).integrableOn
  intro k hk s hs
  exact field_eq_on_cell t ht u L n ⟨k,hk⟩ s hs ω

variable {I : Type*} [Fintype I] (a b : I → ℝ≥0) (A : I → Set Ω) (v : I → H)

include ht in
/-- Every zero-preserving transformation of an elementary field is still a finite grid field. -/
theorem transform_eq (n : ℕ) (hsort : StrictMonoOn t (Iic n))
    (ha : ∀ i, ∃ k ≤ n, t k = a i) (hb : ∀ i, ∃ k ≤ n, t k = b i)
    (F : H → H) (hF : F 0 = 0) (q : ℝ≥0 × Ω) :
    F (FinitePredictableGrid.field a b A v q.1 q.2) =
      GivenGridIto.field t (fun _ w ↦ F (FinitePredictableGrid.direction v w))
        (FinitePredictableGrid.selector a b A t) n q := by
  classical
  by_cases hq : q.1 ∈ Ioc (t 0) (t n)
  · have h := Ioc_subset_biUnion_Ioc n t hq
    simp only [mem_iUnion, Finset.mem_range] at h
    rcases h with ⟨k,hk,hs⟩
    rw [field_eq_on_cell t ht _ _ n ⟨k,hk⟩ q.1 hs q.2,
      FinitePredictableGrid.field_eq_cell a b A v t hsort hk ha hb q.1 hs q.2]
  · rw [field_eq_zero_off t ht _ _ n q.1 hq q.2]
    show F _ = 0
    have hz : FinitePredictableGrid.field a b A v q.1 q.2 = 0 := by
      unfold FinitePredictableGrid.field
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      intro h
      obtain ⟨ka,hka,hta⟩ := ha i
      obtain ⟨kb,hkb,htb⟩ := hb i
      have h0 : t 0 ≤ a i := hta ▸ ht (Nat.zero_le ka)
      have hn : b i ≤ t n := htb ▸ ht hkb
      exact hq ⟨h0.trans_lt h.1.1,h.1.2.trans hn⟩
    rw [hz,hF]

section OriginalIto
variable [MeasurableSpace Ω] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (hL : ∀ k, Measurable[D.filtration (t k)] (L k))

local notation "I" => fun n : ℕ ↦ GivenPredictableIntegral.process D basis
  (GivenGridIto.field t u L n) (GivenGridIto.stronglyPredictable_field D basis t ht u L hL n)
  (GivenGridIto.memLp_field D basis t ht u L hL n)

/-- The original Itô integral of a literal finite grid satisfies the real bracket bound. -/
theorem moment_le (p : ℝ) (hp : 2 ≤ p) (n : ℕ) (h0 : t 0 = 0) :
    Integrable (fun ω ↦ |I n (t n) ω|^p) P ∧
      (∫ ω, |I n (t n) ω|^p ∂P) ≤ GivenGridBracket.constant p *
        ∫ ω, (∫ s in Ioc 0 (t n), ‖GivenGridIto.field t u L n (s,ω)‖^2
          ∂PAM.HilbertStepEnergy.timeMeasure)^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ha := GivenGridIto.process_ae D basis t ht u L hL n
  have hp0 : 0 < p := by linarith
  have hi := PAM.LpMomentComparison.integrable_abs_rpow hp0
    (GivenGaussianGrid.memLp_process D t ht u L hL (ENNReal.ofReal p) (by simp) n)
  have hAE : (fun ω ↦ |I n (t n) ω|^p) =ᵐ[P]
      (fun ω ↦ |GivenGaussianGrid.process D t u L n ω|^p) :=
    ha.fun_comp (fun x : ℝ ↦ |x|^p)
  refine ⟨hi.congr hAE.symm,?_⟩
  rw [integral_congr_ae hAE]
  have h := GivenGridBracket.moment_le D t ht u L hL basis p hp n
  apply h.trans_eq
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have he := bracket_eq t ht u L n ω
  rw [h0] at he
  exact congrArg (fun y : ℝ ↦ y^(p/2)) he

end OriginalIto

end BCCK.GivenGridPathBracket
