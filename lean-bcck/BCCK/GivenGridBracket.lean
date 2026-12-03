module
public import BCCK.GivenGaussianGrid
public import BCCK.BracketMomentClosure
public import BCCK.DiscreteMomentBracket
public import BCCK.FiniteDoobLp

/-! # Uniform terminal moment bound by the actual variance bracket of an original grid -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GivenGridBracket

open GivenGaussianGrid

def constant (p : ℝ) : ℝ :=
  let C := GaussianIncrement.constant p
  if p = 2 then 2*C else
    let θ := (p-2)/p
    2*C+(2*(C*((p/(p-1))^p)^θ))^(1/(1-θ))

theorem constant_pos (p : ℝ) (hp : 2 ≤ p) : 0 < constant p := by
  have hC := GaussianIncrement.constant_pos p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  unfold constant
  split
  · exact mul_pos (by norm_num) hC
  · apply add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hC)
    exact Real.rpow_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) _) _))) _

variable {Ω H J : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  (t : ℕ → ℝ≥0) (ht : Monotone t) (u : ℕ → J → H) (L : ℕ → Ω → J)
  (hL : ∀ k, Measurable[D.filtration (t k)] (L k))

def bracket (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range n, (variance t u k (L k ω) : ℝ)

include ht in
omit mΩ [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem bracket_eq (n : ℕ) (ω : Ω) :
    bracket t u L n ω = ∑ k ∈ range n, ((t (k+1) : ℝ)-t k)*‖u k (L k ω)‖^2 := by
  apply Finset.sum_congr rfl
  intro k _
  exact GivenGaussianSteps.coe_variance _ _ (ht (Nat.le_succ k)) _

include ht hL in
/-- The same original terminal martingale obeys an order-only constant times its original bracket. -/
theorem moment_le {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (p : ℝ) (hp : 2 ≤ p) (n : ℕ) :
    (∫ ω, |process D t u L n ω|^p ∂P) ≤
      constant p * ∫ ω, (bracket t u L n ω)^(p/2) ∂P := by
  classical
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let M := process D t u L
  let F (k : ℕ) (ω : Ω) := |M k ω|
  let V (k : ℕ) (ω : Ω) := (variance t u k (L k ω) : ℝ)
  let U (ω : Ω) := (range (n+1)).sup' nonempty_range_add_one (fun k ↦ F k ω)
  let A := bracket t u L n
  let C := GaussianIncrement.constant p
  have hC : 0 ≤ C := (GaussianIncrement.constant_pos p hp).le
  have hp0 : 0 < p := by linarith
  have hp20 : 0 < p/2 := by linarith
  have hV (k : ℕ) (ω : Ω) : 0 ≤ V k ω := NNReal.coe_nonneg _
  have hVm (k : ℕ) : Measurable (V k) := by
    change Measurable ((fun j : J ↦ (variance t u k j : ℝ)) ∘ L k)
    exact (measurable_of_countable _).comp ((hL k).mono (D.filtration.le _) le_rfl)
  let B (k : ℕ) : ℝ := ∑ j : J, (variance t u k j : ℝ)
  have hB (k : ℕ) (ω : Ω) : V k ω ≤ B k :=
    Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (variance t u k j)) (Finset.mem_univ (L k ω))
  have hA (ω : Ω) : 0 ≤ A ω := Finset.sum_nonneg (fun k _ ↦ hV k ω)
  have hmA : Measurable A := Finset.measurable_sum _ (fun k _ ↦ hVm k)
  have hAp : MemLp A (ENNReal.ofReal (p/2)) P := by
    apply MemLp.of_bound hmA.aestronglyMeasurable (∑ k ∈ range n, B k)
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (hA ω)]
    exact Finset.sum_le_sum (fun k _ ↦ hB k ω)
  have hPowA : Integrable (fun ω ↦ A ω^(p/2)) P := by
    simpa only [abs_of_nonneg (hA _)] using PAM.LpMomentComparison.integrable_abs_rpow hp20 hAp
  have hRows (k : ℕ) (hk : k < n) :
      Integrable (fun ω ↦ |M k ω|^(p-2)*V k ω + V k ω^(p/2)) P := by
    have hM := memLp_process D t ht u L hL (ENNReal.ofReal p) (by simp) k
    have hLow : Integrable (fun ω ↦ |M k ω|^(p-2)) P := by
      simpa only [Real.norm_eq_abs] using integrable_norm_rpow_of_le hM.aestronglyMeasurable
        (show 0 ≤ p-2 by linarith) hp0.le (by linarith)
        (by simpa only [Real.norm_eq_abs] using PAM.LpMomentComparison.integrable_abs_rpow hp0 hM)
    have hVI : Integrable (fun ω ↦ V k ω ^ (p/2)) P := by
      have hmp : MemLp (V k) (ENNReal.ofReal (p/2)) P := by
        apply MemLp.of_bound (hVm k).aestronglyMeasurable (B k)
        exact Eventually.of_forall (fun ω ↦ by rw [Real.norm_of_nonneg (hV k ω)]; exact hB k ω)
      simpa only [abs_of_nonneg (hV k _)] using PAM.LpMomentComparison.integrable_abs_rpow hp20 hmp
    exact (hLow.mul_bdd (hVm k).aestronglyMeasurable
      (Eventually.of_forall (fun ω ↦ by rw [Real.norm_of_nonneg (hV k ω)]; exact hB k ω))).add hVI
  have hF (k : ℕ) : MemLp (F k) (ENNReal.ofReal p) P := by
    simpa only [Real.norm_eq_abs] using
      (memLp_process D t ht u L hL (ENNReal.ofReal p) (by simp) k).norm
  have hUp : MemLp U (ENNReal.ofReal p) P := FiniteDoobLp.memLp_finite_max n (fun k _ ↦ hF k)
  have hUn (ω : Ω) : 0 ≤ U ω := (abs_nonneg (M 0 ω)).trans
    (Finset.le_sup' (f := fun k ↦ F k ω) (by simp))
  have hUL (k : ℕ) (hk : k < n) (ω : Ω) : |M k ω| ≤ U ω :=
    Finset.le_sup' (f := fun k ↦ F k ω) (mem_range.mpr (Nat.lt_succ_of_lt hk))
  rcases hp.eq_or_lt with he | hp'
  · subst p
    have hA1 : Integrable A P := by simpa using hPowA
    have hInt : Integrable (fun ω ↦ U ω^(2-2 : ℝ)*A ω + A ω^(2/2 : ℝ)) P := by
      norm_num
      exact hA1.add hA1
    have h := DiscreteBracket.terminal_le 2 C le_rfl hC n M V U rfl hUL (fun k _ ↦ hV k) hRows
      (fun k _ ↦ moment_step D t ht u L hL basis k 2 le_rfl) hInt
    change _ ≤ C * (∫ ω, U ω^(2-2 : ℝ)*A ω + A ω^(2/2 : ℝ) ∂P) at h
    norm_num at h ⊢
    rw [integral_add hA1 hA1] at h
    unfold constant
    rw [ite_eq_left rfl]
    change _ ≤ (2*C) * ∫ ω, A ω ∂P
    linarith [h]
  · have hMix := BracketMomentClosure.mixed_le p hp' U A hUn hA hUp hAp
    have h := DiscreteBracket.terminal_le p C hp hC n M V U rfl hUL (fun k _ ↦ hV k) hRows
      (fun k _ ↦ moment_step D t ht u L hL basis k p hp) (hMix.1.add hPowA)
    have hM := martingale D t ht u L hL basis
    have hSub : Submartingale F (filtration D t ht) P := by
      have he : F = M ⊔ -M := by
        funext k ω
        exact abs_eq_max_neg
      rw [he]
      exact hM.submartingale.sup hM.neg.submartingale
    have hMax := FiniteDoobLp.submartingale_power_bound hSub (fun k ω ↦ abs_nonneg (M k ω))
      n (show 1 < p by linarith) (fun k _ ↦ hF k)
    have result := BracketMomentClosure.terminal_bound p C ((p/(p-1))^p) hp' hC
      (Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) _) (M n) U A hUn hA hUp hAp hMax h
    simpa only [constant, ite_eq_right (ne_of_gt hp'), C] using result

end BCCK.GivenGridBracket
