module

public import BCCK.GaussianMomentIncrement
public import PAM.LpMomentComparison
public import Mathlib.Probability.Independence.Integration

/-! # Finite past choices of genuine future Gaussian increments

A finite past selector chooses an original future Gaussian row. The future
vector is independent of the past pair, and its coordinates can be correlated.
The row estimate uses the selected variance inside the original expectation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace BCCK.IndepMomentRows

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → A} {Y : Ω → B}

/-- Fubini on the product of the genuine marginal laws, transported to the original sample space. -/
theorem integral_row_eq (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (F : A × B → ℝ) (hF : Measurable F)
    (hi : Integrable (fun ω ↦ F (X ω,Y ω)) P) :
    (∫ ω, F (X ω,Y ω) ∂P) = ∫ ω, ∫ b, F (X ω,b) ∂P.map Y ∂P := by
  have hm := hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hXY := hX.prodMk hY
  have hprod : Integrable F ((P.map X).prod (P.map Y)) := by
    rw [← hm, integrable_map_measure hF.aestronglyMeasurable hXY.aemeasurable]
    exact hi
  have hrow : AEStronglyMeasurable (fun a ↦ ∫ b, F (a,b) ∂P.map Y) (P.map X) :=
    hF.aestronglyMeasurable.integral_prod_right'
  calc
    _ = ∫ z, F z ∂P.map (fun ω ↦ (X ω,Y ω)) :=
      (integral_map hXY.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ a, ∫ b, F (a,b) ∂P.map Y ∂P.map X := by rw [hm, integral_prod _ hprod]
    _ = _ := integral_map hX.aemeasurable hrow

end BCCK.IndepMomentRows

namespace BCCK.FiniteGaussianStep
open scoped ENNReal
open BCCK.GaussianIncrement
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A finite past-selected Gaussian increment still has every moment available from its rows. -/
theorem memLp_select (L : Ω → J) (hL : Measurable L) (Y : Ω → J → ℝ)
    (v : J → ℝ≥0) (hLaw : ∀ j, HasLaw (fun ω ↦ Y ω j) (gaussianReal 0 (v j)) P)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp (fun ω ↦ Y ω (L ω)) q P := by
  classical
  have he : (fun ω ↦ Y ω (L ω)) =
      (fun ω ↦ ∑ j : J, Set.indicator (L ⁻¹' {j}) (fun ω ↦ Y ω j) ω) := by
    funext ω
    symm
    rw [Finset.sum_eq_single (L ω)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [he]
  apply memLp_finsetSum
  intro j hj
  have hm : MemLp (fun ω ↦ Y ω j) q P :=
    (hLaw j).memLp (memLp_id_gaussianReal' q hq)
  exact hm.indicator ((measurableSet_singleton j).preimage hL).nullMeasurableSet

/-- A finite-valued parameter in the past selects the exact variance, even for dependent future rows. -/
theorem integral_le (p : ℝ) (hp : 2 ≤ p) (M : Ω → ℝ) (hM : Measurable M)
    (hm : MemLp M (ENNReal.ofReal p) P) (L : Ω → J) (hL : Measurable L)
    (Y : Ω → J → ℝ) (hY : Measurable Y) (v : J → ℝ≥0)
    (hLaw : ∀ j, HasLaw (fun ω ↦ Y ω j) (gaussianReal 0 (v j)) P)
    (hind : IndepFun (fun ω ↦ (M ω,L ω)) Y P) :
    (∫ ω, |M ω + Y ω (L ω)|^p ∂P) ≤ (∫ ω, |M ω|^p ∂P) +
      constant p * ∫ ω, |M ω|^(p-2)*(v (L ω) : ℝ) + (v (L ω) : ℝ)^(p/2) ∂P := by
  classical
  have hp0 : 0 < p := by linarith
  let F : (ℝ × J) × (J → ℝ) → ℝ := fun z ↦ |z.1.1 + z.2 z.1.2|^p
  have hEval : Measurable (fun z : (ℝ × J) × (J → ℝ) ↦ z.2 z.1.2) := by
    let E (j : J) : Set ((ℝ × J) × (J → ℝ)) := {z | z.1.2 = j}
    have hE (j : J) : MeasurableSet (E j) :=
      (measurableSet_singleton j).preimage measurable_fst.snd
    rw [show (fun z : (ℝ × J) × (J → ℝ) ↦ z.2 z.1.2) =
        (fun z ↦ ∑ j : J, (E j).indicator (fun z ↦ z.2 j) z) from by
      funext z
      symm
      rw [Finset.sum_eq_single z.1.2]
      · simp [E]
      · intro j _ hj
        simp [E, Ne.symm hj]
      · simp]
    exact Finset.measurable_sum _ (fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).indicator (hE j))
  have hF : Measurable F := by
    unfold F
    exact (continuous_abs.measurable.comp (measurable_fst.fst.add hEval)).pow_const p
  have hi := PAM.LpMomentComparison.integrable_abs_rpow hp0
    (hm.add (memLp_select L hL Y v hLaw (ENNReal.ofReal p) (by simp)))
  have X : Measurable (fun ω ↦ (M ω,L ω)) := hM.prodMk hL
  rw [BCCK.IndepMomentRows.integral_row_eq X hY hind F hF hi]
  have hi_row : Integrable (fun ω ↦ ∫ y, F ((M ω,L ω),y) ∂P.map Y) P := by
    have hprod : Integrable F ((P.map (fun ω ↦ (M ω,L ω))).prod (P.map Y)) := by
      rw [← hind.map_prod_eq_prod_map_map X.aemeasurable hY.aemeasurable,
        integrable_map_measure hF.aestronglyMeasurable (X.prodMk hY).aemeasurable]
      exact hi
    exact hprod.integral_prod_left.comp_aemeasurable X.aemeasurable
  let V : Ω → ℝ := fun ω ↦ v (L ω)
  have hVm : Measurable V := by
    change Measurable ((fun j : J ↦ (v j : ℝ)) ∘ L)
    exact (measurable_of_countable _).comp hL
  let B : ℝ := ∑ j : J, (v j : ℝ)
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ ↦ NNReal.coe_nonneg _)
  have hVB (ω : Ω) : ‖V ω‖ ≤ B := by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (v j)) (Finset.mem_univ (L ω))
  have hMlo : Integrable (fun ω ↦ |M ω|^(p-2)) P := by
    by_cases he : p = 2
    · simp [he]
    · have hp2 : 0 < p-2 := by
        exact sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm he))
      exact PAM.LpMomentComparison.integrable_abs_rpow hp2
        (hm.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
  have hL1 : Integrable (fun ω ↦ |M ω|^(p-2)*V ω) P :=
    hMlo.mul_bdd hVm.aestronglyMeasurable (Filter.Eventually.of_forall hVB)
  have hL2 : Integrable (fun ω ↦ (V ω)^(p/2)) P := by
    apply (MemLp.of_bound (p := 1) (hVm.pow_const _).aestronglyMeasurable (B^(p/2)) ?_).integrable le_rfl
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
    exact Real.rpow_le_rpow (NNReal.coe_nonneg _)
      ((Real.le_norm_self (V ω)).trans (hVB ω)) (by linarith)
  have hMhi := PAM.LpMomentComparison.integrable_abs_rpow hp0 hm
  change (∫ ω, (∫ y, F ((M ω,L ω),y) ∂P.map Y) ∂P) ≤
    (∫ ω, |M ω|^p ∂P) + constant p * ∫ ω, |M ω|^(p-2)*V ω + (V ω)^(p/2) ∂P
  have hsum : Integrable (fun ω ↦ |M ω|^(p-2)*V ω + (V ω)^(p/2)) P := hL1.add hL2
  rw [← integral_const_mul, ← integral_add hMhi (hsum.const_mul (constant p))]
  apply integral_mono hi_row (hMhi.add (hsum.const_mul (constant p)))
  intro ω
  have hj : Measurable (fun y : J → ℝ ↦ y (L ω)) := measurable_pi_apply _
  have hmap : (P.map Y).map (fun y : J → ℝ ↦ y (L ω)) = gaussianReal 0 (v (L ω)) := by
    rw [Measure.map_map hj hY]
    exact (hLaw (L ω)).map_eq
  have he : (∫ y, F ((M ω,L ω),y) ∂P.map Y) =
      ∫ z : ℝ, |M ω + z|^p ∂gaussianReal 0 (v (L ω)) := by
    rw [← hmap, integral_map hj.aemeasurable (by fun_prop)]
  exact he.le.trans (GaussianIncrement.integral_le p hp (M ω) (v (L ω)))

end BCCK.FiniteGaussianStep
