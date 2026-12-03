module

public import BCCK.L2BoundedMultiplier
public import BCCK.HeatL2Semigroup
public import BCCK.BallSurvivalCutoff

/-! # Genuine finite original heat/collar products and reversal

A collar at both endpoints and between heat steps is retained literally. The
actual original heat operators and real collar multipliers have proved symmetric
pairings. Their composition therefore reverses with the exact increment list;
all such finite products are contractions. No killed-symmetry or energy-domain
premise and no bare ball-projection time slicing is used.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.FiniteCollarHeat
section Algebra
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (H : I → E →L[ℝ] E) (M : E →L[ℝ] E)

def alternating : List I → E →L[ℝ] E
  | [] => M
  | s :: L => M.comp ((H s).comp (alternating L))

theorem alternating_append_singleton (L : List I) (s : I) :
    alternating H M (L ++ [s]) = (alternating H M L).comp ((H s).comp M) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    ext u
    simp only [List.cons_append, alternating, ih, ContinuousLinearMap.comp_apply]

theorem inner_reverse (hH : ∀ s u v, inner ℝ (H s u) v = inner ℝ u (H s v))
    (hM : ∀ u v, inner ℝ (M u) v = inner ℝ u (M v))
    (L : List I) (u v : E) :
    inner ℝ (alternating H M L u) v = inner ℝ u (alternating H M L.reverse v) := by
  induction L generalizing u v with
  | nil => exact hM u v
  | cons s L ih =>
    simp only [alternating, ContinuousLinearMap.comp_apply, List.reverse_cons,
      alternating_append_singleton]
    rw [hM, hH, ih]

theorem norm_alternating_le (hH : ∀ s u, ‖H s u‖ ≤ ‖u‖)
    (hM : ∀ u, ‖M u‖ ≤ ‖u‖) (L : List I) (u : E) :
    ‖alternating H M L u‖ ≤ ‖u‖ := by
  induction L with
  | nil => exact hM u
  | cons s L ih => exact (hM _).trans ((hH s _).trans ih)
end Algebra
section OriginalHeat
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (z : X) (R : ℝ) (m : ℕ)

/-- Original positive-time heat operators, not a killed symmetry premise. -/
def heat (s : {s : ℝ≥0 // 0 < s}) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  HeatL2Operator.atTime μ p hp hn hmass hsym r C hu s (NNReal.coe_pos.mpr s.2)

/-- The actual continuous interior-collar multiplier. -/
def collar : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  L2BoundedMultiplier.operator μ (BallSurvivalCutoff.observable z R m)

/-- Actual original heat/collar product, with a collar at BOTH endpoints. -/
def operator (L : List {s : ℝ≥0 // 0 < s}) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  alternating (heat μ p hp hn hmass hsym r C hu) (collar μ z R m) L

omit [MetricSpace X] [BorelSpace X] in
theorem inner_heat (s : {s : ℝ≥0 // 0 < s}) (u v : Lp ℝ 2 μ) :
    inner ℝ (heat μ p hp hn hmass hsym r C hu s u) v =
      inner ℝ u (heat μ p hp hn hmass hsym r C hu s v) :=
  HeatL2Semigroup.inner_operator μ (p s)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn s (NNReal.coe_pos.mpr s.2)) (hmass s (NNReal.coe_pos.mpr s.2))
    (hsym s) (C * (s : ℝ) ^ (-r)) (hu s (NNReal.coe_pos.mpr s.2)) u v

omit [SFinite μ] in
theorem inner_collar (u v : Lp ℝ 2 μ) :
    inner ℝ (collar μ z R m u) v = inner ℝ u (collar μ z R m v) :=
  L2BoundedMultiplier.inner_comm μ (BallSurvivalCutoff.observable z R m) u v

omit [SFinite μ] in
theorem norm_collar_le (u : Lp ℝ 2 μ) : ‖collar μ z R m u‖ ≤ ‖u‖ := by
  have hb : ‖BallSurvivalCutoff.observable z R m‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro x
    change ‖BallSurvivalCutoff.value z R m x‖ ≤ 1
    rw [Real.norm_of_nonneg (BallSurvivalCutoff.nonneg z R m x)]
    exact BallSurvivalCutoff.le_one z R m x
  exact (L2BoundedMultiplier.norm_linearMap_le μ
    (BallSurvivalCutoff.observable z R m) u).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg u)).trans_eq (one_mul _))

/-- Reversal is DERIVED for every genuine finite original heat/collar product. -/
theorem inner_operator_reverse (L : List {s : ℝ≥0 // 0 < s}) (u v : Lp ℝ 2 μ) :
    inner ℝ (operator μ p hp hn hmass hsym r C hu z R m L u) v =
      inner ℝ u (operator μ p hp hn hmass hsym r C hu z R m L.reverse v) :=
  inner_reverse _ _ (inner_heat μ p hp hn hmass hsym r C hu)
    (inner_collar μ z R m) L u v

/-- All actual finite original heat/collar products are contractions. -/
theorem norm_operator_apply_le (L : List {s : ℝ≥0 // 0 < s}) (u : Lp ℝ 2 μ) :
    ‖operator μ p hp hn hmass hsym r C hu z R m L u‖ ≤ ‖u‖ := by
  apply norm_alternating_le _ _ _ (norm_collar_le μ z R m) L u
  intro s v
  exact ((heat μ p hp hn hmass hsym r C hu s).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right
      (HeatL2Operator.norm_atTime_le μ p hp hn hmass hsym r C hu s (NNReal.coe_pos.mpr s.2))
      (norm_nonneg v)).trans_eq (one_mul _))
end OriginalHeat
end BCCK.FiniteCollarHeat
