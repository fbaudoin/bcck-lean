module

public import BCCK.FiniteDirectedVolterraCausality

/-! # The finite original signed update is bounded on every smaller output interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraSlab

open FiniteDirectedVolterraCausality

variable {H Ω V : Type*} [Fintype V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (A : V → V → ℝ) (sig : V → ℝ) (dir : V → H) (hdir : ∀ i, ‖dir i‖ = 1)

local notation "Q₁" => PAM.PredictableRestriction.interval D.filtration P
local notation "J₀" => GivenTimeVolterraLinear.operator D
local notation "I" => GivenItoVolterraLinear.operator D basis
local notation "Emb" i => GivenPredictableDirection.embed D (dir i) (hdir i)

theorem noise_interval_bound (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (i : V) :
    ‖(Q₁ a b).comp (stochastic D basis sig dir hdir T i)‖ ≤
      Real.sqrt ((b:ℝ)-a) * ∑ j, |sig j| := by
  have hb : |sig i| ≤ ∑ j, |sig j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (sig j)) (Finset.mem_univ i)
  have hnonneg : 0 ≤ Real.sqrt ((b:ℝ)-a) * ∑ j, |sig j| :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun j _ ↦ abs_nonneg (sig j)))
  apply ((Q₁ a b).comp (stochastic D basis sig dir hdir T i)).opNorm_le_bound hnonneg
  intro u
  change ‖((Q₁ a b).comp (I T)) (sig i • (Emb i) u)‖ ≤ _
  calc
    _ ≤ Real.sqrt ((b:ℝ)-a) * ‖sig i • (Emb i) u‖ :=
      ((Q₁ a b).comp (I T)).le_of_opNorm_le
        (GivenVolterraIntervalBounds.ito_norm_interval D basis a b T hab hbT) _
    _ = Real.sqrt ((b:ℝ)-a) * |sig i| * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖(Emb i) u‖ = ‖u‖ from
        (Emb i).norm_map u, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
      (norm_nonneg _)

theorem update_interval_bound (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) :
    ‖(interval D a b).comp (linearUpdate D basis A sig dir hdir T)‖ ≤
      Real.sqrt ((b:ℝ)-a) * Real.sqrt T * (∑ i, ∑ j, |A i j|) +
        Real.sqrt ((b:ℝ)-a) * (∑ i, |sig i|) := by
  let J := (Q₁ a b).comp (J₀ T)
  let S := fun i ↦ (Q₁ a b).comp (stochastic D basis sig dir hdir T i)
  have hJ := GivenVolterraIntervalBounds.drift_norm_interval D a b T hab hbT
  have hS := noise_interval_bound D basis sig dir hdir a b T hab hbT
  have hcomp : (interval D a b).comp (linearUpdate D basis A sig dir hdir T) = FiniteVolterraAffine.operator A J S := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change Q₁ a b (linearUpdate D basis A sig dir hdir T x i) = _
    simp only [linearUpdate_apply, map_add, FiniteVolterraAffine.operator_apply,
      FiniteVolterraAffine.row_apply]
    rfl
  rw [hcomp]
  have h₁ : 0 ≤ Real.sqrt ((b:ℝ)-a) * Real.sqrt T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ : 0 ≤ Real.sqrt ((b:ℝ)-a) * (∑ i, |sig i|) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun j _ ↦ abs_nonneg (sig j)))
  apply (FiniteVolterraAffine.operator A J S).opNorm_le_bound
  · exact add_nonneg (mul_nonneg h₁ (Finset.sum_nonneg (fun i _ ↦
      Finset.sum_nonneg (fun j _ ↦ abs_nonneg (A i j))))) h₂
  · exact FiniteVolterraAffine.norm_apply_le A J S _ _ h₁ h₂ hJ hS

end BCCK.FiniteDirectedVolterraSlab
