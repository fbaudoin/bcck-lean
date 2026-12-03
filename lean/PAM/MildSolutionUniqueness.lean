module

public import PAM.MildFieldOperations
public import PAM.BoundedStochasticConvolution
public import PAM.FiniteDiagonalBound
public import PAM.VolterraMajorant

/-!
# Uniqueness in the actual finite-horizon mild-solution class

The conclusion identifies every deterministic-time L² section, hence the
physical scalar representatives almost surely at every fixed time and vertex.
No assertion about indistinguishability is made.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The unconditional convolution is linear under subtraction of actual scalar fields. -/
theorem convolution_sub (u v : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) :
    convolution G N (u.sub v) β t x = convolution G N u β t x -
      convolution G N v β t x := by
  unfold convolution
  simp_rw [MildSolution.Field.component_sub]
  exact (summable_component G N u β t x L hL hdiag).tsum_sub
    (summable_component G N v β t x L hL hdiag)

end PAM.BoundedStochasticConvolution

namespace PAM.MildSolution.Solution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable {G : LocallyFiniteGraph.WeightedGraph V} {N : IntrinsicSimpleIntegral.Noise Ω V μ}
variable {f : G.Bounded} {β : ℝ}

/-- The supplied actual mild sum equals the constructed unconditional convolution. -/
theorem sectionLp_sub_heatTerm_eq_convolution (S : Solution G N f β)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L)
    (t : ℝ≥0) (x : V) :
    S.field.sectionLp t x - heatTerm G N f t x =
      BoundedStochasticConvolution.convolution G N S.field β t x :=
  (S.mild t x).unique (BoundedStochasticConvolution.hasSum_component G N S.field β t x
    L hL hdiag)

/-- The difference of two actual mild solutions has the homogeneous mild identity. -/
theorem difference_eq_convolution (S R : Solution G N f β)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L)
    (t : ℝ≥0) (x : V) :
    (S.field.sub R.field).sectionLp t x =
      BoundedStochasticConvolution.convolution G N (S.field.sub R.field) β t x := by
  rw [Field.sectionLp_sub, BoundedStochasticConvolution.convolution_sub G N _ _ _ _ _
    L hL hdiag, ← S.sectionLp_sub_heatTerm_eq_convolution L hL hdiag,
    ← R.sectionLp_sub_heatTerm_eq_convolution L hL hdiag]
  abel

/-- Bounded diagonal covariance gives equality of every actual mild-solution
L² section in the existing uniform finite-horizon class. -/
theorem sectionLp_eq_of_diagonalBound_lt_top (S R : Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    S.field.sectionLp t x = R.field.sectionLp t x := by
  let L := (Covariance.diagonalBound N.covariance).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hd : ∀ y, N.covariance y y ≤ L :=
    Covariance.diag_le_toReal_diagonalBound hfin
  let u := S.field.sub R.field
  obtain ⟨M, hM, hbound⟩ := u.momentBound t
  have hzero := VolterraMajorant.eq_zero_of_majorants
    (fun s y ↦ ‖u.sectionLp s y‖ ^ 2) t M (L * β ^ 2 * Real.exp t ^ 2) hM
    (by positivity) (fun _ _ _ ↦ sq_nonneg _)
    (fun s hs y ↦ (u.norm_sectionLp_sq s y).trans_le (hbound s hs y)) ?_
  · have hz := hzero t (le_refl _) x
    rw [sq_eq_zero_iff, norm_eq_zero] at hz
    rw [Field.sectionLp_sub] at hz
    exact sub_eq_zero.mp hz
  · intro B hB hBn hD s hs y
    have hi : IntegrableOn (fun r : ℝ≥0 ↦ B r) (Ioc 0 s)
        HilbertStepEnergy.timeMeasure :=
      (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable B s).mpr
        (hB.intervalIntegrable _ _)
    have hBp : ∀ r ∈ Ioc 0 s, 0 ≤ B r := by
      intro r hr
      exact hBn r ⟨r.coe_nonneg, show (r : ℝ) ≤ t from hr.2.trans hs⟩
    calc
      _ = ‖BoundedStochasticConvolution.convolution G N u β s y‖ ^ 2 := by
        rw [S.difference_eq_convolution R L hL hd]
      _ ≤ L * β ^ 2 * Real.exp s ^ 2 * ∫ r in Ioc 0 s, B r
          ∂HilbertStepEnergy.timeMeasure :=
        BoundedStochasticConvolution.norm_convolution_sq_le G N u β s y L hL hd
          (fun r ↦ B r) hBp hi (fun r hr z ↦
            (u.norm_sectionLp_sq r z).symm.trans_le (hD r (hr.2.trans hs) z))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_Ioc hBp)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (show (s : ℝ) ≤ t from hs)) 2) (by positivity)

/-- The original predictable scalar representatives agree almost surely at
every fixed deterministic time and vertex. -/
theorem value_ae_eq_of_diagonalBound_lt_top (S R : Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    S.value t x =ᵐ[μ] R.value t x := by
  exact (S.field.sectionLp_ae_eq t x).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 μ ↦ (z : Ω → ℝ))
      (S.sectionLp_eq_of_diagonalBound_lt_top R hfin t x))).trans
        (R.field.sectionLp_ae_eq t x))

end PAM.MildSolution.Solution
