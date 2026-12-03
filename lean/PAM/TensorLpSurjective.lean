module

public import PAM.TensorLp
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Hilbert tensor–L² equivalence

The pointwise tensor realization is onto. Density of finite tensor values and
ordinary L² indicator induction prove surjectivity, without separability or a
stochastic integral hypothesis.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct ENNReal

noncomputable section

namespace PAM.TensorLp

variable {X S A : Type*} [MeasurableSpace X] (ν : Measure X)
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- Indicator multiplication is continuous linear in its vector value. -/
def indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞) : E →L[ℝ] Lp E 2 ν :=
  LinearMap.mkContinuous
    { toFun := indicatorConstLp 2 hs hfin
      map_add' := fun _ _ ↦ indicatorConstLp_add.symm
      map_smul' := fun c v ↦ by
        unfold indicatorConstLp
        rw [← MemLp.toLp_const_smul]
        congr 1
        funext x
        simp [Set.indicator_smul] }
    (ν.real s ^ (1 / (2 : ℝ≥0∞).toReal)) (fun v ↦ by
      change ‖indicatorConstLp 2 hs hfin v‖ ≤ _
      rw [mul_comm]
      exact norm_indicatorConstLp_le)

/-- The indicator map retains the literal L² indicator class. -/
theorem indicator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞) (c : E) :
    indicator ν hs hfin c = indicatorConstLp 2 hs hfin c := rfl

/-- A finite-valued tensor indicator is the realization of a literal pure tensor. -/
theorem row_indicator {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞)
    (v : S) (a : A) :
    row ν a (indicatorConstLp 2 hs hfin v) =
      indicator ν hs hfin ((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A) : Tensor (S := S) (A := A)) := by
  rw [indicator_apply]
  apply Lp.ext
  filter_upwards [row_ae_eq ν a (indicatorConstLp 2 hs hfin v),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin) (c := v),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin)
      (c := ((v ⊗ₜ[ℝ] a : S ⊗[ℝ] A) : Tensor (S := S) (A := A)))] with x hx hv hi
  rw [hx, hv, hi]
  by_cases h : x ∈ s <;> simp [h]

/-- The actual completed tensor realization has closed image. -/
theorem isClosed_range_realize : IsClosed (Set.range (realize (S := S) (A := A) ν)) :=
  (realize ν).isometry.isUniformInducing.isComplete_range.isClosed

/-- Arbitrary completed-tensor-valued indicators belong to the realization image. -/
theorem indicator_mem_range_realize {s : Set X} (hs : MeasurableSet s) (hfin : ν s ≠ ∞)
    (c : Tensor (S := S) (A := A)) :
    indicator ν hs hfin c ∈ LinearMap.range (realize (S := S) (A := A) ν).toLinearMap := by
  let R := LinearMap.range (realize (S := S) (A := A) ν).toLinearMap
  have hR : IsClosed (R : Set (Lp (Tensor (S := S) (A := A)) 2 ν)) :=
    isClosed_range_realize ν
  refine Completion.induction_on c (hR.preimage (indicator ν hs hfin).continuous) ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul v a =>
    refine ⟨((indicatorConstLp 2 hs hfin v ⊗ₜ[ℝ] a : Lp S 2 ν ⊗[ℝ] A) :
      Completion (Lp S 2 ν ⊗[ℝ] A)), ?_⟩
    rw [LinearIsometry.coe_toLinearMap, realize, LinearIsometry.fromCompletion_apply_coe]
    exact row_indicator ν hs hfin v a
  | add t u ht hu =>
    rw [Completion.coe_add, map_add]
    exact R.add_mem ht hu

/-- The constructed pointwise realization is onto the actual vector-valued L² space. -/
theorem surjective_realize : Function.Surjective (realize (S := S) (A := A) ν) := by
  let R := LinearMap.range (realize (S := S) (A := A) ν).toLinearMap
  have hR : IsClosed (R : Set (Lp (Tensor (S := S) (A := A)) 2 ν)) :=
    isClosed_range_realize ν
  intro f
  change f ∈ R
  refine Lp.induction (by norm_num) (fun g ↦ g ∈ R) ?_
    (fun _ _ _ _ _ hf hg ↦ R.add_mem hf hg) hR f
  intro c s hs hfin
  simpa only [Lp.simpleFunc.coe_indicatorConst, indicator_apply] using indicator_mem_range_realize ν hs hfin.ne c

/-- Actual isometric Hilbert tensor–L² equivalence. -/
def equivalence : Completion (Lp S 2 ν ⊗[ℝ] A) ≃ₗᵢ[ℝ]
    Lp (Tensor (S := S) (A := A)) 2 ν :=
  LinearIsometryEquiv.ofSurjective (realize ν) (surjective_realize ν)

end PAM.TensorLp
