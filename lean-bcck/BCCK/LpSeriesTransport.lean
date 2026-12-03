module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Normed.Group.InfiniteSum
/-! # An absolutely convergent higher-integrability series retains its original L² sum -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.LpSeriesTransport
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def inclusionLinear (q : ℝ≥0∞) (hq : 2 ≤ q) : Lp ℝ q P →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := ⟨f.val, Lp.antitone hq f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inclusion (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 ≤ q) : Lp ℝ q P →L[ℝ] Lp ℝ 2 P :=
  (inclusionLinear P q hq).mkContinuous 1 (by
    intro f
    rw [one_mul]
    change ‖(⟨f.val, Lp.antitone hq f.property⟩ : Lp ℝ 2 P)‖ ≤ ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne
      (eLpNorm_le_eLpNorm_of_exponent_le hq))

theorem inclusion_toLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 ≤ q) (f : Lp ℝ 2 P)
    (hf : MemLp f q P) : inclusion P q hq (hf.toLp f) = f :=
  Lp.ext hf.coeFn_toLp

theorem memLp_hasSum_of_summable (q : ℝ≥0∞) (hq : 2 ≤ q)
    (u : ℕ → Lp ℝ 2 P) (v : Lp ℝ 2 P) (hs : HasSum u v)
    (hu : ∀ n, MemLp (u n) q P)
    (hb : Summable (fun n ↦ ‖(hu n).toLp (u n)‖)) :
    letI : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
    ∃ h : MemLp v q P, HasSum (fun n ↦ (hu n).toLp (u n)) (h.toLp v) := by
  have : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  let U : ℕ → Lp ℝ q P := fun n ↦ (hu n).toLp (u n)
  have hU : Summable U := Summable.of_norm hb
  let V := ∑' n, U n
  have hi := (inclusion P q hq).hasSum hU.hasSum
  have he : inclusion P q hq V = v :=
    (hi.congr_fun (fun n ↦ (inclusion_toLp P q hq (u n) (hu n)).symm)).unique hs
  have hrep : (V : Ω → ℝ) =ᵐ[P] v := by
    change ((inclusion P q hq V : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] v
    rw [he]
  let hv := (Lp.memLp V).ae_eq hrep
  refine ⟨hv, ?_⟩
  have hv' : V = hv.toLp v := Lp.ext (hrep.trans hv.coeFn_toLp.symm)
  exact hv' ▸ hU.hasSum

end BCCK.LpSeriesTransport
