module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Preserving norm bounds through actual Lp convergence

The convergence exponent and bounded exponent may differ. These are abstract limit lemmas;
they require bounds on the approximants and prove no Gaussian inequality on those approximants.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace PAM.LpLimitBound

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
variable {μ : Measure Ω} {q p : ℝ≥0∞} [Fact (1 ≤ q)]

/-- An eventual uniform p-bound survives actual convergence in any Lq norm. -/
theorem eLpNorm_le_of_tendsto {F : ℕ → Lp E q μ} {X : Lp E q μ} {C : ℝ≥0∞}
    (hlim : Tendsto F atTop (𝓝 X))
    (hbound : ∀ᶠ n in atTop, eLpNorm (F n) p μ ≤ C) :
    eLpNorm X p μ ≤ C :=
  eLpNorm_le_of_tendstoInMeasure hbound (tendstoInMeasure_of_tendsto_Lp hlim)
    (fun n ↦ Lp.aestronglyMeasurable (F n))

/-- A convergent sequence of bounds passes without loss of its limiting constant. -/
theorem eLpNorm_le_of_tendsto_bounds {F : ℕ → Lp E q μ} {X : Lp E q μ}
    {C : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hlim : Tendsto F atTop (𝓝 X))
    (hC : Tendsto C atTop (𝓝 c))
    (hbound : ∀ᶠ n in atTop, eLpNorm (F n) p μ ≤ C n) :
    eLpNorm X p μ ≤ c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply eLpNorm_le_of_tendsto hlim
  filter_upwards [hbound, hC.eventually (gt_mem_nhds hb)] with n hn hCn
  exact hn.trans hCn.le

/-- A finite limiting bound proves genuine membership at the new exponent. -/
theorem memLp_of_tendsto_bounds {F : ℕ → Lp E q μ} {X : Lp E q μ}
    {C : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hlim : Tendsto F atTop (𝓝 X))
    (hC : Tendsto C atTop (𝓝 c)) (hc : c < ⊤)
    (hbound : ∀ᶠ n in atTop, eLpNorm (F n) p μ ≤ C n) : MemLp X p μ :=
  (eLpNorm_le_of_tendsto_bounds hlim hC hbound).trans_lt hc

end PAM.LpLimitBound
