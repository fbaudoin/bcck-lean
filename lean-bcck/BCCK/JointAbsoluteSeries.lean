module
public import BCCK.JointLpVersion
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Joint original-sample representatives of absolutely summable real L² series -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.JointAbsoluteSeries

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] (P : Measure Ω)
  (u : ℕ → A → Lp ℝ 2 P) (hu : ∀ n, StronglyMeasurable (u n))

def term (n : ℕ) : A × Ω → ℝ := JointLpVersion.version P (u n) (hu n)

theorem measurable_term (n : ℕ) : Measurable (term P u hu n) :=
  JointLpVersion.measurable_version P (u n) (hu n)

theorem term_ae (n : ℕ) (a : A) : (fun ω ↦ term P u hu n (a,ω)) =ᵐ[P] u n a :=
  JointLpVersion.version_ae P (u n) (hu n) a

def size (a : A × Ω) : ℝ≥0∞ := ∑' n, ‖term P u hu n a‖ₑ

theorem measurable_size : Measurable (size P u hu) :=
  Measurable.tsum fun n ↦ (measurable_term P u hu n).enorm

/-- Sum the jointly measurable coefficient versions where absolutely convergent. -/
def field (a : A × Ω) : ℝ :=
  if size P u hu a < ⊤ then ∑' n, term P u hu n a else 0

theorem measurable_field : Measurable (field P u hu) := by
  unfold field
  exact Measurable.ite (measurableSet_lt (measurable_size P u hu) measurable_const)
    (Measurable.tsum (measurable_term P u hu)) measurable_const

/-- At every fixed parameter the original scalar representatives converge absolutely almost surely. -/
theorem hasSum_term (a : A) (ha : Summable (fun n ↦ ‖u n a‖)) :
    ∀ᵐ ω ∂P,
      Summable (fun n ↦ ‖term P u hu n (a,ω)‖) ∧
      HasSum (fun n ↦ term P u hu n (a,ω)) ((∑' n, u n a : Lp ℝ 2 P) ω) := by
  have hn : (∑' n, ‖u n a‖ₑ) ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr ha
  have hp : ∀ᵐ ω ∂P, Summable (fun n ↦ ‖u n a ω‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
    simpa only [Lp.enorm_def] using hn
  filter_upwards [hp,Lp.hasSum_coeFn_tsum hn,ae_all_iff.mpr (fun n ↦ term_ae P u hu n a)]
    with ω hp hs h
  simp_rw [h]
  exact ⟨hp,hs⟩

theorem field_ae (a : A) (ha : Summable (fun n ↦ ‖u n a‖)) :
    (fun ω ↦ field P u hu (a,ω)) =ᵐ[P] (∑' n, u n a : Lp ℝ 2 P) := by
  filter_upwards [hasSum_term P u hu a ha] with ω h
  have ht : size P u hu (a,ω) < ⊤ := (tsum_enorm_ne_top_iff_summable_norm.mpr h.1).lt_top
  rw [field,ite_eq_left ht]
  exact h.2.tsum_eq

end BCCK.JointAbsoluteSeries
