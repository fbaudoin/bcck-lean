module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Genuine jointly measurable versions of strongly measurable L²-valued families

Only the actual parameter range must be separable, as follows from strong
measurability. No separability of ambient L² and no global parameter energy
measure are assumed. Fast countable approximation is used on original Ω/P.
-/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace BCCK.JointLpVersion
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] (P : Measure Ω)
  (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)

/-- An actual countable dense set of original L² classes covering the parameter range. -/
def points : ℕ → Lp ℝ 2 P := by
  let S : Set (Lp ℝ 2 P) := range F ∪ {0}
  let : SeparableSpace S :=
    (hF.isSeparable_range.union (finite_singleton 0).isSeparable).separableSpace
  let : Nonempty S := ⟨⟨0, Or.inr rfl⟩⟩
  exact fun n ↦ (denseSeq S n).val

/-- The countable original classes approximate each actual parameter value arbitrarily well. -/
theorem points_dense (a : A) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, dist (F a) (points P F hF j) < ε := by
  let S : Set (Lp ℝ 2 P) := range F ∪ {0}
  let : SeparableSpace S :=
    (hF.isSeparable_range.union (finite_singleton 0).isSeparable).separableSpace
  let : Nonempty S := ⟨⟨0, Or.inr rfl⟩⟩
  exact (denseRange_denseSeq S).exists_dist_lt (⟨F a, Or.inl (mem_range_self a)⟩ : S) hε

/-- First countable approximation within the fixed genuine geometric L² error. -/
def index (n : ℕ) (a : A) : ℕ :=
  Nat.find (points_dense P F hF a ((1 / 2 : ℝ) ^ n) (pow_pos (by norm_num) n))

/-- The original class approximation has the actual fixed geometric error at every parameter. -/
theorem dist_points_index (n : ℕ) (a : A) :
    dist (F a) (points P F hF (index P F hF n a)) < (1 / 2 : ℝ) ^ n :=
  Nat.find_spec (points_dense P F hF a ((1 / 2 : ℝ) ^ n) (pow_pos (by norm_num) n))

/-- The countable choice of nearby original L² classes is genuinely parameter measurable. -/
theorem measurable_index (n : ℕ) : Measurable (index P F hF n) := by
  exact measurable_find _ (fun j ↦ measurableSet_lt
    ((continuous_id.dist continuous_const).comp_stronglyMeasurable hF).measurable
    measurable_const)

/-- Actual scalar representative of the countable class approximation on original Ω. -/
def sample (n : ℕ) (q : A × Ω) : ℝ := points P F hF (index P F hF n q.1) q.2

/-- These original scalar representatives are jointly measurable, before taking any limit. -/
theorem measurable_sample (n : ℕ) : Measurable (sample P F hF n) := by
  have hm : Measurable (fun q : ℕ × Ω ↦ points P F hF q.1 q.2) :=
    measurable_from_prod_countable_right
      (fun j ↦ (Lp.stronglyMeasurable (points P F hF j)).measurable)
  exact hm.comp (((measurable_index P F hF n).comp measurable_fst).prodMk measurable_snd)

/-- Jointly measurable candidate, defined by the actual pointwise limit where it exists. -/
def version (q : A × Ω) : ℝ := limUnder atTop (fun n ↦ sample P F hF n q)

/-- Joint scalar measurability is proved on the original parameter/sample product. -/
theorem measurable_version : Measurable (version P F hF) := by
  have hm := StronglyMeasurable.limUnder (l := atTop)
    (fun n ↦ (measurable_sample P F hF n).stronglyMeasurable)
  exact hm.measurable

/-- The actual approximating L² classes converge to the original class at every parameter. -/
theorem tendsto_classes (a : A) :
    Tendsto (fun n ↦ points P F hF (index P F hF n a)) atTop (𝓝 (F a)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  intro n
  exact (dist_comm _ _).le.trans (dist_points_index P F hF n a).le

/-- Fixed geometric errors give a genuine summable Cauchy estimate at every parameter. -/
theorem dist_classes_lt (a : A) (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    dist (points P F hF (index P F hF n a)) (points P F hF (index P F hF m a)) <
      4 * (1 / 2 : ℝ) ^ N := by
  have ha := dist_points_index P F hF n a
  have hb := dist_points_index P F hF m a
  have ht := dist_triangle (points P F hF (index P F hF n a)) (F a)
    (points P F hF (index P F hF m a))
  rw [dist_comm _ (F a)] at ht
  have hnp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
  have hmp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm
  have hpos : 0 < (1 / 2 : ℝ) ^ N := pow_pos (by norm_num) N
  linarith

/-- The jointly measurable candidate recovers EACH original parameter class almost surely. -/
theorem version_ae (a : A) : (fun ω ↦ version P F hF (a, ω)) =ᵐ[P] F a := by
  have hB : (∑' n : ℕ, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n)) ≠ ∞ :=
    by
      have hs := (summable_geometric_of_abs_lt_one
        (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left 4
      exact hs.tsum_ofReal_ne_top
  have hc : ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun n ↦ sample P F hF n (a, ω)) atTop (𝓝 l) := by
    apply Lp.ae_tendsto_of_cauchy_eLpNorm (p := (2 : ℝ≥0∞))
      (B := fun n ↦ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n))
      (fun n ↦ Lp.aestronglyMeasurable (points P F hF (index P F hF n a)))
      (by norm_num) hB
    intro N n m hn hm
    change eLpNorm ((points P F hF (index P F hF n a) : Ω → ℝ) -
      (points P F hF (index P F hF m a) : Ω → ℝ)) 2 P < _
    rw [← Lp.edist_def, Lp.edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (dist_classes_lt P F hF a N n m hn hm)
  obtain ⟨σ, hσ, hs⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_classes P F hF a)).exists_seq_tendsto_ae
  filter_upwards [hc, hs] with ω hω hsω
  obtain ⟨l, hl⟩ := hω
  exact hl.limUnder_eq.trans (tendsto_nhds_unique (hl.comp hσ.tendsto_atTop) hsω)

/-- Each section of the joint version has its genuine original L² membership. -/
theorem memLp_version (a : A) : MemLp (fun ω ↦ version P F hF (a, ω)) 2 P :=
  (Lp.memLp (F a)).ae_eq (version_ae P F hF a).symm

/-- Every joint section represents exactly its original L² class, at every parameter. -/
theorem toLp_version (a : A) :
    (memLp_version P F hF a).toLp (fun ω ↦ version P F hF (a, ω)) = F a := by
  apply Lp.ext
  exact (memLp_version P F hF a).coeFn_toLp.trans (version_ae P F hF a)

end BCCK.JointLpVersion
