module
public import BCCK.JointLpVersion
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.Prod
/-! # Genuine strong measurability of all original scalar L² sections

Joint scalar measurability and proved L² membership of EVERY section give a
strongly measurable L²-valued family on a separable original measure space.
Distances to original classes are measurable by actual norm integrals; genuine
countable dense approximations converge at EVERY parameter. No measure on the
parameter space or assumed section-map measurability is required.
-/

@[expose] public section
open MeasureTheory Filter TopologicalSpace Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.JointL2Sections
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] [IsSeparable μ]
  (f : A × X → ℝ) (hf : Measurable f)
  (hLp : ∀ a, MemLp (fun x ↦ f (a, x)) 2 μ)
/-- The actual original L² class of each genuinely square-integrable scalar section. -/
def field (a : A) : Lp ℝ 2 μ := (hLp a).toLp (fun x ↦ f (a, x))

include hf in
omit [IsSeparable μ] in
/-- Genuine original norm integrals make distance to every fixed original class measurable. -/
theorem measurable_dist (g : Lp ℝ 2 μ) :
    Measurable (fun a ↦ dist (field μ f hLp a) g) := by
  let d : A × X → ℝ := fun q ↦ f q - g q.2
  have hd : Measurable d := hf.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hm : Measurable (fun a ↦
      ((∫⁻ x, ‖d (a,x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal) :=
    ((hd.enorm.pow_const (2 : ℝ)).lintegral_prod_right'.pow_const (1 / (2 : ℝ))).ennreal_toReal
  convert hm using 1
  funext a
  rw [Lp.dist_def]
  have he : (fun x ↦ field μ f hLp a x - g x) =ᵐ[μ] (fun x ↦ d (a,x)) :=
    ((hLp a).coeFn_toLp).sub EventuallyEq.rfl
  change (eLpNorm (fun x ↦ field μ f hLp a x - g x) 2 μ).toReal = _
  rw [eLpNorm_congr_ae he]
  have ha : AEStronglyMeasurable (fun x ↦ d (a, x)) μ :=
    (hd.comp measurable_prodMk_left).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ha]
  norm_num

include hf in
/-- Every original section gives a strongly measurable class map, at all parameters. -/
theorem stronglyMeasurable_section : StronglyMeasurable (field μ f hLp) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let g : ℕ → Lp ℝ 2 μ := denseSeq (Lp ℝ 2 μ)
  have hd : DenseRange g := denseRange_denseSeq _
  have hex (n : ℕ) (a : A) : ∃ j, dist (field μ f hLp a) (g j) < (1 / 2 : ℝ) ^ n :=
    hd.exists_dist_lt _ (pow_pos (by norm_num) _)
  let i : ℕ → A → ℕ := fun n a ↦ Nat.find (hex n a)
  have hi (n : ℕ) : Measurable (i n) :=
    measurable_find _ (fun j ↦ measurableSet_lt (measurable_dist μ f hf hLp (g j)) measurable_const)
  apply stronglyMeasurable_of_tendsto (f := fun n a ↦ g (i n a)) atTop
  · intro n
    exact ((measurable_of_countable g).comp (hi n)).stronglyMeasurable
  · apply tendsto_pi_nhds.mpr
    intro a
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_comm _ _).trans_le (Nat.find_spec (hex n a)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
end BCCK.JointL2Sections
