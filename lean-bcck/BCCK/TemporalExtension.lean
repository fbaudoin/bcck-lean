module
public import BCCK.TemporalNoise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Zero extension of genuine restricted-time Hilbert tests -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace BCCK.TemporalExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : Set ℝ) (hA : MeasurableSet A)

local notation "μ" => TemporalNoise.timeMeasure
include hA

omit [InnerProductSpace ℝ H] in
theorem mem_indicator (f : Lp H 2 (TemporalNoise.timeMeasure.restrict A)) : MemLp (A.indicator f) 2 μ :=
  (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr (Lp.memLp f)

def extend (f : Lp H 2 (TemporalNoise.timeMeasure.restrict A)) : TemporalNoise.Space H :=
  (mem_indicator A hA f).toLp (A.indicator f)

omit [InnerProductSpace ℝ H] in
theorem extend_ae (f : Lp H 2 (TemporalNoise.timeMeasure.restrict A)) :
    (extend A hA f : ℝ → H) =ᵐ[μ] A.indicator f :=
  (mem_indicator A hA f).coeFn_toLp

theorem extend_supported (f : Lp H 2 (TemporalNoise.timeMeasure.restrict A)) :
    extend A hA f ∈ TemporalNoise.supported A := by
  apply (TemporalNoise.mem_supported_iff A hA _).mpr
  filter_upwards [extend_ae A hA f] with t ht h
  rw [ht,indicator_of_notMem h]

def isometry : Lp H 2 (TemporalNoise.timeMeasure.restrict A) →ₗᵢ[ℝ] TemporalNoise.Space H where
  toFun := extend A hA
  map_add' f g := by
    apply Lp.ext
    refine (extend_ae A hA (f+g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add (extend A hA f) (extend A hA g)).symm
    have h := (ae_restrict_iff' hA).mp (Lp.coeFn_add f g)
    filter_upwards [h, extend_ae A hA f, extend_ae A hA g] with t ht hf hg
    rw [Pi.add_apply,hf,hg]
    by_cases ha : t ∈ A
    · simp only [indicator_of_mem ha]
      exact ht ha
    · simp only [indicator_of_notMem ha,add_zero]
  map_smul' c f := by
    apply Lp.ext
    refine (extend_ae A hA (c • f)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (extend A hA f)).symm
    have h := (ae_restrict_iff' hA).mp (Lp.coeFn_smul c f)
    filter_upwards [h, extend_ae A hA f] with t ht hf
    rw [Pi.smul_apply,hf]
    by_cases ha : t ∈ A
    · simp only [indicator_of_mem ha]
      exact ht ha
    · simp only [indicator_of_notMem ha,smul_zero]
  norm_map' f := by
    change ‖extend A hA f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extend_ae A hA f),
      eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]

end BCCK.TemporalExtension

namespace BCCK.TemporalExtension
open MeasureTheory Set

theorem lag_preserving (a : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t-a) (volume.restrict (Ioi a)) TemporalNoise.timeMeasure := by
  have h : MeasurePreserving (fun t : ℝ ↦ t+(-a)) volume volume := by
    convert (volume.measurePreserving_sub_left (-a)).comp
      (volume.measurePreserving_sub_left (0:ℝ)) using 1
    funext t
    simp only [Function.comp_apply]
    ring
  have he : (fun t : ℝ ↦ t+(-a)) ⁻¹' Ioi 0 = Ioi a := by
    ext t
    change 0 < t + -a ↔ a < t
    constructor <;> intro ht <;> linarith
  change MeasurePreserving (fun t : ℝ ↦ t+(-a)) _ (volume.restrict (Ioi 0))
  refine ⟨h.measurable,?_⟩
  rw [← he,← Measure.restrict_map h.measurable measurableSet_Ioi,h.map_eq]

theorem time_restrict_lag (a : ℝ) (ha : 0 ≤ a) :
    TemporalNoise.timeMeasure.restrict (Ioi a) = volume.restrict (Ioi a) := by
  rw [TemporalNoise.timeMeasure,Measure.restrict_restrict measurableSet_Ioi]
  exact congrArg volume.restrict (inter_eq_left.mpr (fun t ht ↦ lt_of_le_of_lt ha ht))

theorem lag_preserving_original (a : ℝ) (ha : 0 ≤ a) :
    MeasurePreserving (fun t : ℝ ↦ t-a) (TemporalNoise.timeMeasure.restrict (Ioi a))
      TemporalNoise.timeMeasure :=
  time_restrict_lag a ha ▸ lag_preserving a

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translate a positive-time Hilbert test forward and fill the elapsed segment with zero. -/
def shift (a : ℝ) (ha : 0 ≤ a) : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H :=
  (isometry (H := H) (Ioi a) measurableSet_Ioi).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ ↦ t-a)
      (lag_preserving_original a ha))

theorem shift_ae (a : ℝ) (ha : 0 ≤ a) (f : TemporalNoise.Space H) :
    (shift a ha f : ℝ → H) =ᵐ[TemporalNoise.timeMeasure]
      (Ioi a).indicator (fun t ↦ f (t-a)) := by
  let h := lag_preserving_original a ha
  let g := Lp.compMeasurePreserving (fun t : ℝ ↦ t-a) h f
  change (extend (Ioi a) measurableSet_Ioi g : ℝ → H) =ᵐ[_] _
  refine (extend_ae _ measurableSet_Ioi g).trans ?_
  have hg := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_compMeasurePreserving f h)
  filter_upwards [hg] with t ht
  by_cases hs : t ∈ Ioi a
  · simpa only [indicator_of_mem hs, Function.comp_apply] using ht hs
  · simp only [indicator_of_notMem hs]

theorem shift_supported (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Ioo 0 T)) :
    shift a ha f ∈ TemporalNoise.supported (Ioo a (a+T)) := by
  apply (TemporalNoise.mem_supported_iff _ measurableSet_Ioo _).mpr
  have hf' := (TemporalNoise.mem_supported_iff _ measurableSet_Ioo _).mp hf
  have h := (ae_restrict_iff' measurableSet_Ioi).mp
    ((lag_preserving_original a ha).quasiMeasurePreserving.ae hf')
  filter_upwards [shift_ae a ha f, h] with t ht hz ht'
  rw [ht]
  by_cases hta : t ∈ Ioi a
  · rw [indicator_of_mem hta]
    apply hz hta
    intro htT
    apply ht'
    exact ⟨hta, by linarith [htT.2]⟩
  · rw [indicator_of_notMem hta]

end BCCK.TemporalExtension
