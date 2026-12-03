module
public import BCCK.SourcePicardMomentSupremum
public import BCCK.ScalarChaosProjection
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Positive-time continuity of actual chaos grades and their running supremum -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option quotPrecheck false

namespace BCCK.PicardMomentContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Fixed-coordinate almost-sure representatives preserve the exact difference moment. -/
theorem square_norm_sub (U V : Lp ℝ 2 P) (u v : Ω → ℝ)
    (hu : (U : Ω → ℝ) =ᵐ[P] u) (hv : (V : Ω → ℝ) =ᵐ[P] v) :
    ‖U-V‖^2 = ∫ ω, |u ω-v ω|^2 ∂P := by
  rw [← SourcePicardMomentSupremum.sampleSecond_eq,SourcePicardMomentSupremum.sampleSecond]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub U V,hu,hv] with ω he hu hv
  rw [he, Pi.sub_apply, hu, hv]

section PositiveTime

variable {X : Type*} [MetricSpace X]

abbrev Parameter := {s : ℝ × X // 0 < s.1}

local notation "time" => fun s : Parameter (X := X) ↦ s.val.1
local notation "space" => fun s : Parameter (X := X) ↦ s.val.2

/-- A local source second-moment increment bound gives actual (L²) continuity. -/
theorem continuous_of_increment (V : Parameter (X := X) → Lp ℝ 2 P) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ l r : ℝ, 0 < l → l ≤ r → ∃ K : ℝ,
      ∀ s t : Parameter (X := X), (time) s ∈ Icc l r → (time) t ∈ Icc l r →
        ‖V s-V t‖^2 ≤ K*(|(time) s-(time) t|^a + dist ((space) s) ((space) t)^b)) :
    Continuous V := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let l := (time) t/2
  let r := (time) t+1
  have hl : 0 < l := half_pos t.property
  have hlt : l < (time) t := half_lt_self t.property
  have hrt : (time) t < r := lt_add_one _
  have htr : (time) t ∈ Icc l r := ⟨hlt.le,hrt.le⟩
  obtain ⟨K,hK⟩ := h l r hl (hlt.trans hrt).le
  have ht : Continuous (time) := continuous_fst.comp continuous_subtype_val
  have hx : Continuous (space) := continuous_snd.comp continuous_subtype_val
  let g := fun s : Parameter (X := X) ↦ K*(|(time) s-(time) t|^a + dist ((space) s) ((space) t)^b)
  have hfa : ContinuousAt (fun s : Parameter (X := X) ↦ |(time) s-(time) t|) t :=
    (ht.continuousAt.sub continuousAt_const).abs
  have hfb : ContinuousAt (fun s : Parameter (X := X) ↦ dist ((space) s) ((space) t)) t :=
    hx.continuousAt.dist continuousAt_const
  have hga : ContinuousAt (fun s : Parameter (X := X) ↦ |(time) s-(time) t|^a) t := by
    simpa only [Function.comp_def] using
      (Real.continuousAt_rpow_const |(time) t-(time) t| a (Or.inr ha.le)).comp (f := fun s : Parameter (X := X) ↦ |(time) s-(time) t|) hfa
  have hgb : ContinuousAt (fun s : Parameter (X := X) ↦ dist ((space) s) ((space) t)^b) t := by
    simpa only [Function.comp_def] using
      (Real.continuousAt_rpow_const (dist ((space) t) ((space) t)) b (Or.inr hb.le)).comp (f := fun s : Parameter (X := X) ↦ dist ((space) s) ((space) t)) hfb
  have hg : ContinuousAt g t := continuousAt_const.mul (hga.add hgb)
  have hg0 : g t = 0 := by
    simp only [g, sub_self, abs_zero, dist_self, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', add_zero,
      mul_zero]
  have hgn : Tendsto g (𝓝 t) (𝓝 0) := by simpa only [hg0] using hg.tendsto
  have hin : ∀ᶠ s in 𝓝 t, (time) s ∈ Icc l r := by
    filter_upwards [(ht.continuousAt.tendsto.eventually (eventually_gt_nhds hlt)),
      (ht.continuousAt.tendsto.eventually (eventually_lt_nhds hrt))] with s hs₁ hs₂
    exact ⟨hs₁.le,hs₂.le⟩
  have hn : Tendsto (fun s ↦ ‖V s-V t‖^2) (𝓝 t) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun s ↦ sq_nonneg ‖V s-V t‖))
      (hin.mono (fun s hs ↦ hK s t hs htr)) hgn
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hroot : Tendsto (fun s ↦ Real.sqrt (‖V s-V t‖^2)) (𝓝 t) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hn
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hroot

end PositiveTime

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (D : IsonormalData.Data H Ω P) [P.IsComplete]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The canonical coefficient of each order is the actual scalar projection of its convergent sum. -/
theorem grade_of_sum (U : Lp ℝ 2 P) (K : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hU : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (K n)) U) (n : ℕ) :
    ScalarChaosProjection.projection D basis n U = HilbertWienerTransport.integral D basis n (K n) := by
  have hs := (ScalarChaosProjection.projection D basis n).hasSum hU
  have he (m : ℕ) : ScalarChaosProjection.projection D basis n
      (HilbertWienerTransport.integral D basis m (K m)) =
        if m = n then HilbertWienerTransport.integral D basis n (K n) else 0 := by
    by_cases h : m = n
    · subst m
      simp only [ite_true, ScalarChaosProjection.projection_grade]
    · simp only [ite_eq_right h, ScalarChaosProjection.projection_grade_ne D basis n m (Ne.symm h)]
  have hs' : HasSum (fun m ↦ if m = n then HilbertWienerTransport.integral D basis n (K n) else 0)
      (ScalarChaosProjection.projection D basis n U) := by
    change HasSum (fun m ↦ ScalarChaosProjection.projection D basis n
      (HilbertWienerTransport.integral D basis m (K m))) _ at hs
    simpa only [he] using hs
  exact hs'.unique (hasSum_ite_eq n _)

end Projection

/-- A pointwise-in-time finite bound is sufficient for lower semicontinuity of the actual real supremum. -/
theorem lowerSemicontinuous_moment {S X : Type*} [TopologicalSpace S] [Nonempty X]
    (V : S → X → Lp ℝ 2 P) (hV : ∀ x, Continuous (fun t ↦ V t x))
    (hB : ∀ t, ∃ K : ℝ, ∀ x, ‖V t x‖^2 ≤ K) :
    LowerSemicontinuous (fun t ↦ SourcePicardMomentSupremum.moment (V t)) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  have he : (fun t ↦ SourcePicardMomentSupremum.moment (V t)) ⁻¹' Ioi a =
      ⋃ x, { t : S | a < ‖V t x‖^2 } := by
    ext t
    obtain ⟨K,hK⟩ := hB t
    have hb : BddAbove (range (fun x ↦ ‖V t x‖^2)) := by
      exact ⟨K, by rintro _ ⟨x,rfl⟩; exact hK x⟩
    simp only [mem_preimage,mem_Ioi,SourcePicardMomentSupremum.moment,
      SourcePicardMomentSupremum.sampleSecond_eq, lt_ciSup_iff hb, mem_iUnion,mem_ofPred_eq]
  rw [he]
  exact isOpen_iUnion (fun x ↦ isOpen_Ioi.preimage ((hV x).norm.pow 2))

section Series

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (D : IsonormalData.Data H Ω P) [P.IsComplete]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  {X : Type*} [MetricSpace X] [Nonempty X]

/-- Continuity of the original chaos sum implies measurability of the actual real spatial supremum
of each order, at every positive time. -/
theorem lowerSemicontinuous_series (U : Parameter (X := X) → Lp ℝ 2 P)
    (hU : Continuous U)
    (K : Parameter (X := X) → (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hK : ∀ s, HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (K s n)) (U s))
    (n : ℕ)
    (hB : ∀ t : {t : ℝ // 0 < t}, ∃ B : ℝ,
      ∀ x : X, ‖HilbertWienerTransport.integral D basis n (K ⟨(t,x),t.property⟩ n)‖^2 ≤ B) :
    LowerSemicontinuous (fun t : {t : ℝ // 0 < t} ↦ SourcePicardMomentSupremum.moment
      (fun x : X ↦ HilbertWienerTransport.integral D basis n (K ⟨(t,x),t.property⟩ n))) := by
  apply lowerSemicontinuous_moment (fun (t : {t : ℝ // 0 < t}) (x : X) ↦ HilbertWienerTransport.integral D basis n
    (K ⟨(t,x),t.property⟩ n)) _ hB
  intro x
  let g : {t : ℝ // 0 < t} → Parameter (X := X) := fun t ↦ ⟨(t,x),t.property⟩
  have hg : Continuous g := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hc := (ScalarChaosProjection.projection D basis n).continuous.comp (hU.comp hg)
  have he (t : {t : ℝ // 0 < t}) := grade_of_sum D basis (U (g t)) (K (g t)) (hK (g t)) n
  exact hc.congr he

end Series

end BCCK.PicardMomentContinuity
