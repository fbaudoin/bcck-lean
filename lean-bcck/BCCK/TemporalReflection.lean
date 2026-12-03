module
public import BCCK.FundamentalTimeReversal
public import BCCK.TemporalNoise

/-! # Reflection of a deterministic interval in the original time Hilbert space -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BCCK.TemporalReflection

/-- Reflection inside the observed interval, fixing the remaining positive times. -/
def reflect (s t a : ℝ) : ℝ := if a ∈ Ioo s t then s+t-a else a

theorem reflect_measurable (s t : ℝ) : Measurable (reflect s t) :=
  Measurable.ite measurableSet_Ioo (measurable_const.sub measurable_id) measurable_id

theorem reflect_mem_iff (s t a : ℝ) : reflect s t a ∈ Ioo s t ↔ a ∈ Ioo s t := by
  by_cases ha : a ∈ Ioo s t
  · rw [reflect,ite_eq_left ha]
    exact iff_of_true ⟨by linarith [ha.2], by linarith [ha.1]⟩ ha
  · rw [reflect,ite_eq_right ha]

theorem reflect_reflect (s t a : ℝ) : reflect s t (reflect s t a) = a := by
  by_cases ha : a ∈ Ioo s t
  · have hb := (reflect_mem_iff s t a).mpr ha
    calc
      reflect s t (reflect s t a) = s+t-reflect s t a := ite_eq_left hb
      _ = a := by rw [reflect,ite_eq_left ha]; ring
  · simp only [reflect,ite_eq_right ha]

theorem preserving (s t : ℝ) (hs : 0 ≤ s) :
    MeasurePreserving (reflect s t) TemporalNoise.timeMeasure TemporalNoise.timeMeasure := by
  let μ := TemporalNoise.timeMeasure
  let I := Ioo s t
  let f : ℝ → ℝ := fun a ↦ s+t-a
  have hI : MeasurableSet I := measurableSet_Ioo
  have hf := volume.measurePreserving_sub_left (s+t)
  have hpre : f ⁻¹' I = I := by
    ext a
    change (s < s+t-a ∧ s+t-a < t) ↔ (s < a ∧ a < t)
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩
  have hm : μ.restrict I = volume.restrict I := by
    change (volume.restrict (Ioi (0:ℝ))).restrict I = _
    rw [Measure.restrict_restrict hI]
    exact congrArg volume.restrict (inter_eq_left.mpr (fun _ h ↦ lt_of_le_of_lt hs h.1))
  have hmap : Measure.map f (μ.restrict I) = μ.restrict I := by
    have hh := Measure.restrict_map (μ := volume) hf.measurable hI
    change (Measure.map f volume).restrict I = Measure.map f (volume.restrict (f ⁻¹' I)) at hh
    rw [hpre,hf.map_eq] at hh
    simpa only [hm] using hh.symm
  have h₁ : reflect s t =ᵐ[μ.restrict I] f := by
    filter_upwards [ae_restrict_mem hI] with a ha
    exact ite_eq_left ha
  have h₂ : reflect s t =ᵐ[μ.restrict Iᶜ] id := by
    filter_upwards [ae_restrict_mem hI.compl] with a ha
    exact ite_eq_right ha
  refine ⟨reflect_measurable s t,?_⟩
  change Measure.map (reflect s t) μ = μ
  calc
    _ = Measure.map (reflect s t) (μ.restrict Iᶜ + μ.restrict I) := by
      rw [Measure.restrict_compl_add_restrict hI]
    _ = Measure.map id (μ.restrict Iᶜ) + Measure.map f (μ.restrict I) := by
      rw [Measure.map_add _ _ (reflect_measurable s t),Measure.map_congr h₁,Measure.map_congr h₂]
    _ = μ := by rw [Measure.map_id,hmap,Measure.restrict_compl_add_restrict hI]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual original positive-time L² isometry implementing interval reflection. -/
def isometry (s t : ℝ) (hs : 0 ≤ s) : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H :=
  Lp.compMeasurePreservingₗᵢ ℝ (reflect s t) (preserving s t hs)

theorem isometry_ae (s t : ℝ) (hs : 0 ≤ s) (f : TemporalNoise.Space H) :
    (isometry s t hs f : ℝ → H) =ᵐ[TemporalNoise.timeMeasure] f ∘ reflect s t :=
  Lp.coeFn_compMeasurePreserving f (preserving s t hs)

theorem isometry_supported (s t : ℝ) (hs : 0 ≤ s) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Ioo s t)) :
    isometry s t hs f ∈ TemporalNoise.supported (Ioo s t) := by
  apply (TemporalNoise.mem_supported_iff _ measurableSet_Ioo _).mpr
  have hf' := (TemporalNoise.mem_supported_iff _ measurableSet_Ioo _).mp hf
  have h := (preserving s t hs).quasiMeasurePreserving.ae hf'
  filter_upwards [isometry_ae s t hs f,h] with a ha hz ha'
  rw [ha]
  exact hz (fun h ↦ ha' ((reflect_mem_iff s t a).mp h))

end BCCK.TemporalReflection
