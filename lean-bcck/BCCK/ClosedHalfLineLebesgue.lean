module
public import BCCK.NestedIntervalReflectedDensity
public import BCCK.AhlforsMeasure

/-! # The actual Lebesgue measure and ball volumes on the closed half-line -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineLebesgue

open NestedIntervalReflectedLaw
local notation "X" => HalfLine
local notation "ι" => (Subtype.val : X → ℝ)

/-- Ordinary one-dimensional Lebesgue measure on the original closed half-line. -/
def measure : Measure X := (volume : Measure ℝ).comap ι

theorem embedding : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe measurableSet_Ici

theorem measure_apply (A : Set X) : measure A = (volume : Measure ℝ) (ι '' A) :=
  embedding.comap_apply volume A

theorem measurePreserving : MeasurePreserving ι measure (volume.restrict (Ici (0:ℝ))) :=
  ⟨embedding.measurable, map_comap_subtype_coe measurableSet_Ici volume⟩

/-- Actual set integrals on the half-line are Lebesgue integrals over the image. -/
theorem integral_image (f : ℝ → ℝ) (A : Set X) (hA : MeasurableSet A) :
    (∫ x in A, f x ∂measure) = ∫ y in ι '' A, f y := by
  have hA' : MeasurableSet (ι '' A) := embedding.measurableSet_image.mpr hA
  have hs : ι '' A ⊆ Ici 0 := fun _ ⟨x,_,he⟩ ↦ he ▸ x.property
  have h := measurePreserving.setIntegral_image_emb embedding f A
  rw [Measure.restrict_restrict hA',inter_eq_self_of_subset_left hs] at h
  exact h.symm

/-- The entire actual half-line ball has between one and two radii of Lebesgue mass. -/
theorem ball_bounds (x : X) (r : ℝ) (_hr : 0 < r) :
    ENNReal.ofReal r ≤ measure (Metric.ball x r) ∧
      measure (Metric.ball x r) ≤ ENNReal.ofReal (2*r) := by
  rw [measure_apply]
  have hleft : Ioo (x:ℝ) ((x:ℝ)+r) ⊆ ι '' Metric.ball x r := by
    rintro y ⟨hxy,hyr⟩
    let z : X := ⟨y,x.property.trans hxy.le⟩
    refine ⟨z,?_,rfl⟩
    change dist y (x:ℝ) < r
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    linarith
  have hright : ι '' Metric.ball x r ⊆ Metric.ball (x:ℝ) r := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz
  have h1 : (volume : Measure ℝ) (Ioo (x:ℝ) ((x:ℝ)+r)) = ENNReal.ofReal r := by
    rw [Real.volume_Ioo]
    ring_nf
  have h2 : (volume : Measure ℝ) (Metric.ball (x:ℝ) r) = ENNReal.ofReal (2*r) := Real.volume_ball x r
  exact ⟨h1 ▸ measure_mono hleft,h2 ▸ measure_mono hright⟩

/-- The paper's Ahlfors dimension on the original half-line is exactly one. -/
theorem ahlfors (x : X) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (1*r^(1:ℝ)) ≤ measure (Metric.ball x r) ∧
      measure (Metric.ball x r) ≤ ENNReal.ofReal (2*r^(1:ℝ)) := by
  simpa only [Real.rpow_one,one_mul] using ball_bounds x r hr

instance : SigmaFinite measure :=
  AhlforsMeasure.sigmaFinite (⟨0,le_rfl⟩ : X) 1 2 (fun x r hr ↦ (ahlfors x r hr).2)

end BCCK.ClosedHalfLineLebesgue
