module
public import BCCK.HeatIncrementWeights

/-! # Literal formula and support of the three original heat increment weights -/
@[expose] public section
open Set MeasureTheory Filter
noncomputable section
namespace BCCK.HeatWindowWeightSections

variable {X : Type*} (p : ℝ → X → X → ℝ)

theorem space_section (t u : ℝ) (x y : X) (hu : u ∈ Ioo (0 : ℝ) t) :
    (fun z ↦ HeatIncrementWeights.space p t x y (u,z)) =
      (fun z ↦ p (t-u) x z - p (t-u) y z) := by
  funext z
  simp only [HeatIncrementWeights.space,AdditiveHeatConvolution.kernel,ite_eq_left hu]

theorem space_zero (t u : ℝ) (x y : X) (hu : u ∉ Ioo (0 : ℝ) t) :
    (fun z ↦ HeatIncrementWeights.space p t x y (u,z)) = 0 := by
  funext z
  simp only [HeatIncrementWeights.space,AdditiveHeatConvolution.kernel,ite_eq_right hu,sub_zero,Pi.zero_apply]

theorem time_section (t s u : ℝ) (y : X) (hst : s ≤ t) (hu : u ∈ Ioo (0 : ℝ) s) :
    (fun z ↦ HeatIncrementWeights.time p t s y (u,z)) =
      (fun z ↦ p (t-u) y z - p (s-u) y z) := by
  funext z
  have h' : u ∈ Ioo (0 : ℝ) t := ⟨hu.1,hu.2.trans_le hst⟩
  simp only [HeatIncrementWeights.time,indicator_of_mem (show
    (u,z) ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set X) from ⟨hu,mem_univ _⟩),
    AdditiveHeatConvolution.kernel,ite_eq_left hu,ite_eq_left h']

theorem time_zero (t s u : ℝ) (y : X) (hu : u ∉ Ioo (0 : ℝ) s) :
    (fun z ↦ HeatIncrementWeights.time p t s y (u,z)) = 0 := by
  funext z
  exact indicator_of_notMem (show (u,z) ∉ Ioo (0 : ℝ) s ×ˢ (univ : Set X) from
    fun h ↦ hu h.1) _

theorem short_section (t s u : ℝ) (y : X) (hs : 0 < s) (hu : u ∈ Ico s t) :
    (fun z ↦ HeatIncrementWeights.short p t s y (u,z)) = p (t-u) y := by
  funext z
  have h' : u ∈ Ioo (0 : ℝ) t := ⟨hs.trans_le hu.1,hu.2⟩
  simp only [HeatIncrementWeights.short,indicator_of_mem (show
    (u,z) ∈ Ici s ×ˢ (univ : Set X) from ⟨hu.1,mem_univ _⟩),
    AdditiveHeatConvolution.kernel,ite_eq_left h']

theorem short_zero (t s u : ℝ) (y : X) (hu : u ∉ Ico s t) :
    (fun z ↦ HeatIncrementWeights.short p t s y (u,z)) = 0 := by
  funext z
  by_cases h : s ≤ u
  · have h' : u ∉ Ioo (0 : ℝ) t := fun g ↦ hu ⟨h,g.2⟩
    simp only [HeatIncrementWeights.short,indicator_of_mem (show
      (u,z) ∈ Ici s ×ˢ (univ : Set X) from ⟨h,mem_univ _⟩),
      AdditiveHeatConvolution.kernel,ite_eq_right h',Pi.zero_apply]
  · exact indicator_of_notMem (show (u,z) ∉ Ici s ×ˢ (univ : Set X) from
      fun hg ↦ h hg.1) _

/-- The earlier short-window endpoint is a null event in the actual real observation measure. -/
theorem ae_ne_endpoint (T s : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) T), u ≠ s := by
  apply ae_restrict_of_ae
  exact ae_iff.mpr (by simp)

end BCCK.HeatWindowWeightSections
