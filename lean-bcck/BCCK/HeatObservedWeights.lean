module
public import BCCK.HeatWindowWeightSections
public import BCCK.RandomCovarianceEnergy

/-! # The original scalar heat increment decomposition survives all finite horizons -/
@[expose] public section
open Set
open scoped NNReal
noncomputable section
namespace BCCK.HeatObservedWeights

variable {X Ω : Type*} (p : ℝ → X → X → ℝ)

/-- A deterministic scalar weight vanishes outside its original open source time window. -/
def Supported (G : ℝ × X → ℝ) (t : ℝ) : Prop :=
  ∀ u ∉ Ioo (0 : ℝ) t, ∀ z, G (u,z) = 0

theorem terminal_supported (t : ℝ) (x : X) : Supported (AdditiveHeatConvolution.kernel p t x) t :=
  fun _ hu _ ↦ ite_eq_right hu

theorem space_supported (t : ℝ) (x y : X) :
    Supported (HeatIncrementWeights.space p t x y) t :=
  fun u hu z ↦ congrFun (HeatWindowWeightSections.space_zero p t u x y hu) z

theorem time_supported (t s : ℝ) (y : X) :
    Supported (HeatIncrementWeights.time p t s y) s :=
  fun u hu z ↦ congrFun (HeatWindowWeightSections.time_zero p t s u y hu) z

theorem short_supported (t s : ℝ) (y : X) :
    Supported (HeatIncrementWeights.short p t s y) t := by
  intro u hu z
  by_cases hm : (u,z) ∈ Ici s ×ˢ (univ : Set X)
  · simp only [HeatIncrementWeights.short,indicator_of_mem hm,AdditiveHeatConvolution.kernel,
      ite_eq_right hu]
  · exact indicator_of_notMem hm _

variable (U : (ℝ × Ω) × X → ℝ)
local notation "W" => fun g ↦ RandomCovarianceEnergy.temporalWeighted g U

/-- The white observation cutoff leaves such a raw spatial field pointwise unchanged. -/
theorem white_read (G : ℝ × X → ℝ) (T : ℝ≥0) (h : Supported G T)
    (u : ℝ≥0) (ω : Ω) (z : X) :
    (if u ≤ T then (W) G (((u : ℝ),ω),z) else 0) = (W) G (((u : ℝ),ω),z) := by
  by_cases hu : u ≤ T
  · exact ite_eq_left hu
  · have hz := h u (fun H ↦ hu (by exact_mod_cast H.2.le)) z
    simp only [ite_eq_right hu,RandomCovarianceEnergy.temporalWeighted,hz,zero_mul]

/-- The colored observation cutoff also leaves the same terminal weight pointwise unchanged. -/
theorem colored_read (G : ℝ × X → ℝ) (T : ℝ≥0) (h : Supported G T)
    (u : ℝ≥0) (ω : Ω) (z : X) :
    (if 0 < u ∧ u ≤ T then (W) G (((u : ℝ),ω),z) else 0) = (W) G (((u : ℝ),ω),z) := by
  by_cases hu : 0 < u ∧ u ≤ T
  · exact ite_eq_left hu
  · have hz := h u (fun H ↦ hu ⟨by exact_mod_cast H.1,by exact_mod_cast H.2.le⟩) z
    simp only [ite_eq_right hu,RandomCovarianceEnergy.temporalWeighted,hz,zero_mul]

/-- The actual random heat integrands obey the original scalar decomposition pointwise. -/
theorem decomposition (t s : ℝ) (x y : X) (q : (ℝ × Ω) × X) :
    (W) (AdditiveHeatConvolution.kernel p t x) q - (W) (AdditiveHeatConvolution.kernel p s y) q =
      (W) (HeatIncrementWeights.space p t x y) q +
      (W) (HeatIncrementWeights.time p t s y) q +
      (W) (HeatIncrementWeights.short p t s y) q := by
  simp only [RandomCovarianceEnergy.temporalWeighted]
  rw [← sub_mul,HeatIncrementWeights.decomposition,add_mul,add_mul]

end BCCK.HeatObservedWeights
