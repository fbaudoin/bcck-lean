module
public import BCCK.AdditiveHeatConvolution

/-! # The three original deterministic stochastic heat increment weights -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.HeatIncrementWeights

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- The original space increment through the same terminal time. -/
def space (t : ℝ) (x y : X) (q : ℝ × X) : ℝ :=
  AdditiveHeatConvolution.kernel p t x q - AdditiveHeatConvolution.kernel p t y q

/-- The original time increment before the earlier terminal time. -/
def time (t s : ℝ) (y : X) (q : ℝ × X) : ℝ :=
  ((Ioo (0 : ℝ) s) ×ˢ (univ : Set X)).indicator
    (fun a ↦ AdditiveHeatConvolution.kernel p t y a - AdditiveHeatConvolution.kernel p s y a) q

/-- The original short interval term, retaining the earlier endpoint until the null-time transfer. -/
def short (t s : ℝ) (y : X) (q : ℝ × X) : ℝ :=
  ((Ici s) ×ˢ (univ : Set X)).indicator (AdditiveHeatConvolution.kernel p t y) q

include hp in
/-- Literal joint measurability of the spatial difference. -/
theorem measurable_space (t : ℝ) (x y : X) : Measurable (space p t x y) :=
  (AdditiveHeatConvolution.measurable_kernel p hp t x).sub
    (AdditiveHeatConvolution.measurable_kernel p hp t y)

include hp in
/-- Literal joint measurability of the initial time difference. -/
theorem measurable_time (t s : ℝ) (y : X) : Measurable (time p t s y) :=
  ((AdditiveHeatConvolution.measurable_kernel p hp t y).sub
    (AdditiveHeatConvolution.measurable_kernel p hp s y)).indicator
      (measurableSet_Ioo.prod MeasurableSet.univ)

include hp in
/-- Literal joint measurability of the terminal short interval. -/
theorem measurable_short (t s : ℝ) (y : X) : Measurable (short p t s y) :=
  (AdditiveHeatConvolution.measurable_kernel p hp t y).indicator
    (measurableSet_Ici.prod MeasurableSet.univ)

omit [MeasurableSpace X] in
/-- At every original time and point the two heat coefficients differ by these three weights. -/
theorem decomposition (t s : ℝ) (x y : X) (q : ℝ × X) :
    AdditiveHeatConvolution.kernel p t x q - AdditiveHeatConvolution.kernel p s y q =
      space p t x y q + time p t s y q + short p t s y q := by
  rcases lt_or_ge (0 : ℝ) q.1 with hpos | hneg
  · rcases lt_or_ge q.1 s with hs | hs
    · have hin : q ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set X) := ⟨⟨hpos,hs⟩,mem_univ _⟩
      have hout : q ∉ Ici s ×ˢ (univ : Set X) := fun h ↦ not_le_of_gt hs h.1
      simp only [space,time,short,indicator_of_mem hin,indicator_of_notMem hout,add_zero]
      ring
    · have hout : q ∉ Ioo (0 : ℝ) s ×ˢ (univ : Set X) := fun h ↦ not_lt_of_ge hs h.1.2
      have hin : q ∈ Ici s ×ˢ (univ : Set X) := ⟨hs,mem_univ _⟩
      have h0 : AdditiveHeatConvolution.kernel p s y q = 0 := by
        rw [AdditiveHeatConvolution.kernel, ite_eq_right (fun h ↦ not_lt_of_ge hs h.2)]
      rw [h0]
      simp only [space,time,short,indicator_of_notMem hout,indicator_of_mem hin,add_zero]
      ring
  · have hout : q ∉ Ioo (0 : ℝ) s ×ˢ (univ : Set X) := fun h ↦ not_lt_of_ge hneg h.1.1
    have hz (a : ℝ) (z : X) : AdditiveHeatConvolution.kernel p a z q = 0 := by
      rw [AdditiveHeatConvolution.kernel, ite_eq_right (fun h ↦ not_lt_of_ge hneg h.1)]
    by_cases hm : q ∈ Ici s ×ˢ (univ : Set X)
    · simp only [space,time,short,indicator_of_notMem hout,indicator_of_mem hm,hz,sub_zero,add_zero]
    · simp only [space,time,short,indicator_of_notMem hout,indicator_of_notMem hm,hz,sub_zero,add_zero]

end BCCK.HeatIncrementWeights
