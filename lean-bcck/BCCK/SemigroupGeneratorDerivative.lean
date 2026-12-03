module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.LinearPMap

/-! # Genuine derivatives of a strongly continuous semigroup on its generator domain

The original generator is unbounded. Only bounded individual time operators
are used. Right derivatives at zero are transported by the actual semigroup
identity; right FTC then supplies the full positive-time derivative. Global
orbit continuity is convenient for a real-time family prescribed as identity
at negative times; the semigroup identity is required only at nonnegative times.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace BCCK.SemigroupGeneratorDerivative

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (P : ℝ → H →L[ℝ] H)
  (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s + t))

include hadd
/-- A literal right derivative at zero propagates to every nonnegative original time. -/
theorem hasDerivWithinAt_time {f a : H}
    (ha : HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ P s f) (P t a) (Ici t) t := by
  have hshift := ha.scomp_of_eq t ((hasDerivWithinAt_id t (Ici t)).sub_const t)
    (fun s hs ↦ by change 0 ≤ s - t; exact sub_nonneg.mpr hs)
    (by simp only [id_eq, sub_self])
  have hd := (P t).hasFDerivAt.comp_hasDerivWithinAt t hshift
  simp only [one_smul] at hd
  apply hd.congr_of_mem
  · intro s hs
    have he := congrArg (fun T : H →L[ℝ] H ↦ T f)
      (hadd t (s - t) ht (sub_nonneg.mpr hs))
    simpa only [ContinuousLinearMap.comp_apply, add_sub_cancel, Function.comp_apply, id_eq] using he.symm
  · exact le_rfl

variable [CompleteSpace H] (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))

include hc
/-- Right FTC gives the actual vector orbit integral from its original zero-time derivative. -/
theorem integral_orbit {f a : H}
    (ha : HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, P s a) = P t f - P 0 f := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hc f).continuousOn
  · intro s hs
    exact (hasDerivWithinAt_time P hadd ha s hs.1.le).mono Ioi_subset_Ici_self
  · exact (hc a).intervalIntegrable _ _

/-- Continuous right derivatives yield the genuine full derivative at every positive time. -/
theorem hasDerivAt_time {f a : H}
    (ha : HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0)
    (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ P s f) (P t a) t := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((hc a).intervalIntegrable 0 t) (hc a).aestronglyMeasurable.stronglyMeasurableAtFilter
    (hc a).continuousAt).add_const (P 0 f)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (eq_sub_iff_add_eq.mp (integral_orbit P hadd hc ha s hs.le)).symm

end BCCK.SemigroupGeneratorDerivative
