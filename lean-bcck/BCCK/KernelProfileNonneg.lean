module
public import BCCK.KernelProfileLaw
public import Mathlib.MeasureTheory.Function.LpOrder
/-! # Spatial nonnegativity is reflected by the genuine profile law

The arctangent L² profile is nonnegative exactly when the original scalar
section is nonnegative almost everywhere. Its nonnegative cone is closed and
Borel, so equality of original profile laws transports this property.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.KernelProfileNonneg
variable {A Ω Ξ : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (ν : Measure A) [SFinite ν]
  (f : A × Ω → ℝ) (hf : Measurable f)
  (g : A × Ξ → ℝ) (hg : Measurable g)

/-- The actual bounded injective code retains the sign of the original spatial section. -/
theorem profile_nonneg_iff (ω : Ω) :
    0 ≤ KernelProfileLaw.profile ν f hf ω ↔ 0 ≤ᵐ[ν] fun a ↦ f (a,ω) := by
  rw [← Lp.coeFn_nonneg, KernelProfileLaw.ae_finiteMeasure ν]
  have he := (KernelProfileLaw.memLp_arctan ν f hf ω).coeFn_toLp
  rw [KernelProfileLaw.ae_finiteMeasure ν] at he
  change (KernelProfileLaw.profile ν f hf ω : A → ℝ) =ᵐ[ν]
    (fun a ↦ Real.arctan (f (a,ω))) at he
  constructor
  · intro h
    filter_upwards [h, he] with a ha heq
    exact Real.arctan_nonneg.mp (by simpa only [heq, Real.partialOrder, Pi.zero_apply] using ha)
  · intro h
    filter_upwards [h, he] with a ha heq
    simpa only [heq, Real.partialOrder, Pi.zero_apply] using Real.arctan_nonneg.mpr ha

/-- A genuine Borel profile-law identity transfers spatial almost-everywhere sign. -/
theorem ae_nonneg_of_identDistrib (P : Measure Ω) (Q : Measure Ξ)
    (h : @IdentDistrib Ω Ξ (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (KernelProfileLaw.profile ν f hf) (KernelProfileLaw.profile ν g hg) P Q)
    (hn : ∀ᵐ ω ∂P, 0 ≤ᵐ[ν] fun a ↦ f (a,ω)) :
    ∀ᵐ ξ ∂Q, 0 ≤ᵐ[ν] fun a ↦ g (a,ξ) := by
  borelize (↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)))
  have hPos : ∀ᵐ ω ∂P, 0 ≤ KernelProfileLaw.profile ν f hf ω :=
    hn.mono (fun ω hω ↦ (profile_nonneg_iff ν f hf ω).mpr hω)
  have hOut := h.ae_snd (show MeasurableSet {v : Lp ℝ 2
    (KernelProfileLaw.finiteMeasure ν) | 0 ≤ v} from isClosed_Ici.measurableSet) hPos
  exact hOut.mono (fun ξ hξ ↦ (profile_nonneg_iff ν g hg ξ).mp hξ)
end BCCK.KernelProfileNonneg
