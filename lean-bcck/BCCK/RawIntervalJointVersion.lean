module
public import BCCK.CoarserKernelProfile
public import PAM.CompletionPastMeasurability

/-! Joint versions measurable in the specified raw sample sigma algebra. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.RawIntervalJointVersion

variable {A Ω : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (P : @Measure Ω mΩ) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)

include hm

theorem of_supported_classes (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hmem : ∀ a, F a ∈ @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 P) :
    ∃ g : A × Ω → ℝ, @Measurable _ _ (mA.prod m) _ g ∧
      ∀ a, (fun ω ↦ g (a,ω)) =ᵐ[P] F a := by
  let : MeasurableSpace Ω := mΩ
  exact CoarserKernelProfile.exists_joint_version P m hm F hF
      (fun a ↦ mem_lpMeas_iff_aestronglyMeasurable.mp (hmem a))

/-- Joint raw versions of classes initially given after adjoining ambient null sets. -/
theorem of_augmented_sections (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hmem : ∀ a, AEStronglyMeasurable[PAM.IndependenceCompletion.augment m P] (F a : Ω → ℝ) P) :
    ∃ g : A × Ω → ℝ, @Measurable _ _ (mA.prod m) _ g ∧
      ∀ a, (fun ω ↦ g (a,ω)) =ᵐ[P] F a := by
  let : MeasurableSpace Ω := mΩ
  exact CoarserKernelProfile.exists_joint_version P m hm F hF (fun a ↦
    (PAM.CompletionPastMeasurability.aestronglyMeasurable_augment_iff m (F a : Ω → ℝ)).mp (hmem a))

end BCCK.RawIntervalJointVersion
