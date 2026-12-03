module
public import BCCK.WhiteFixedSectionMoment
public import BCCK.ColoredFixedSectionMoment
public import BCCK.GivenScalarIntegral
public import BCCK.RieszSobolev
public import BCCK.SourceHeatKernelProperties

/-! # Literal fixed-time bounds on the source finite interval -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceFixedSectionMoment

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  (T : ℝ≥0) (r : ℝ) (hr : 2 ≤ r)
  (G : ℝ × X → ℝ) (hG : Measurable G) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (C : ℝ)
  (hi : ∀ s ∈ Ioc (0 : ℝ) T, ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)|^r) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) T, ∀ y,
    lpNorm (fun ω ↦ U ((s,ω),y)) (ENNReal.ofReal r) P ≤ C)

local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "W" => fun s ω y ↦ G (s,y) * U ((s,ω),y)
local notation "M" => fun s y ↦ lpNorm (fun ω ↦ U ((s,ω),y)) (ENNReal.ofReal r) P

include hr hG hU hi hb in
/-- P119 white branch. The time assumption supplies the exact sharp bounds at almost every fixed time. -/
theorem white (hfin : MemLp G 2 ((ν).prod μ)) :
    ∀ᵐ s ∂ν,
      (∀ᵐ ω ∂P, MemLp (W s ω) 2 μ) ∧
      lpNorm (fun ω ↦ (lpNorm (W s ω) 2 μ)^2) (ENNReal.ofReal (r/2)) P ≤
        (∫ y, (G (s,y))^2 * (M s y)^2 ∂μ) ∧
      (∫ y, (G (s,y))^2 * (M s y)^2 ∂μ) ≤ C^2 * (lpNorm (fun y ↦ G (s,y)) 2 μ)^2 := by
  have ht : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht, hfin.integrable_sq.prod_right_ae] with s hs hgs
  let g := fun y ↦ G (s,y)
  let u := fun q : Ω × X ↦ U ((s,q.1),q.2)
  have hgs' : Measurable g := hG.comp (measurable_const.prodMk measurable_id)
  have hu : Measurable u :=
    hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgs'.aestronglyMeasurable).2 hgs
  exact WhiteFixedSectionMoment.bounds μ P r hr u hu (hi s hs) g hgs' hg C (hb s hs)

variable (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (α : ℝ) (hα : 0 < α) (hC : 0 ≤ C)

local notation "R" => RieszKernel.kernel α p
local notation "G₂" => RieszKernel.kernel (2*α) p
local notation "hR" => RieszKernel.measurable α p heat.measurable
local notation "J" => RieszSobolev.embed μ α p heat.measurable

include hr hG hU hi hb hα hC in
/-- P119 colored branch with the actual original Riesz covariance (G_{2alpha}). -/
theorem colored (hfin : AdmissibleJointFields.energy ν μ (K := R) G < ⊤) :
    ∀ᵐ s ∂ν, ∃ hs : AdmissibleTests.Admissible μ R (fun y ↦ G (s,y)),
      let Q := fun ω ↦ ∫ y, ∫ z, W s ω y * W s ω z * (G₂ y z).toReal ∂μ ∂μ
      (∀ᵐ ω ∂P, ∃ hw : AdmissibleTests.Admissible μ R (W s ω), Q ω = ‖J ⟨W s ω,hw⟩‖^2) ∧
      lpNorm Q (ENNReal.ofReal (r/2)) P ≤
        (∫ y, ∫ z, |G (s,y) * G (s,z)| * (G₂ y z).toReal * M s y * M s z ∂μ ∂μ) ∧
      (∫ y, ∫ z, |G (s,y) * G (s,z)| * (G₂ y z).toReal * M s y * M s z ∂μ ∂μ) ≤
        C^2 * ‖J (ColoredFixedSectionMoment.absTest μ hR (fun y ↦ G (s,y)) hs)‖^2 := by
  have ht : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht, JointCovarianceEnergy.admissible_ae μ hR ν hG hfin] with s hs hs'
  refine ⟨hs', ?_⟩
  let u := fun q : Ω × X ↦ U ((s,q.1),q.2)
  have hu : Measurable u :=
    hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h := ColoredFixedSectionMoment.bounds μ hR P r hr u hu (hi s hs)
    (fun y ↦ G (s,y)) hs' C hC (hb s hs)
  have hcov := RieszConvolution.factor_covariance μ α hα p heat.measurable heat.nonneg heat.symmetric
    heat.chapman
  have hQ : ColoredFixedSectionMoment.square (K := R) μ u (fun y ↦ G (s,y)) =
      (fun ω ↦ ∫ y, ∫ z, W s ω y * W s ω z * (G₂ y z).toReal ∂μ ∂μ) := by
    funext ω
    simp only [ColoredFixedSectionMoment.square, u, hcov]
  rw [hQ] at h
  simp only [u, hcov] at h
  dsimp only
  refine ⟨?_, h.2.1, ?_⟩
  · filter_upwards [h.1] with ω hω
    obtain ⟨hw,he⟩ := hω
    exact ⟨hw, he⟩
  · exact h.2.2

end BCCK.SourceFixedSectionMoment
