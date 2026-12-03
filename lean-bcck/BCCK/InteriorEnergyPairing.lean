module
public import BCCK.InteriorExitPairing
public import BCCK.SourceHeatKernelProperties
public import BCCK.SourceBallKilledEvolution
/-! # Actual original-versus-killed L² collar pairings

The GIVEN original source semigroup's literal kernel action and the SAME actual
killed evolution give the L² representatives. Genuine AE equality and positive
time row absolute continuity recover the supplied collar-supported function.
The proved original Hunt estimate bounds the actual quadratic pairing by its
exponentially small profile times the squared L¹ norm. No bounded point
evaluation, supplied target pairing, finite ambient volume or part-form premise.
-/

@[expose] public section
open MeasureTheory Set
open scoped InnerProductSpace
namespace BCCK.InteriorL2Pairing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
/-- A genuine uniform representative bound controls the actual L² quadratic pairing. -/
theorem bound (f : X → ℝ) (hf : MemLp f 2 μ) (hi : Integrable f μ)
    (A : Set X) (hz : ∀ x, x ∉ A → f x = 0)
    (P S : Lp ℝ 2 μ) (a b : X → ℝ)
    (ha : (P : X → ℝ) =ᵐ[μ] a) (hb : (S : X → ℝ) =ᵐ[μ] b)
    (η : ℝ) (hη : 0 ≤ η)
    (hd : ∀ x ∈ A, ‖a x-b x‖ ≤ η * ∫ y, ‖f y‖ ∂μ) :
    ‖inner ℝ (hf.toLp f) (P-S)‖ ≤ η * (∫ y, ‖f y‖ ∂μ)^2 := by
  rw [L2.inner_def]
  have he := norm_integral_le_of_norm_le
    (hi.norm.const_mul (η * ∫ y, ‖f y‖ ∂μ)) (f := fun x ↦ inner ℝ ((hf.toLp f) x) ((P-S) x))
  have hm : ∀ᵐ x ∂μ, ‖inner ℝ ((hf.toLp f) x) ((P-S) x)‖ ≤
      (η * ∫ y, ‖f y‖ ∂μ) * ‖f x‖ := by
    filter_upwards [hf.coeFn_toLp,ha,hb,Lp.coeFn_sub P S] with x hx hax hbx hsx
    rw [hx,hsx,Pi.sub_apply,hax,hbx]
    by_cases hA : x ∈ A
    · calc
        _ ≤ ‖f x‖ * ‖a x-b x‖ := norm_inner_le_norm _ _
        _ ≤ ‖f x‖ * (η * ∫ y, ‖f y‖ ∂μ) :=
          mul_le_mul_of_nonneg_left (hd x hA) (norm_nonneg _)
        _ = _ := mul_comm _ _
    · rw [hz x hA,inner_zero_left,norm_zero]
      positivity
  have h := he hm
  rw [integral_const_mul] at h
  convert h using 1; ring
end BCCK.InteriorL2Pairing

noncomputable section
namespace BCCK.InteriorEnergyPairing
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "K" => SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hsym in
/-- Structural constants precede all collars and functions in the actual source L² comparison. -/
theorem uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ A : Set X, MeasurableSet A → (∀ v ∈ A, δ ≤ R-dist v z) →
      (t : ℝ) ≤ δ^dw → ∀ (f : X → ℝ), Integrable f μ → ∀ hf : MemLp f 2 μ,
      (∀ v, v ∉ A → f v = 0) →
        ‖inner ℝ (hf.toLp f) (s.operator t (hf.toLp f)-K z R t (hf.toLp f))‖ ≤
          (M*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^(1/(dw-1)))) *
            (∫ v, ‖f v‖ ∂μ)^2 := by
  obtain ⟨M,hM,hbound⟩ := InteriorExitPairing.supported_uniform_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp
  refine ⟨M,hM,?_⟩
  intro z R t ht δ hδ A hA hgap htime f hi hf hz
  let F := hf.toLp f
  have hslice := SourceBallKilledL2.measurable_slice p hp t ht
  have hn := SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
  have hP : ((s.operator t F) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∫ v, f v ∂HeatL2Operator.rowMeasure μ (p t) x := by
    filter_upwards [s.kernel t ht F] with x hx
    rw [hx,HeatL2Operator.integral_rowMeasure μ (p t) hslice (hn t ht) f x]
    exact integral_congr_ae ((hf.coeFn_toLp).mono fun v hv ↦ by
      change p t x v * (hf.toLp f) v = _
      rw [hv])
  have hK : ((K z R t F) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∫ v, f v ∂BallKilledLaw.law (P x) B z R t := by
    filter_upwards [SourceBallKilledEvolution.evolution_ae μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R t F] with x hx
    rw [hx]
    apply integral_congr_ae
    exact (SourceBallKilledL2.row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp z R t ht x).ae_eq hf.coeFn_toLp
  apply InteriorL2Pairing.bound μ f hf hi A hz _ _ _ _ hP hK _ (by positivity)
  intro x hx
  have hxin : dist x z < R := by have hh := hgap x hx; linarith
  exact (hbound x z R t ht δ hδ A hA hgap hxin htime f hi hz).2.2
end BCCK.InteriorEnergyPairing
