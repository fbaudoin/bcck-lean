module
public import BCCK.SourceBallExitInterior
public import BCCK.SourceBallHunt
public import BCCK.SourceBallKilledL2
/-! # Original full-versus-killed interior averages from the actual Hunt measure identity

The SAME original laws provide the measure decomposition. Restricting it to a
measurable positive-gap collar and using the PROVED extended exit-density bound
establishes real integrability before subtraction. One structural constant is
chosen before all starts, balls, times, collars and L¹ functions. Genuine collar
support gives the full-average version. No killed density, target Hunt identity,
canonical part-form, or ambient finite-volume premise is introduced.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace BCCK.InteriorDensityBound
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
/-- A genuine density domination yields integrability and its exact L¹ bound. -/
theorem density_integral_le (D : X → ℝ≥0∞) (η : ℝ) (hη : 0 ≤ η)
    (hD : ∀ᵐ x ∂μ, D x ≤ ENNReal.ofReal η) (f : X → ℝ) (hf : Integrable f μ) :
    Integrable f (μ.withDensity D) ∧
      ‖∫ x, f x ∂μ.withDensity D‖ ≤ η * ∫ x, ‖f x‖ ∂μ := by
  have hm : μ.withDensity D ≤ ENNReal.ofReal η • μ := by
    rw [← withDensity_const]
    exact withDensity_mono hD
  have hi := hf.smul_measure (c := ENNReal.ofReal η) ENNReal.ofReal_ne_top
  refine ⟨hi.mono_measure hm,?_⟩
  calc
    _ ≤ ∫ x, ‖f x‖ ∂μ.withDensity D := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ ∂(ENNReal.ofReal η • μ) :=
      integral_mono_measure hm (ae_of_all _ fun x ↦ norm_nonneg _) hi.norm
    _ = _ := by rw [integral_smul_measure,ENNReal.toReal_ofReal hη];rfl

/-- The density need only be bounded on the actual measurable collar. -/
theorem restricted_density_integral_le (D : X → ℝ≥0∞) (K : Set X) (hK : MeasurableSet K)
    (η : ℝ) (hη : 0 ≤ η) (hD : ∀ x ∈ K, D x ≤ ENNReal.ofReal η)
    (f : X → ℝ) (hf : Integrable f μ) :
    Integrable f ((μ.restrict K).withDensity D) ∧
      ‖∫ x, f x ∂(μ.restrict K).withDensity D‖ ≤ η * ∫ x in K, ‖f x‖ ∂μ := by
  apply density_integral_le (μ.restrict K) D η hη _ f hf.restrict
  filter_upwards [ae_restrict_mem hK] with x hx
  exact hD x hx
end BCCK.InteriorDensityBound

noncomputable section
namespace BCCK.InteriorExitPairing
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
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

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- Actual source heat minus killed averages are exponentially small on separated collars. -/
theorem uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ A : Set X, MeasurableSet A → (∀ v ∈ A, δ ≤ R-dist v z) →
      dist x z < R → (t : ℝ) ≤ δ^dw → ∀ (f : X → ℝ), Integrable f μ →
        Integrable f ((HeatL2Operator.rowMeasure μ (p t) x).restrict A) ∧
        Integrable f ((BallKilledLaw.law (P x) B z R t).restrict A) ∧
        ‖(∫ v in A, f v ∂HeatL2Operator.rowMeasure μ (p t) x) -
          ∫ v in A, f v ∂BallKilledLaw.law (P x) B z R t‖ ≤
          (M*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^(1/(dw-1)))) *
            ∫ v in A, ‖f v‖ ∂μ := by
  obtain ⟨M,hM,hbound⟩ := SourceBallExitInterior.small_time_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper
  refine ⟨M,hM,?_⟩
  intro x z R t ht δ hδ A hA hgap hx htime f hf
  let D := BallExitKernel.density (P x) p B z R t
  let η := M*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^(1/(dw-1)))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have he := InteriorDensityBound.restricted_density_integral_le μ D A hA η hη
    (fun v hv ↦ hbound x z R t ht δ hδ v hx (hgap v hv) htime) f hf
  rw [← restrict_withDensity hA D] at he
  change Integrable f ((BallExitKernel.measure μ (P x) p B z R t).restrict A) ∧ _ at he
  have hAsub : A ⊆ Metric.ball z R := by
    intro v hv
    change dist v z < R
    have hh := hgap v hv
    linarith
  have hh := congrArg (fun ν : Measure X ↦ ν.restrict A)
    (SourceBallHunt.source_measure_identity P ℱ B hadapt hsmp x z R t ht (hc x) μ p hp
      (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower) hlaw
      r dw c C hdw hcv hCv hlower hupper hx)
  simp only [Measure.restrict_add,Measure.restrict_restrict_of_subset hAsub] at hh
  have hi : Integrable f ((HeatL2Operator.rowMeasure μ (p t) x).restrict A) := by
    have hb := InteriorDensityBound.density_integral_le μ (fun v ↦ ENNReal.ofReal (p t x v))
      (C*(t:ℝ)^(-r)) (by positivity)
      (ae_of_all μ fun v ↦ ENNReal.ofReal_le_ofReal
        (SourceBallKilledL2.upper p r dw c C hcv hCv hupper t ht x v)) f hf
    exact hb.1.restrict
  have hi₀ := hi
  rw [hh] at hi
  have hk := hi.left_of_add_measure
  refine ⟨hi₀,hk,?_⟩
  rw [hh,integral_add_measure hk he.1,add_sub_cancel_left]
  exact he.2

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- Genuine collar support turns the proved restricted identity into full original-law averages. -/
theorem supported_uniform_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      ∀ δ > 0, ∀ A : Set X, MeasurableSet A → (∀ v ∈ A, δ ≤ R-dist v z) →
      dist x z < R → (t : ℝ) ≤ δ^dw → ∀ (f : X → ℝ), Integrable f μ →
      (∀ v, v ∉ A → f v = 0) →
        Integrable f (HeatL2Operator.rowMeasure μ (p t) x) ∧
        Integrable f (BallKilledLaw.law (P x) B z R t) ∧
        ‖(∫ v, f v ∂HeatL2Operator.rowMeasure μ (p t) x) -
          ∫ v, f v ∂BallKilledLaw.law (P x) B z R t‖ ≤
          (M*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^(1/(dw-1)))) *
            ∫ v, ‖f v‖ ∂μ := by
  obtain ⟨M,hM,hbound⟩ := uniform_bound μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp
  refine ⟨M,hM,?_⟩
  intro x z R t ht δ hδ A hA hgap hx htime f hf hzero
  have he := hbound x z R t ht δ hδ A hA hgap hx htime f hf
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero he.1 hzero,
    IntegrableOn.integrable_of_forall_notMem_eq_zero he.2.1 hzero,?_⟩
  have heq (ν : Measure X) : ∫ v in A, f v ∂ν = ∫ v, f v ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hn : ∫ v in A, ‖f v‖ ∂μ = ∫ v, ‖f v‖ ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv ↦ by rw [hzero v hv,norm_zero])
  simpa only [heq,hn] using he.2.2
end BCCK.InteriorExitPairing
