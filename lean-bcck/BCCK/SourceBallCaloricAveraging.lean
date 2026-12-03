module

public import BCCK.SourceBallCaloricComparison
public import BCCK.CaloricKernelAveraging

/-! # The source lower-kernel comparison applied to arbitrary caloric slices -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.SourceBallCaloricAveraging
open SourceDirichletFormContract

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

variable
  (hr : 0 ≤ r)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j) (hReg : Regular μ j)
  (hLoc : StronglyLocal μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)
  [CompleteSpace X]
  (dh cV CV : ℝ) (hcV : 0 < cV)
  (hvolL : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cV*a^dh) ≤ μ (Metric.ball x a))
  (hvolU : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
  (z : X) (rad : ℝ)

local notation "U" => Metric.ball z rad
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp z rad

local notation "K" => SourceBallHuntDensityMeasurable.kernel p P B z rad

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hsym hr hn hm hu
  hDir hReg hLoc hAssoc hcV hvolL hvolU in
/-- The literal killed density lower bound transports the original caloric
comparison to the integral over a fixed earlier spatial subset. -/
theorem lower (I : Set ℝ) (u : ℝ × X → ℝ)
    (hCal : OriginalWeakCaloricFamily.IsCaloric μ j I U u)
    (hNonneg : ∀ t ∈ I, ∀ᵐ x ∂μ.restrict U, 0 ≤ u (t,x))
    (s₀ t top : ℝ) (hs₀ : s₀ ∈ I) (hst : s₀ < t) (htt : t < top) (hI : Ioo s₀ top ⊆ I)
    (E G : Set X) (hE : MeasurableSet E) (hG : MeasurableSet G)
    (hEU : E ⊆ U) (hGU : G ⊆ U) (hEfin : μ E < ∞)
    (a : ℝ) (hmin : ∀ x ∈ G, ∀ y ∈ E, a ≤ K (t-s₀).toNNReal x y) :
    ∀ᵐ x ∂μ.restrict G, a*(∫ y in E, u (s₀,y) ∂μ) ≤ u (t,x) := by
  have hLift := hCal
  obtain ⟨v,hv,_⟩ := hLift
  have he : (j (v s₀) : X → ℝ) =ᵐ[μ.restrict E] fun y ↦ u (s₀,y) :=
    (hv s₀ hs₀).filter_mono (ae_mono (Measure.restrict_mono hEU le_rfl))
  have : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr hEfin.ne
  have hfi : IntegrableOn (fun y ↦ u (s₀,y)) E μ :=
    (((Lp.memLp (j (v s₀))).restrict E).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).congr he
  obtain ⟨hint,hcmp⟩ := SourceBallCaloricComparison.compare μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hr hn hm hu j hDir hReg hLoc hAssoc
    dh cV CV hcV hvolL hvolU z rad I u hCal hNonneg s₀ t top hs₀ hst htt hI
  let dt := (t-s₀).toNNReal
  have hdt : 0 < dt := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  filter_upwards [hcmp.filter_mono (ae_mono (Measure.restrict_mono hGU le_rfl)),
    ae_restrict_mem (μ := μ) hG] with x hx hxG
  apply le_trans _ hx
  apply CaloricKernelAveraging.lower μ Metric.isOpen_ball.measurableSet hE hEU
    (fun y ↦ u (s₀,y)) (K dt x) (κ dt x)
    (SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z rad dt hdt x)
    (SourceBallHuntDensityMeasurable.integrable_row μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z rad dt hdt x).aemeasurable
    (SourceBallHuntDensityMeasurable.nonneg μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU hr z rad dt hdt x)
    _ a _ (hNonneg s₀ hs₀) hfi (hint x)
  · intro y hy
    simp [SourceBallHuntDensityMeasurable.kernel,hy]
  · exact (ae_restrict_mem hE).mono (fun y hy ↦ hmin x hxG y hy)

end BCCK.SourceBallCaloricAveraging
