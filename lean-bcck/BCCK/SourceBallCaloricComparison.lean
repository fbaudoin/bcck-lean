module

public import BCCK.SourceAhlforsKilledPart
public import BCCK.SourceBallHuntDensityMeasurable
public import BCCK.OriginalCaloricComparison
public import BCCK.OriginalNonnegativeCaloricCurve
public import BCCK.OriginalPartPositiveTest

/-! # Comparison with the same original ball-killed heat semigroup -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceBallCaloricComparison
open LocalCaloricL2 SourceDirichletFormContract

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
local notation "S" => SourceBallKilledState.space μ z rad
local notation "J" => Submodule.subtypeL (ClosedSubmodule.toSubmodule S)
local notation "Q" => L2SetProjection.operator μ U measurableSet_ball
local notation "L" => restrictLE (Measure.restrict_le_self (μ := μ) (s := U))
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad
local notation "κ" => SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp z rad

omit [SecondCountableTopology X] [SFinite μ] [CompleteSpace X] in
private theorem restrict_projection (f : Lp ℝ 2 μ) :
    L (Q f) = L f := by
  apply Lp.ext
  have hle : μ.restrict U ≤ μ := Measure.restrict_le_self
  filter_upwards [restrictLE_ae hle (Q f),restrictLE_ae hle f,
    (L2SetProjection.operator_ae μ U measurableSet_ball f).filter_mono (ae_mono hle),
    ae_restrict_mem (μ := μ) measurableSet_ball] with x hx hy hz hU
  rw [hx,hy,hz,indicator_of_mem hU]

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hsym in
omit [CompleteSpace X] in
private theorem evolution_nonneg (t : ℝ≥0) (f : S) (hf : 0 ≤ J f) :
    0 ≤ J (T t f) := by
  apply (Lp.coeFn_nonneg _).mp
  have he := SourceBallKilledState.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z rad t f
  by_cases ht : t = 0
  · subst t
    rw [SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z rad,ContinuousLinearMap.id_apply]
    exact (Lp.coeFn_nonneg _).mpr hf
  filter_upwards [he] with x hx
  change (0 : ℝ) ≤ (T t f : Lp ℝ 2 μ) x
  rw [hx]
  apply integral_nonneg_of_ae
  have habs := SourceBallKilledL2.row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp z rad t (pos_iff_ne_zero.mpr ht) x
  exact ((Lp.coeFn_nonneg (J f)).mpr hf).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr habs)

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hsym hr hn hm hu
  hDir hReg hLoc hAssoc hcV hvolL hvolU in
/-- The actual ball-killed action gives a lower bound at every later
original time of every nonnegative weak caloric function. -/
theorem compare (I : Set ℝ) (u : ℝ × X → ℝ)
    (hCal : OriginalWeakCaloricFamily.IsCaloric μ j I U u)
    (hNonneg : ∀ t ∈ I, ∀ᵐ x ∂μ.restrict U, 0 ≤ u (t,x))
    (s₀ t top : ℝ) (hs₀ : s₀ ∈ I) (hst : s₀ < t) (htt : t < top) (hI : Ioo s₀ top ⊆ I) :
    (∀ x, Integrable (fun y ↦ u (s₀,y)) (κ (t-s₀).toNNReal x)) ∧
      ∀ᵐ x ∂μ.restrict U, (∫ y, u (s₀,y) ∂κ (t-s₀).toNNReal x) ≤ u (t,x) := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hvolL hvolU
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hvolL
  obtain ⟨v,a,hGlobal,hv,hCal'⟩ := OriginalNonnegativeCaloricCurve.lift μ p hp hn hm hsym r C hu s
    j hDir hReg hLoc hAssoc U Metric.isOpen_ball I u hCal hNonneg
  have hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f} := by
    apply hReg.form_dense.mono
    intro w hw
    obtain ⟨f,hrep,hf,_⟩ := hw
    exact ⟨f,hf,hrep⟩
  have hUniform (ψ : X → ℝ) (hψ : Continuous ψ) (hK : HasCompactSupport ψ) (ε : ℝ)
      (hε : 0 < ε) : ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε := by
    obtain ⟨w,f,hrep,hf,hK',hbound⟩ := hReg.uniform_dense ψ hψ hK ε hε
    exact ⟨w,f,hf,hK',hrep,fun x ↦ (hbound x).le⟩
  have hEq := OriginalCaloricPartTests.tests_eq μ p hp hn hm hsym r C hu s j hDir hReg hAssoc z rad
  have hGraph (f b : S) (hd : SemigroupGeneratorGraph.HasRightDerivative T f b) :
      ∃ w ∈ OriginalWeakCaloricFamily.tests μ j U, j w = J f ∧
        ∀ h ∈ OriginalWeakCaloricFamily.tests μ j U,
          ClosedFormAssociation.energy j w h = -inner ℝ (L (J b)) (L (j h)) := by
    obtain ⟨w,hw,he⟩ := (SourceAhlforsKilledPart.original_rightDerivative_iff μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s j hDir.injective hAssoc
      hD hUniform dh CV hvolU z rad cV hcV hvolL f b).mpr hd
    have hwMem : (w : V) ∈ OriginalWeakCaloricFamily.tests μ j U := by
      rw [hEq]
      exact w.property
    refine ⟨(w : V),hwMem,hw,?_⟩
    intro h hh
    rw [OriginalWeakCaloricFamily.inner_local_global_tests μ j (J b) hh]
    rw [hEq] at hh
    exact he ⟨h,hh⟩
  have hTest (v k : V) (hk : k ∈ OriginalWeakCaloricFamily.tests μ j U)
      (hkpos : 0 ≤ j k) (hvk : j v ≤ j k) :
      ∃ w ∈ OriginalWeakCaloricFamily.tests μ j U, j w = Lp.posPart (j v) ∧
        0 ≤ ClosedFormAssociation.energy j v w :=
    OriginalPartPositiveTest.exists_test μ p hp hn hm hsym r C hu s j hDir hReg hAssoc z rad v k hk
      ((Lp.coeFn_nonneg _).mpr hkpos) ((Lp.coeFn_le _ _).mpr hvk)
  let f : S := ⟨Q (j (v s₀)),⟨j (v s₀),rfl⟩⟩
  have hf : 0 ≤ J f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [L2SetProjection.operator_ae μ U measurableSet_ball (j (v s₀)),
      (Lp.coeFn_nonneg _).mpr (hGlobal s₀)] with y he hy
    change 0 ≤ Q (j (v s₀)) y
    rw [he]
    by_cases h : y ∈ U
    · rw [indicator_of_mem h]
      simpa only [Pi.zero_apply] using hy
    · rw [indicator_of_notMem h]
  have hfEq : L (J f) = L (j (v s₀)) := restrict_projection μ z rad (j (v s₀))
  have hcmp := OriginalCaloricComparison.compare μ j T J
    (SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad)
    (SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad)
    (SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad)
    (SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad)
    (evolution_nonneg μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z rad)
    U hGraph hTest v a I hCal' (fun q _ ↦ hGlobal q) s₀ t top hs₀ hst htt hI f hf hfEq
  let dt := (t-s₀).toNNReal
  have hdt : 0 < dt := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  have hμ : μ.restrict U ≤ μ := Measure.restrict_le_self
  have hKA := SourceBallKilledState.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z rad dt f
  have hfRep : (J f : X → ℝ) =ᵐ[μ.restrict U] fun y ↦ u (s₀,y) :=
    (restrictLE_ae hμ (J f)).symm.trans (by rw [hfEq]; exact (restrictLE_ae hμ _).trans (hv s₀ hs₀))
  have hfTransport (x : X) : (J f : X → ℝ) =ᵐ[κ dt x] fun y ↦ u (s₀,y) := by
    have hdens := SourceBallHuntDensityMeasurable.density μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
      hr z rad dt hdt x
    rw [hdens]
    -- The density vanishes outside the ball, so the restricted null set is preserved.
    have hkmeas := (SourceBallHuntDensityMeasurable.integrable_row μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp dh cV CV hcV hvolL hvolU
      hr z rad dt hdt x).aemeasurable.ennreal_ofReal
    apply (ae_withDensity_iff' hkmeas).2
    have he := (ae_restrict_iff' (μ := μ) measurableSet_ball).mp hfRep
    filter_upwards [he] with y hy hyK
    apply hy
    by_contra hnot
    apply hyK
    simp [SourceBallHuntDensityMeasurable.kernel,hnot]
  refine ⟨?_,?_⟩
  · intro x
    exact (SourceBallKilledL2.integrable_row μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp z rad dt hdt (J f) x).congr (hfTransport x)
  · filter_upwards [(Lp.coeFn_le _ _).mpr hcmp,restrictLE_ae hμ (J (T dt f)),
    restrictLE_ae hμ (j (v t)),(hKA.filter_mono (ae_mono hμ)),hv t (hI ⟨hst,htt⟩)]
      with x hle hx hy hk hvx
    change L (J (T dt f)) x ≤ L (j (v t)) x at hle
    change J (T dt f) x = (∫ y, J f y ∂κ dt x) at hk
    rw [hx,hy,hk,hvx,integral_congr_ae (hfTransport x)] at hle
    exact hle

end BCCK.SourceBallCaloricComparison
