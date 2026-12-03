module
public import BCCK.ColoredFlowRestartBounds
public import BCCK.ColoredBoundedRestart
public import BCCK.ColoredRawIntervalVersion
public import BCCK.InitialIntervalNoise
public import BCCK.RestartEndpointTermCongruence

/-! The original flow fields in the bounded restart class. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCanonicalRestartFields
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p
    heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p
    heat.measurable)))


local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

variable (b a B : ℝ) (hb : 0 ≤ b) (ha : b < a) (hB : a < B) (y : X)

/-- The original long-interval field, set to zero up to the restart. -/
def direct (q : (ℝ × Ω) × X) : ℝ :=
  if h : a < q.1.1 then Z b hb (⟨(q.1.1-b,(q.2,y)),sub_pos.mpr (ha.trans h)⟩,q.1.2)
  else 0

local notation "F" => direct μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y

/-- The original random profile at the restart. -/
def initial (q : X × Ω) : ℝ := Z b hb (⟨(a-b,(q.1,y)),sub_pos.mpr ha⟩,q.2)

local notation "g" => initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y

theorem measurable_initial : Measurable g :=
  (FundamentalColoredInterval.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b hb).comp (by fun_prop)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem interval_sub_past (l t : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    D.supportedSigma (Ioo l t) ≤ D.filtration t.toNNReal := by
  rw [← InitialIntervalNoise.augment_initial_eq_filtration D t.toNNReal,Real.coe_toNNReal t ht]
  exact (D.supportedSigma_mono measurableSet_Ioo measurableSet_Ioo
    (fun _ h ↦ ⟨hl.trans_lt h.1,h.2⟩)).trans (PAM.IndependenceCompletion.le_augment _)

theorem initial_past (x : X) :
    AEStronglyMeasurable[D.filtration a.toNNReal] (fun ω ↦ g (x,ω)) P := by
  obtain ⟨G,hG,he⟩ := ColoredRawIntervalVersion.exists_real_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha
  have hm : @Measurable Ω _ (D.supportedSigma (Ioo b a)) _
      (fun ω ↦ G ((x,y),ω)) := hG.comp (measurable_const.prodMk measurable_id)
  exact (hm.mono (interval_sub_past μ p heat γ D b a hb (hb.trans ha.le)) le_rfl).aestronglyMeasurable.congr (he x y)

theorem measurable_direct : Measurable F := by
  let S : Set ((ℝ × Ω) × X) := {q | a < q.1.1}
  have hf : Measurable (fun q : S ↦
      Z b hb (⟨(q.val.1.1-b,(q.val.2,y)),sub_pos.mpr (ha.trans q.property)⟩,q.val.1.2)) :=
    (FundamentalColoredInterval.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b hb).comp (by fun_prop)
  exact hf.dite measurable_const (measurableSet_lt measurable_const measurable_fst.fst)

theorem adapted_direct (t : ℝ) (x : X) :
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ F ((t,ω),x)) P := by
  by_cases ht : a < t
  · obtain ⟨G,hG,he⟩ := ColoredRawIntervalVersion.exists_real_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b t hb (ha.trans ht)
    have hm : @Measurable Ω _ (D.supportedSigma (Ioo b t)) _
        (fun ω ↦ G ((x,y),ω)) := hG.comp (measurable_const.prodMk measurable_id)
    have hle := interval_sub_past μ p heat γ D b t hb (hb.trans (ha.trans ht).le)
    apply (hm.mono hle le_rfl).aestronglyMeasurable.congr
    simpa only [direct,dite_eq_left ht] using he x y
  · simpa only [direct,dite_eq_right ht] using
      (aestronglyMeasurable_const (m := D.filtration t.toNNReal) (b := (0:ℝ)) (μ := P))

/-- The actual Bochner spatial composition with the same early profile. -/
def composed (q : (ℝ × Ω) × X) : ℝ :=
  if h : a < q.1.1 then
    ∫ z, Z a (hb.trans ha.le) (⟨(q.1.1-a,(q.2,z)),sub_pos.mpr h⟩,q.1.2) * g (z,q.1.2) ∂μ
  else 0

local notation "G" => composed μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y

theorem measurable_composed : Measurable G := by
  let S : Set ((ℝ × Ω) × X) := {q | a < q.1.1}
  have h₁ : Measurable (fun q : S × X ↦
      Z a (hb.trans ha.le) (⟨(q.1.val.1.1-a,(q.1.val.2,q.2)),sub_pos.mpr q.1.property⟩,q.1.val.1.2)) :=
    (FundamentalColoredInterval.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a (hb.trans ha.le)).comp (by fun_prop)
  have h₂ : Measurable (fun q : S × X ↦ g (q.2,q.1.val.1.2)) :=
    (measurable_initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y).comp (by fun_prop)
  exact ((h₁.mul h₂).stronglyMeasurable.integral_prod_right').measurable.dite
    measurable_const (measurableSet_lt measurable_const measurable_fst.fst)

theorem direct_ae_composed (t : ℝ) (x : X) :
    (fun ω ↦ F ((t,ω),x)) =ᵐ[P] fun ω ↦ G ((t,ω),x) := by
  by_cases ht : a < t
  · simpa only [direct,composed,initial,dite_eq_left ht] using
      (ColoredCompositionAE.interval μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a t hb ha ht x y).2
  · simp only [direct,composed,dite_eq_right ht,EventuallyEq.rfl]

/-- Exact class membership for the original long-interval field. -/
def directField : BoundedRestartField.Field (X := X) P D.filtration a B where
  value := F
  measurable_value := measurable_direct μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y
  adapted_value := adapted_direct μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y
  zero_before := fun t ht ω x ↦ dite_eq_right (not_lt_of_ge ht)
  square_memLp := by
    obtain ⟨L,hL,hm⟩ := ColoredFlowRestartBounds.second_moments μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y
    intro t ht x
    simpa only [direct,dite_eq_left ht.1] using (hm t ht x).1
  bounded_second := by
    obtain ⟨L,hL,hm⟩ := ColoredFlowRestartBounds.second_moments μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y
    exact ⟨L,hL,fun t ht x ↦ by
      simpa only [direct,dite_eq_left ht.1] using (hm t ht x).2.2.1⟩

/-- Exact class membership for the composed field, using the existing chaos identity. -/
def composedField : BoundedRestartField.Field (X := X) P D.filtration a B where
  value := G
  measurable_value := measurable_composed μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y
  adapted_value := fun t x ↦ (adapted_direct μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y t x).congr
    (direct_ae_composed μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y t x)
  zero_before := fun t ht ω x ↦ dite_eq_right (not_lt_of_ge ht)
  square_memLp := by
    obtain ⟨L,hL,hm⟩ := ColoredFlowRestartBounds.second_moments μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y
    intro t ht x
    simpa only [composed,initial,dite_eq_left ht.1] using (hm t ht x).2.1
  bounded_second := by
    obtain ⟨L,hL,hm⟩ := ColoredFlowRestartBounds.second_moments μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y
    exact ⟨L,hL,fun t ht x ↦ by
      simpa only [composed,initial,dite_eq_left ht.1] using (hm t ht x).2.2.2⟩

include basis hb ha hD hc hC hu hγ h2γr in
omit [BorelSpace X] [SecondCountableTopology X] in
/-- Every actual finite-window field has the original post-restart scalar stochastic integral. -/
theorem exists_endpoint_term (u : BoundedRestartField.Field (X := X) P D.filtration a B)
    (T : ℝ≥0) (hT : (T:ℝ) ∈ Ioc a B) (x : X) :
    ∃ e : ColoredScalarTerms.Term μ (RieszKernel.measurable γ p heat.measurable) D, e.horizon = T ∧ e.field =
      RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) u.value := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ht₀ : 0 < (T:ℝ) := (hb.trans ha.le).trans_lt hT.1
  obtain ⟨K,hK,hEnvelope⟩ := u.bounded_second
  let N := fun s : ℝ ↦ K*Real.exp (1*s)
  have hN (s : ℝ) : 0 ≤ N s := mul_nonneg hK (Real.exp_pos _).le
  have hSecond (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) (y : X) :
      (∫⁻ ω, ENNReal.ofReal (u.value ((s,ω),y)^2) ∂P) ≤ ENNReal.ofReal (N s) := by
    by_cases hsa : s ≤ a
    · simp only [u.zero_before s hsa,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero,lintegral_zero,zero_le]
    · have hsb : s ∈ Ioc a B := ⟨lt_of_not_ge hsa,hs.2.le.trans hT.2⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (u.square_memLp s hsb y).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((hEnvelope s hsb y).trans
        (le_mul_of_one_le_right hK (Real.one_le_exp (mul_nonneg zero_le_one hs.1.le))))
  let R := HeatExponentialEnergy.coefficient γ r C
  have hR : 0 ≤ R := HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC.le
  have hfin := (HeatExponentialEnergy.integral_le (2*γ-r) 1 R K T (by linarith)
    zero_lt_one hR hK ht₀).trans_lt ENNReal.ofReal_lt_top
  have hA : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ u.value ((s,ω),y)) P :=
    Eventually.of_forall fun s ↦ Eventually.of_forall (u.adapted_value s)
  have hu₀ := FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
  obtain ⟨e,heT,heW,_⟩ := TimeWeightedColoredFiniteTerm.exists_term μ p heat r C hu₀
    γ hγ h2γr hC.le D basis T x u.value u.measurable_value N hN hSecond hA hfin
  exact ⟨e,heT,heW⟩


include basis hb ha hD hc hC hu hγ h2γr in
omit [BorelSpace X] [SecondCountableTopology X] in
/-- The same actual random-profile mild relation is invariant under fixed-endpoint a.s. versions. -/
theorem solves_congr (u v : BoundedRestartField.Field (X := X) P D.filtration a B)
    (hEq : ∀ t x, (fun ω ↦ u.value ((t,ω),x)) =ᵐ[P] fun ω ↦ v.value ((t,ω),x))
    (g₀ : X × Ω → ℝ) (hm : ColoredBoundedRestart.Solves μ p heat γ D basis β a B u g₀) :
    ColoredBoundedRestart.Solves μ p heat γ D basis β a B v g₀ := by
  intro T hT x
  obtain ⟨e,heT,heW,hMild⟩ := hm T hT x
  obtain ⟨f,hfT,hfW⟩ := exists_endpoint_term μ p heat r dw c C hc hC γ hγ h2γr hD hu D basis b a B hb ha v T hT x
  have hRaw (s : ℝ≥0) (z : X) :
      (fun ω ↦ e.field (((s:ℝ),ω),z)) =ᵐ[P] fun ω ↦ f.field (((s:ℝ),ω),z) := by
    rw [heW,hfW]
    exact (hEq s z).mono fun ω h ↦ congrArg (AdditiveHeatConvolution.kernel p T x (s,z) * ·) h
  have hI := RestartEndpointTermCongruence.colored μ (RieszKernel.measurable γ p heat.measurable) D basis e f (heT.trans hfT.symm) hRaw
  refine ⟨f,hfT,hfW,?_⟩
  exact (hEq T x).symm.trans (hMild.trans (hI.mono (fun ω h ↦ congrArg (fun j ↦ BoundedRestartField.heatInitial μ p g₀ a T x ω + β*j) h)))

/-- A proof of either canonical restart equation proves the same literal equation for the other field. -/
theorem solves_iff :
    ColoredBoundedRestart.Solves μ p heat γ D basis β a B (directField μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y) (initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y) ↔
      ColoredBoundedRestart.Solves μ p heat γ D basis β a B (composedField μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a B hb ha hB y) (initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y) := by
  constructor
  · exact solves_congr μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis b a B hb ha _ _ (direct_ae_composed μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y) _
  · exact solves_congr μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis b a B hb ha _ _
      (fun t x ↦ (direct_ae_composed μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b a hb ha y t x).symm) _

end BCCK.ColoredCanonicalRestartFields
