module
public import BCCK.WhiteHeatKernelDilation
public import BCCK.IsonormalCommonLaw
public import BCCK.WhiteChaosJointField
public import BCCK.WienerIsometryTransport

/-! # Exact dilation of the original white heat-chaos solution -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace BCCK.WhiteSolutionDilation
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (hr : r < 1) (hC : 0 ≤ C)
  (β : ℝ) (f : X → ℝ) (hf : Measurable f) (hfBound : MemLp f ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "E" => SpacetimeNoiseDilation.isometry a ha (RieszNoiseDilation.whiteSpatial μ S b hb hm)
local notation "D'" => IsonormalTimeTransport.data D E
local notation "B" => Real.sqrt (a*b)*(β*b⁻¹)
local notation "G" => (f ∘ S)
local notation "hg" => (hf.comp S.measurable)
local notation "hgBound" => (WhiteHeatKernelDilation.memLp_profile μ S b hb hm f hfBound)
local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC
local notation "U" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
local notation "H" => WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC

include ha hscale

set_option maxHeartbeats 850000 in
/-- In the original probability L², each chaos term at dilated coordinates equals
the effective-coupling term driven by the transported original white noise. -/
theorem term (t : ℝ) (ht : 0 < t) (x : X) (n : ℕ) :
    HilbertWienerTransport.integral D basis n (K β f hf hfBound (a*t) (mul_pos ha ht) (S x) n) =
    HilbertWienerTransport.integral D' basis n (K B G hg hgBound t ht x n) := by
  cases n with
  | zero =>
    apply Lp.ext
    change (HilbertWienerTransport.integral D basis 0
      (PAM.OrderedWienerFull.scalarKernel _ (HeatInitialProfile.value μ p f (a*t) (S x)))) =ᵐ[P]
      (HilbertWienerTransport.integral D' basis 0
        (PAM.OrderedWienerFull.scalarKernel _ (HeatInitialProfile.value μ p G t x)))
    rw [HeatChainDilation.initial μ S a b ha hb hm p hscale f t ht x]
    exact (HilbertWienerTransport.integral_zero_ae D basis _).trans
      (HilbertWienerTransport.integral_zero_ae D' basis _).symm
  | succ n =>
    let k := K B G hg hgBound t ht x (n+1)
    have h : HilbertTensorTransport.symmetricMap E (n+1) k =
        K β f hf hfBound (a*t) (mul_pos ha ht) (S x) (n+1) :=
      WhiteHeatKernelDilation.tensor μ S a b ha hb hm p hscale f hp hn hmass hsym hCK
        r C hu hr hC hf hfBound β n t ht x
    exact (congrArg (HilbertWienerTransport.integral D basis (n+1)) h.symm).trans
      (WienerIsometryTransport.integral D basis E (n+1) k).symm

set_option maxHeartbeats 850000 in
/-- The two full original sums agree on the very same probability space after noise transport. -/
theorem value (t : ℝ) (ht : 0 < t) (x : X) :
    U β f hf hfBound D basis (a*t) (mul_pos ha ht) (S x) =
      U B G hg hgBound D' basis t ht x :=
  (H β f hf hfBound D basis (a*t) (mul_pos ha ht) (S x)).unique
    (.congr_fun (H B G hg hgBound D' basis t ht x) (term μ S a b ha hb hm p hscale hp hn hmass
      hsym hCK r C hu hr hC β f hf hfBound D basis t ht x))

private theorem pair_mem (t : ℝ) (ht : 0 < t) (x : X) :
    (U B G hg hgBound D basis t ht x,
      U β f hf hfBound D basis (a*t) (mul_pos ha ht) (S x)) ∈ IsonormalCommonLaw.space D E := by
  rw [value μ S a b ha hb hm p hscale hp hn hmass hsym hCK r C hu hr hC β f hf hfBound D basis t ht x]
  exact IsonormalCommonLaw.series_pair_mem D E basis (K B G hg hgBound t ht x) _ _
    (H B G hg hgBound D basis t ht x)
    (H B G hg hgBound D' basis t ht x)

/-- Joint product-coordinate law for every family of positive parameters, including
uncountable families. The initial profile is pulled back by the original spatial map. -/
theorem joint_law {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ U B G hg hgBound D basis (t i) (ht i) (x i) ω)
      (fun ω i ↦ U β f hf hfBound D basis (a*t i) (mul_pos ha (ht i)) (S (x i)) ω) P P :=
  IsonormalCommonLaw.joint_law D E _ _ (fun i ↦ pair_mem μ S a b ha hb hm p hscale
    hp hn hmass hsym hCK r C hu hr hC β f hf hfBound D basis (t i) (ht i) (x i))

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
local notation "F" => WhiteChaosJointField.field μ p hp hn hmass hsym hCK r C hu hr hC
local notation "FM" => WhiteChaosJointField.measurable_field μ p hp hn hmass hsym hCK r C hu hr hC
local notation "FA" => WhiteChaosJointField.field_ae μ p hp hn hmass hsym hCK r C hu hr hC

/-- Exact joint law of the actual jointly measurable original white solution versions. -/
theorem joint_field_law {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ F B G hg hgBound D basis ((t i,x i),ω))
      (fun ω i ↦ F β f hf hfBound D basis ((a*t i,S (x i)),ω)) P P := by
  refine IsonormalCommonLaw.joint_law_versions D E
    (fun i ↦ U B G hg hgBound D basis (t i) (ht i) (x i))
    (fun i ↦ U β f hf hfBound D basis (a*t i) (mul_pos ha (ht i)) (S (x i)))
    (fun i ↦ pair_mem μ S a b ha hb hm p hscale hp hn hmass hsym hCK r C hu hr hC
      β f hf hfBound D basis (t i) (ht i) (x i)) _ _ ?_ ?_ ?_ ?_
  · intro i
    exact (FM B G hg hgBound D basis).comp (measurable_const.prodMk measurable_id)
  · intro i
    exact (FM β f hf hfBound D basis).comp (measurable_const.prodMk measurable_id)
  · intro i
    exact FA B G hg hgBound D basis (t i) (ht i) (x i)
  · intro i
    exact FA β f hf hfBound D basis (a*t i) (mul_pos ha (ht i)) (S (x i))

/-- In particular, every finite real-power moment of the two actual fields agrees. -/
theorem moment (q t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, F B G hg hgBound D basis ((t,x),ω)^q ∂P) =
      ∫ ω, F β f hf hfBound D basis ((a*t,S x),ω)^q ∂P := by
  have h := joint_field_law μ S a b ha hb hm p hscale hp hn hmass hsym hCK r C hu hr hC
    β f hf hfBound D basis (fun _ : Unit ↦ t) (fun _ ↦ ht) (fun _ ↦ x)
  exact (h.comp (measurable_pi_apply () |>.pow_const q)).integral_eq

/-- When the actual original field rates exist, their scaling factor is exactly
the dilation of diffusion time. This applies in particular to the universal flat-profile rates. -/
theorem rate (q ℓ ℓ' : ℝ) (x : X)
    (h : Tendsto (fun t ↦ Real.log (∫ ω, F β f hf hfBound D basis ((t,S x),ω)^q ∂P)/t)
      atTop (nhds ℓ))
    (h' : Tendsto (fun t ↦ Real.log (∫ ω, F B G hg hgBound D basis ((t,x),ω)^q ∂P)/t)
      atTop (nhds ℓ')) :
    ℓ' = a*ℓ := by
  have hd : Tendsto (fun t : ℝ ↦ a*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  have h₀ := tendsto_const_nhds (x := a) |>.mul (h.comp hd)
  apply tendsto_nhds_unique h'
  refine h₀.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [moment μ S a b ha hb hm p hscale hp hn hmass hsym hCK r C hu hr hC
    β f hf hfBound D basis q t ht x]
  change a * (Real.log _ / (a*t)) = Real.log _ / t
  field_simp [ha.ne', ht.ne']

end BCCK.WhiteSolutionDilation
