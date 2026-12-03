module
public import BCCK.ColoredOrderedKernelDilation
public import BCCK.IsonormalCommonLaw
public import BCCK.ColoredChaosJointField
public import BCCK.WienerIsometryTransport

/-! # Exact dilation of the original colored heat-chaos solution -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredSolutionDilation
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (S : X ≃ᵐ X) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hm : μ = ENNReal.ofReal b • μ.map S)
  (p : ℝ → X → X → ℝ)
  (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹ * p t x y)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (β : ℝ) (f : X → ℝ) (hf : Measurable f) (hfBound : MemLp f ∞ μ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "Hsp" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space Hsp
local notation "E" => SpacetimeNoiseDilation.isometry a ha
  (RieszNoiseDilation.spatial μ S a b ha hb hm p k.measurable hscale γ)
local notation "D'" => IsonormalTimeTransport.data D E
local notation "B" => Real.sqrt a * Real.sqrt b * a^γ * (β*b⁻¹)
local notation "G" => (f ∘ S)
local notation "hg" => (hf.comp S.measurable)
local notation "hgBound" => (WhiteHeatKernelDilation.memLp_profile μ S b hb hm f hfBound)
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
local notation "U" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
local notation "H" => ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
local notation "Sym" => ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable
  k.nonneg k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD
local notation "Avg" => ColoredHeatKernelSymmetry.kernel_eq_average μ p k.measurable
  k.nonneg k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD

include ha hscale

set_option maxHeartbeats 900000 in
/-- The exact normalized transport also commutes with the original symmetrization. -/
theorem symmetric (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    HilbertTensorTransport.symmetricMap E (n+1) (Sym G hg hgBound B n t ht x) =
      Sym f hf hfBound β n (a*t) (mul_pos ha ht) (S x) := by
  apply Subtype.ext
  change HilbertTensorTransport.completedMap E (n+1)
    (ColoredHeatKernel.tensor μ p k.measurable k.nonneg k.mass k.symmetric k.chapman r C hu
      γ hγ hγr hC hD G hg hgBound B n t ht x) =
    ColoredHeatKernel.tensor μ p k.measurable k.nonneg k.mass k.symmetric k.chapman r C hu
      γ hγ hγr hC hD f hf hfBound β n (a*t) (mul_pos ha ht) (S x)
  rw [Avg G hg hgBound B n t ht x, Avg f hf hfBound β n (a*t) (mul_pos ha ht) (S x),
    HilbertTensorTransport.completedMap_average,
    ColoredOrderedKernelDilation.tensor μ S a b ha hb hm p hscale k.measurable k.nonneg
      k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD f hf hfBound β (n+1) t ht x]

set_option maxHeartbeats 2400000 in
/-- In the original probability L², each chaos term at dilated coordinates equals
the effective-coupling term driven by the transported original colored noise. -/
theorem term (t : ℝ) (ht : 0 < t) (x : X) (n : ℕ) :
    HilbertWienerTransport.integral D basis n (K f hf hfBound β (a*t) (mul_pos ha ht) (S x) n) =
    HilbertWienerTransport.integral D' basis n (K G hg hgBound B t ht x n) := by
  cases n with
  | zero =>
    apply Lp.ext
    change (HilbertWienerTransport.integral D basis 0
      (PAM.OrderedWienerFull.scalarKernel _ (HeatInitialProfile.value μ p f (a*t) (S x)))) =ᵐ[P]
      (HilbertWienerTransport.integral D' basis 0
        (PAM.OrderedWienerFull.scalarKernel _ (HeatInitialProfile.value μ p G t x)))
    have h := HeatChainDilation.initial μ S a b ha hb hm p hscale f t ht x
    filter_upwards [HilbertWienerTransport.integral_zero_ae D basis
      (HeatInitialProfile.value μ p f (a*t) (S x)),
      HilbertWienerTransport.integral_zero_ae D' basis (HeatInitialProfile.value μ p G t x)]
      with ω h₁ h₂
    exact h₁.trans (h.trans h₂.symm)
  | succ n =>
    let u := K G hg hgBound B t ht x (n+1)
    have h : HilbertTensorTransport.symmetricMap E (n+1) u =
        K f hf hfBound β (a*t) (mul_pos ha ht) (S x) (n+1) :=
      symmetric μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD β f hf hfBound n t ht x
    exact (congrArg (HilbertWienerTransport.integral D basis (n+1)) h.symm).trans
      (WienerIsometryTransport.integral D basis E (n+1) u).symm

set_option maxHeartbeats 2400000 in
/-- The two full original sums agree on the very same probability space after noise transport. -/
theorem value (t : ℝ) (ht : 0 < t) (x : X) :
    U f hf hfBound β D basis (a*t) (mul_pos ha ht) (S x) =
      U G hg hgBound B D' basis t ht x :=
  (H f hf hfBound β D basis (a*t) (mul_pos ha ht) (S x)).unique
    (.congr_fun (H G hg hgBound B D' basis t ht x) (term μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD β f hf hfBound D basis t ht x))

private theorem pair_mem (t : ℝ) (ht : 0 < t) (x : X) :
    (U G hg hgBound B D basis t ht x,
      U f hf hfBound β D basis (a*t) (mul_pos ha ht) (S x)) ∈ IsonormalCommonLaw.space D E := by
  rw [value μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD β f hf hfBound D basis t ht x]
  exact IsonormalCommonLaw.series_pair_mem D E basis (K G hg hgBound B t ht x) _ _
    (H G hg hgBound B D basis t ht x)
    (H G hg hgBound B D' basis t ht x)

/-- Joint product-coordinate law for every family of positive parameters, including
uncountable families. The initial profile is pulled back by the original spatial map. -/
theorem joint_law {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ U G hg hgBound B D basis (t i) (ht i) (x i) ω)
      (fun ω i ↦ U f hf hfBound β D basis (a*t i) (mul_pos ha (ht i)) (S (x i)) ω) P P :=
  IsonormalCommonLaw.joint_law D E _ _ (fun i ↦ pair_mem μ S a b ha hb hm p hscale
    k r C hu γ hγ hγr hC hD β f hf hfBound D basis (t i) (ht i) (x i))

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
local notation "F" => ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
local notation "FM" => ColoredChaosJointField.measurable_field μ p k r C hu γ hγ hγr hC hD
local notation "FA" => ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD

/-- Exact joint law of the actual jointly measurable original colored solution versions. -/
theorem joint_field_law {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ F G hg hgBound B D basis ((t i,x i),ω))
      (fun ω i ↦ F f hf hfBound β D basis ((a*t i,S (x i)),ω)) P P := by
  refine IsonormalCommonLaw.joint_law_versions D E
    (fun i ↦ U G hg hgBound B D basis (t i) (ht i) (x i))
    (fun i ↦ U f hf hfBound β D basis (a*t i) (mul_pos ha (ht i)) (S (x i)))
    (fun i ↦ pair_mem μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD
      β f hf hfBound D basis (t i) (ht i) (x i)) _ _ ?_ ?_ ?_ ?_
  · intro i
    exact (FM G hg hgBound B D basis).comp (measurable_const.prodMk measurable_id)
  · intro i
    exact (FM f hf hfBound β D basis).comp (measurable_const.prodMk measurable_id)
  · intro i
    exact FA G hg hgBound B D basis (t i) (ht i) (x i)
  · intro i
    exact FA f hf hfBound β D basis (a*t i) (mul_pos ha (ht i)) (S (x i))

/-- In particular, every finite real-power moment of the two actual fields agrees. -/
theorem moment (q t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, F G hg hgBound B D basis ((t,x),ω)^q ∂P) =
      ∫ ω, F f hf hfBound β D basis ((a*t,S x),ω)^q ∂P := by
  have h := joint_field_law μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD
    β f hf hfBound D basis (fun _ : Unit ↦ t) (fun _ ↦ ht) (fun _ ↦ x)
  exact (h.comp (measurable_pi_apply () |>.pow_const q)).integral_eq

/-- When the actual original field rates exist, their scaling factor is exactly
the dilation of diffusion time. This applies in particular to the universal flat-profile rates. -/
theorem rate (q ℓ ℓ' : ℝ) (x : X)
    (h : Tendsto (fun t ↦ Real.log (∫ ω, F f hf hfBound β D basis ((t,S x),ω)^q ∂P)/t)
      atTop (nhds ℓ))
    (h' : Tendsto (fun t ↦ Real.log (∫ ω, F G hg hgBound B D basis ((t,x),ω)^q ∂P)/t)
      atTop (nhds ℓ')) :
    ℓ' = a*ℓ := by
  have hd : Tendsto (fun t : ℝ ↦ a*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  have h₀ := tendsto_const_nhds (x := a) |>.mul (h.comp hd)
  apply tendsto_nhds_unique h'
  refine h₀.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [moment μ S a b ha hb hm p hscale k r C hu γ hγ hγr hC hD
    β f hf hfBound D basis q t ht x]
  change a * (Real.log _ / (a*t)) = Real.log _ / t
  field_simp [ha.ne', ht.ne']

end BCCK.ColoredSolutionDilation
