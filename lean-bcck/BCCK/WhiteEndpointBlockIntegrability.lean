module
public import BCCK.WhiteOrderedMeasNorm
public import BCCK.HeatProductMajorant
public import BCCK.FundamentalWhiteSeries

/-! # Genuine Bochner-integrable original white split blocks -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteEndpointBlockIntegrability
open PAM.OrderedWienerTensor
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC.le ub
local notation "B" => WhiteEndpointBlockTensor.block μ p heat β r C hr hr1 hC.le ub
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)

/-- The actual completed ordered split block family varies strongly measurably in the shared point. -/
theorem stronglyMeasurable_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    StronglyMeasurable (B n m a T ha haT x y) := by
  have hE : StronglyMeasurable (fun z : X ↦ O n a ha z y) :=
    (WhiteOrderedMeasNorm.stronglyMeasurable_ordered μ p heat β r dw c C hc hC hr hr1 hu n).comp_measurable
      (show Measurable (fun z : X ↦ (⟨(a,(z,y)),ha⟩ : Parameter X)) from by fun_prop)
  have hL : StronglyMeasurable (fun z : X ↦ O m (T-a) (sub_pos.mpr haT) x z) :=
    (WhiteOrderedMeasNorm.stronglyMeasurable_ordered μ p heat β r dw c C hc hC hr hr1 hu m).comp_measurable
      (show Measurable (fun z : X ↦ (⟨(T-a,(x,z)),sub_pos.mpr haT⟩ : Parameter X)) from by fun_prop)
  let L := HilbertTensorTransport.completedMap (J a ha.le) m
  change StronglyMeasurable (fun z : X ↦ CompletedTensorAppend.append V n m
    (O n a ha z y) (L (O m (T-a) (sub_pos.mpr haT) x z)))
  have hApply : StronglyMeasurable (fun z : X ↦ (L (O m (T-a) (sub_pos.mpr haT) x z) : HilbertPower V m)) :=
    L.continuous.comp_stronglyMeasurable hL
  have hProd := (CompletedTensorAppend.continuous_append V n m).comp_stronglyMeasurable
    (hE.prodMk hApply)
  exact hProd

include D basis hdw hl in
/-- The original majorants and Chapman–Kolmogorov give genuine spatial Bochner integrability. -/
theorem integrable_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    Integrable (B n m a T ha haT x y) μ := by
  obtain ⟨A,E,hA,_,h⟩ := FundamentalWhiteSeries.summable_norm μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  have hσ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C
    (half_pos hc) hC
  have hbound (k : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
      ‖O k t ht x y‖ ≤ A*Real.exp (E*t)*p (σ*t) x y := by
    have hK := (h t ht x y).2.1.le_tsum k (fun k _ ↦ lpNorm_nonneg)
    rw [WhiteOrderedMeasNorm.norm_ordered μ p heat β r dw c C hc hC hr hr1 hu D basis]
    exact (by simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using hK.trans (h t ht x y).2.2)
  have ht : 0 < T-a := sub_pos.mpr haT
  let f : X → ℝ := fun z ↦ ‖O n a ha z y‖
  let g : X → ℝ := fun z ↦ ‖O m (T-a) ht x z‖
  have hm : StronglyMeasurable (B n m a T ha haT x y) :=
    stronglyMeasurable_block μ p heat β r dw c C hc hC hr hr1 hu n m a T ha haT x y
  have hf : AEStronglyMeasurable f μ := ((WhiteOrderedMeasNorm.stronglyMeasurable_ordered
    μ p heat β r dw c C hc hC hr hr1 hu n).comp_measurable
      (show Measurable (fun z : X ↦ (⟨(a,(z,y)),ha⟩ : Parameter X)) from by fun_prop)).norm.aestronglyMeasurable
  have hg : AEStronglyMeasurable g μ := ((WhiteOrderedMeasNorm.stronglyMeasurable_ordered
    μ p heat β r dw c C hc hC hr hr1 hu m).comp_measurable
      (show Measurable (fun z : X ↦ (⟨(T-a,(x,z)),ht⟩ : Parameter X)) from by fun_prop)).norm.aestronglyMeasurable
  have hfg := (HeatProductMajorant.integrable_mul μ p heat (σ*a) (σ*(T-a)) (A*Real.exp (E*a))
    (A*Real.exp (E*(T-a))) (mul_pos hσ ha) (mul_pos hσ ht) (mul_nonneg hA.le (Real.exp_pos _).le)
    x y f g hf hg (fun z ↦ norm_nonneg _) (fun z ↦ norm_nonneg _)
    (fun z ↦ hbound n a ha z y) (fun z ↦ hbound m (T-a) ht x z)).1
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  apply hfg.congr
  apply Filter.Eventually.of_forall
  intro z
  symm
  change ‖CompletedTensorAppend.append V n m (O n a ha z y)
    (HilbertTensorTransport.completedMap (J a ha.le) m (O m (T-a) ht x z))‖ = f z * g z
  rw [CompletedTensorAppend.norm_append,LinearIsometry.norm_map]
end BCCK.WhiteEndpointBlockIntegrability
