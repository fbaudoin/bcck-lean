module
public import BCCK.CovarianceTemporalIntegral
public import BCCK.ColoredBlockIntegrability
public import BCCK.FundamentalColoredJoint
public import BCCK.FundamentalSpatialScalar
public import BCCK.ColoredHeatTensor

/-! # Spatial averages of original positive-order ordered endpoint tensors -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredInitialTensor
open PAM.OrderedWienerTensor
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)

local notation "Q" => (fun n : ℕ ↦ (Fin n → ℝ) × (Fin n → X))
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "U" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Adm" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C U heat.symmetric heat.chapman γ hγ h2γr
local notation "Cover" => RieszProductCutoffs.eventually_mem_cutoff μ
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Adm Cover
local notation "Test" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD U
local notation "O" => ColoredOrderedNorm.ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu
local notation "Raw" => FundamentalColoredTensor.raw p β
local notation "Source" => ColoredHeatTensor.raw μ p f β
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
include heat hf in
/-- The literal endpoint chain, weighted by the original data, is jointly measurable. -/
theorem measurable_weighted (n : ℕ) (T : ℝ) (x : X) :
    Measurable (fun q : X × Q n ↦ f q.1 * Raw n T x q.1 q.2) := by
  apply (hf.comp measurable_fst).mul
  simp_rw [FundamentalColoredTensor.raw, ColoredHeatChainMeasure.separatedChain,
    ← FundamentalKernel.ordered_eq_chain]
  have hm : Measurable (fun z : X × Q n ↦ ((T,(x,z.1)), fun i : Fin n ↦ (z.2.1 i,z.2.2 i))) := by
    refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i ↦ ?_)
    exact ((measurable_pi_apply i).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd)
  exact (FundamentalWhiteJoint.measurable_ordered p β heat.measurable n).comp hm

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
include heat in
/-- Each chain has a fixed sign in the initial spatial coordinate, since only heat rows
and the original initial value depend on that coordinate. -/
theorem integral_abs_weighted (hn : 0 ≤ᵐ[μ] f) (n : ℕ) (T : ℝ) (hT : 0 < T)
    (x : X) (q : Q n) :
    (∫ y, |f y * Raw n T x y q| ∂μ) = |∫ y, f y * Raw n T x y q ∂μ| := by
  change (∫ y, |f y * WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y)
      β n (fun i ↦ (q.1 i,q.2 i)) T x| ∂μ) = _
  change _ = |∫ y, f y * WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y)
      β n (fun i ↦ (q.1 i,q.2 i)) T x ∂μ|
  induction n generalizing T x with
  | zero =>
    have hnon : ∀ᵐ y ∂μ, 0 ≤ f y * p T x y := by
      filter_upwards [hn] with y hy
      exact mul_nonneg hy (heat.nonneg T hT x y)
    change (∫ y, |f y * p T x y| ∂μ) = |∫ y, f y * p T x y ∂μ|
    rw [abs_of_nonneg (integral_nonneg_of_ae hnon)]
    exact integral_congr_ae (hnon.mono fun y hy ↦ abs_of_nonneg hy)
  | succ n ih =>
    simp only [WhiteHeatChainRecursion.chain]
    split_ifs with hs
    · let a := β * p (T-q.1 (Fin.last n)) x (q.2 (Fin.last n))
      let g := fun y ↦ f y * WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y)
        β n (fun i ↦ (q.1 i.castSucc,q.2 i.castSucc))
        (q.1 (Fin.last n)) (q.2 (Fin.last n))
      have h : (fun y ↦ f y * (a * WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y)
          β n (fun i ↦ (q.1 i.castSucc,q.2 i.castSucc))
          (q.1 (Fin.last n)) (q.2 (Fin.last n)))) = fun y ↦ a * g y := by
        funext y
        dsimp only [g]
        ring
      change (∫ y, |f y * (a * WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y)
          β n (fun i ↦ (q.1 i.castSucc,q.2 i.castSucc))
          (q.1 (Fin.last n)) (q.2 (Fin.last n)))| ∂μ) = _
      calc
        _ = ∫ y, |a * g y| ∂μ := integral_congr_ae (ae_of_all _ fun y ↦ congrArg abs (congrFun h y))
        _ = |a * ∫ y, g y ∂μ| := by
          simp_rw [abs_mul, integral_const_mul]
          exact congrArg (|a| * ·) (ih (q.1 (Fin.last n)) hs.1 (q.2 (Fin.last n))
            (fun i ↦ q.1 i.castSucc, fun i ↦ q.2 i.castSucc))
        _ = _ := by
          rw [← integral_const_mul]
          exact congrArg abs (integral_congr_ae (ae_of_all _ fun y ↦ (congrFun h y).symm))
    · simp

include hdw hl hf hb in
/-- The original weighted interval tensor is Bochner integrable over its initial position. -/
theorem integrable_ordered (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun y ↦ f y • O n T hT x y) μ := by
  obtain ⟨A,hA,hbound⟩ := ColoredOrderedNorm.norm_profile μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu n T hT
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hJ := (HeatInitialProfile.integrable μ p heat.mass f hb (σ*T)
    (mul_pos hσ hT) x).norm.const_mul A
  have hm := ColoredBlockIntegrability.stronglyMeasurable_right μ p heat β r dw c C
    hc hC γ hγ h2γr hD hu n T hT x
  apply hJ.mono' (hf.stronglyMeasurable.smul hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  change ‖f y • O n T hT x y‖ ≤ A * ‖p (σ*T) x y * f y‖
  calc
    _ = |f y| * ‖O n T hT x y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |f y| * (A * p (σ*T) x y) :=
      mul_le_mul_of_nonneg_left (hbound x y) (abs_nonneg _)
    _ = _ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (heat.nonneg _ (mul_pos hσ hT) _ _)]
      ring


include hdw hl in
/-- Genuine spatial integration of nonnegative initial data gives the original ordered
heat-chaos tensor in every degree. -/
theorem integral_ordered (hn : 0 ≤ᵐ[μ] f) (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y • O n T hT x y ∂μ) =
      ColoredHeatTensor.tensor μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C U γ hγ h2γr hC.le hD f hf hb β n T hT x := by
  let W := fun y ↦ f y • Test n T hT x y
  let G : CovarianceTemporalTests.TestSpace μ hRK n :=
    ⟨Source n T x, ColoredHeatTensor.measurable_raw μ p heat.measurable f hf β n T x,
      ColoredHeatTensor.energy_lt_top μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C U γ hγ h2γr hC.le hD f hf hb β n T hT x⟩
  have hW (y : X) : V n (W y) = f y • O n T hT x y :=
    CovarianceTemporalTests.vector_smul μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Adm Cover n (f y) (Test n T hT x y)
  have hI : Integrable (fun y ↦ V n (W y)) μ := by
    simp only [hW]
    exact integrable_ordered μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu f hf hb n T hT x
  have hs (t : Fin n → ℝ) (u : Fin n → X) :
      (∫ y, f y * Raw n T x y (t,u) ∂μ) = Source n T x (t,u) :=
    FundamentalSpatialScalar.integral_chain μ p β f n (fun i ↦ (t i,u i)) T hT x
  have hAbs (t : Fin n → ℝ) (u : Fin n → X) :
      (∫ y, |((W y : Q n → ℝ) (t,u))| ∂μ) = |(G : Q n → ℝ) (t,u)| := by
    change (∫ y, |f y * Raw n T x y (t,u)| ∂μ) = |Source n T x (t,u)|
    rw [integral_abs_weighted μ p heat β f hn n T hT x (t,u), hs]
  have hv := CovarianceTemporalIntegral.integral_vector μ μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Adm Cover n W G
    (measurable_weighted μ p heat β f hf n T x) hI
    (fun t u ↦ FundamentalSpatialScalar.integrable_chain μ p β f heat.mass hb n
      (fun i ↦ (t i,u i)) T hT x) hAbs hs
  rw [show (fun y ↦ f y • O n T hT x y) = fun y ↦ V n (W y) from
    funext (fun y ↦ (hW y).symm)]
  refine hv.trans ?_
  unfold G CovarianceTemporalTests.vector ColoredHeatTensor.tensor
  rfl

include hdw hl in
/-- The ordered integral identifies the source heat tensor for arbitrary signed bounded data. -/
theorem integral_ordered_signed (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y • O n T hT x y ∂μ) =
      ColoredHeatTensor.tensor μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C U γ hγ h2γr hC.le hD f hf hb β n T hT x := by
  let fpos := fun y ↦ max (f y) 0
  let fneg := fun y ↦ max (-f y) 0
  have hFpos : Measurable fpos := hf.max measurable_const
  have hFneg : Measurable fneg := hf.neg.max measurable_const
  have hbpos : MemLp fpos ∞ μ := hb.mono hFpos.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))
  have hbneg : MemLp fneg ∞ μ := hb.mono hFneg.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _))
  have hd (y : X) : f y = fpos y - fneg y := by
    rcases le_total (f y) 0 with hy | hy
    · simp [fpos, fneg, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
    · simp [fpos, fneg, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
  let test (g : X → ℝ) (hg : Measurable g) (hgb : MemLp g ∞ μ) :
      CovarianceTemporalTests.TestSpace μ hRK n :=
    ⟨ColoredHeatTensor.raw μ p g β n T x,
      ColoredHeatTensor.measurable_raw μ p heat.measurable g hg β n T x,
      ColoredHeatTensor.energy_lt_top μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C U γ hγ h2γr hC.le hD g hg hgb β n T hT x⟩
  have ht : test f hf hb = test fpos hFpos hbpos - test fneg hFneg hbneg := by
    apply Subtype.ext
    funext q
    let w := fun i ↦ (q.1 i,q.2 i)
    change WhiteHeatChainRecursion.chain p (HeatInitialProfile.value μ p f) β n w T x =
      WhiteHeatChainRecursion.chain p (HeatInitialProfile.value μ p fpos) β n w T x -
        WhiteHeatChainRecursion.chain p (HeatInitialProfile.value μ p fneg) β n w T x
    rw [← FundamentalSpatialScalar.integral_chain μ p β f n w T hT x,
      ← FundamentalSpatialScalar.integral_chain μ p β fpos n w T hT x,
      ← FundamentalSpatialScalar.integral_chain μ p β fneg n w T hT x]
    rw [← integral_sub
      (FundamentalSpatialScalar.integrable_chain μ p β fpos heat.mass hbpos n w T hT x)
      (FundamentalSpatialScalar.integrable_chain μ p β fneg heat.mass hbneg n w T hT x)]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by
      dsimp only
      rw [hd y, sub_mul]
  let L := CovarianceTemporalTests.linearMap μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Adm Cover n
  have hvector (g : X → ℝ) (hg : Measurable g) (hgb : MemLp g ∞ μ) :
      L (test g hg hgb) = ColoredHeatTensor.tensor μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C U γ hγ h2γr hC.le hD g hg hgb β n T hT x := rfl
  have hpos := integral_ordered μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    fpos hFpos hbpos (ae_of_all _ fun _ ↦ le_max_right _ _) n T hT x
  have hneg := integral_ordered μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    fneg hFneg hbneg (ae_of_all _ fun _ ↦ le_max_right _ _) n T hT x
  calc
    _ = ∫ y, fpos y • O n T hT x y - fneg y • O n T hT x y ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y ↦ by
        dsimp only
        rw [hd y, sub_smul]
    _ = (∫ y, fpos y • O n T hT x y ∂μ) - ∫ y, fneg y • O n T hT x y ∂μ :=
      integral_sub
        (integrable_ordered μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu fpos hFpos hbpos n T hT x)
        (integrable_ordered μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu fneg hFneg hbneg n T hT x)
    _ = L (test f hf hb) := by rw [hpos, hneg, ← hvector, ← hvector, ht, map_sub]
    _ = _ := hvector f hf hb

end BCCK.ColoredInitialTensor
