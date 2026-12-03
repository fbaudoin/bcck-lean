module

public import BCCK.DominatedKernelL2
public import BCCK.SourceBallKilledSemigroup
public import BCCK.PositiveTimeHeat
/-! # Actual positive-time killed L² contractions and composition from original data

The same original process kernels give genuine real L² contractions. Positive-time
row domination derives all integrability and quotient compatibility; original
heat symmetry supplies the column estimate. The proved actual killed-kernel CK
then gives operator composition. No killed symmetry, zero-time density,
operator premise or canonical part-form identification is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace BCCK.SourceBallKilledL2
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
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)

local notation "κ" =>
  SourceBallKilledSemigroup.kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R

include hcv hCv hupper in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] mΩ [SFinite μ] in
theorem upper (t : ℝ≥0) (ht : 0 < t) : ∀ x y, p t x y ≤ C * (t : ℝ) ^ (-r) := by
  intro x y
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have he : Real.exp (-(c * (dist x y ^ dw / (t : ℝ)) ^ (1 / (dw - 1)))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    positivity
  exact (hupper t htR x y).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _))

include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
theorem row_mass (t : ℝ≥0) (ht : 0 < t) : ∀ x, (∫ y, p t x y ∂μ) = 1 := by
  intro x
  exact HeatTransitionExpectation.row_mass μ (P x) (B t) (p t) x (hlaw t ht x)

include hp in
omit [SFinite μ] in
theorem measurable_slice (t : ℝ≥0) (ht : 0 < t) :
    Measurable (Function.uncurry (p t)) := by
  have hm := (PositiveTimeHeat.continuous_slice p hp t (NNReal.coe_pos.mpr ht)).measurable
  simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht),
    Function.uncurry_def] using hm

def operator (t : ℝ≥0) (ht : 0 < t) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  DominatedKernelL2.operator μ (p t) (κ t) (C * (t : ℝ) ^ (-r))
    (upper p r dw c C hcv hCv hupper t ht)
    (SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R t ht)
    (SourceBallKilledSemigroup.mass_le_one μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R t)
    (measurable_slice p hp t ht)
    (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower t (NNReal.coe_pos.mpr ht))
    (row_mass μ p P B hlaw t ht) (hsym t (NNReal.coe_pos.mpr ht))

local notation "A" =>
  operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem operator_ae (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (A t ht f : X → ℝ) =ᵐ[μ] fun x ↦ ∫ y, f y ∂κ t x := by
  unfold operator
  apply DominatedKernelL2.operator_ae

theorem norm_operator_le (t : ℝ≥0) (ht : 0 < t) : ‖A t ht‖ ≤ 1 := by
  unfold operator
  apply DominatedKernelL2.norm_operator_le

omit [SFinite μ] in
theorem integrable_row (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) (x : X) :
    Integrable (f : X → ℝ) (κ t x) :=
  DominatedKernelL2.integrable_row μ (p t) (κ t) (C * (t : ℝ) ^ (-r))
    (upper p r dw c C hcv hCv hupper t ht)
    (SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R t ht) (Lp.memLp f) x

omit [SFinite μ] in
theorem row_absolutelyContinuous (t : ℝ≥0) (ht : 0 < t) (x : X) : κ t x ≪ μ :=
  DominatedKernelL2.row_absolutelyContinuous μ (p t) (κ t)
    (SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp z R t ht) x

theorem action_comp (t s : ℝ≥0) (ht : 0 < t) (hs : 0 < s) (f : Lp ℝ 2 μ) (x : X) :
    (∫ y, (A s hs f : X → ℝ) y ∂κ t x) = ∫ y, f y ∂κ (t + s) x := by
  have hi := integrable_row μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp z R (t + s) (add_pos ht hs) f x
  have hCK := SourceBallKilledSemigroup.chapman μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp z R t s
  rw [hCK] at hi
  calc
    _ = ∫ y, (∫ w, f w ∂κ s y) ∂κ t x := by
      apply integral_congr_ae
      exact (row_absolutelyContinuous μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp z R t ht x).ae_eq
        (operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
          hlaw hlower hupper hp hsym z R s hs f)
    _ = ∫ y, f y ∂((κ s) ∘ₖ (κ t)) x := (Kernel.integral_comp hi).symm
    _ = _ := by rw [← hCK]

theorem operator_comp (t s : ℝ≥0) (ht : 0 < t) (hs : 0 < s) :
    (A t ht).comp (A s hs) = A (t + s) (add_pos ht hs) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht (A s hs f),
    operator_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R (t + s) (add_pos ht hs) f] with x hx hy
  change (A t ht (A s hs f) : X → ℝ) x = (A (t + s) (add_pos ht hs) f : X → ℝ) x
  rw [hx, hy]
  exact action_comp μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym z R t s ht hs f x

end BCCK.SourceBallKilledL2
