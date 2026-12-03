module

public import BCCK.HeatOperatorDerivative
public import BCCK.InverseHeatRows

/-! # Actual pointwise time derivatives of the original heat kernel

Literal CK expresses the kernel locally as a pairing of two fixed genuine heat
rows with the original heat operator. Its operator-norm C¹ property gives pointwise
C¹ regularity without treating evaluation at a spatial point as bounded on L².
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatKernelTimeDerivative
open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)


local notation "H" => Lp ℂ 2 μ
local notation "P" => HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu
local notation "D" => HeatOperatorDerivative.derivative μ p hp hn hmass hsym r C hu hc hCK
local notation "row" => HeatRows.row μ p hp hsym hCK

omit [SFinite μ] in
/-- The actual inner product of unequal-time original rows is exactly their time-sum kernel. -/
theorem inner_rows (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x z : X) :
    inner ℝ (row a ha x) (row b hb z) = p (a + b) x z := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ y, p a x y * p b y z ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatRows.row_ae μ p hp hsym hCK a ha x,
        HeatRows.row_ae μ p hp hsym hCK b hb z] with y hx hz
      rw [hx, hz, hsym b z y]
    _ = _ := (hCK a ha b hb x z).2

/-- A fixed pair of genuine original heat rows, with actual heat applied between them. -/
def pairing (a : ℝ) (ha : 0 < a) (x z : X) (u : ℝ) : ℝ :=
  (inner ℂ (ofReal μ (row a ha x)) (P u (ofReal μ (row a ha z)))).re

/-- The corresponding actual derivative pairing, with no spatial point evaluation. -/
def pairingDerivative (a : ℝ) (ha : 0 < a) (x z : X) (u : ℝ) : ℝ :=
  (inner ℂ (ofReal μ (row a ha x)) (D u (ofReal μ (row a ha z)))).re

/-- Literal CK identifies the fixed-row pairing with the original all-point heat kernel. -/
theorem pairing_eq_kernel (a : ℝ) (ha : 0 < a) (x z : X) (u : ℝ) (hu' : 0 < u) :
    pairing μ p hp hn hmass hsym r C hu hCK a ha x z u = p (u + 2 * a) x z := by
  rw [pairing, HeatComplexEvolution.evolution_ofReal, inner_ofReal, Complex.ofReal_re,
    InverseHeatRows.evolution_row μ p hp hn hmass hsym r C hu hCK u a hu' ha z,
    inner_rows μ p hp hsym hCK a (u + a) ha (add_pos hu' ha) x z]
  congr 1
  ring

/-- The fixed-row pairing has the genuine derivative of the actual original operator. -/
theorem hasDerivAt_pairing (a : ℝ) (ha : 0 < a) (x z : X) (u : ℝ) (hu' : 0 < u) :
    HasDerivAt (pairing μ p hp hn hmass hsym r C hu hCK a ha x z)
      (pairingDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x z u) u := by
  have hd := HeatOperatorDerivative.hasDerivAt_evolution_apply
    μ p hp hn hmass hsym r C hu hc hCK u hu' (ofReal μ (row a ha z))
  let A := (innerSL ℂ (ofReal μ (row a ha x))).restrictScalars ℝ
  have hi := A.hasFDerivAt.comp_hasDerivAt u hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hi

/-- The derivative pairing is continuous on the entire positive-time domain. -/
theorem continuousOn_pairingDerivative (a : ℝ) (ha : 0 < a) (x z : X) :
    ContinuousOn (pairingDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x z)
      (Ioi (0 : ℝ)) := by
  have hd := HeatOperatorDerivative.continuousOn_derivative μ p hp hn hmass hsym r C hu hc hCK
  have happly := (ContinuousLinearMap.apply ℂ H (ofReal μ (row a ha z))).continuous
  have hinner := (innerSL ℂ (ofReal μ (row a ha x))).continuous
  exact Complex.reCLM.continuous.comp_continuousOn
    (hinner.comp_continuousOn (happly.comp_continuousOn hd))

/-- Every local fixed-row representation gives the actual original pointwise kernel derivative. -/
theorem hasDerivAt_kernel (a : ℝ) (ha : 0 < a) (x z : X) (t : ℝ) (ht : 2 * a < t) :
    HasDerivAt (fun u : ℝ ↦ p u x z)
      (pairingDerivative μ p hp hn hmass hsym r C hu hc hCK a ha x z (t - 2 * a)) t := by
  have hd := (hasDerivAt_pairing μ p hp hn hmass hsym r C hu hc hCK
    a ha x z (t - 2 * a) (sub_pos.mpr ht)).comp t ((hasDerivAt_id t).sub_const (2 * a))
  simp only [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu'
  have he := pairing_eq_kernel μ p hp hn hmass hsym r C hu hCK
    a ha x z (u - 2 * a) (sub_pos.mpr hu')
  rw [sub_add_cancel] at he
  exact he.symm

include hp hn hmass hsym hu hc hCK in
/-- Every actual pointwise heat derivative is continuous at positive times. -/
theorem continuousOn_deriv_kernel (x z : X) :
    ContinuousOn (deriv (fun u : ℝ ↦ p u x z)) (Ioi (0 : ℝ)) := by
  intro t ht
  have ha : 0 < t / 4 := div_pos ht (by norm_num)
  have hta : 2 * (t / 4) < t := by linarith
  have hcD := (continuousOn_pairingDerivative μ p hp hn hmass hsym r C hu hc hCK
    (t / 4) ha x z).continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hta))
  have hshift : ContinuousAt (fun u : ℝ ↦ u - 2 * (t / 4)) t :=
    continuousAt_id.sub continuousAt_const
  have hcont := hcD.comp (f := fun u : ℝ ↦ u - 2 * (t / 4)) hshift
  apply ContinuousAt.continuousWithinAt
  apply hcont.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hta] with u hu'
  exact (hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK (t / 4) ha x z u hu').deriv

include hp hn hmass hsym hu hc hCK in
/-- Each original heat profile is genuinely C¹ on positive times at every pair of spatial points. -/
theorem contDiffOn_kernel (x z : X) : ContDiffOn ℝ 1 (fun u : ℝ ↦ p u x z) (Ioi (0 : ℝ)) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr
  constructor
  · intro t ht
    have ha : 0 < t / 4 := div_pos ht (by norm_num)
    exact (hasDerivAt_kernel μ p hp hn hmass hsym r C hu hc hCK
      (t / 4) ha x z t (by linarith)).differentiableAt.differentiableWithinAt
  · apply (continuousOn_deriv_kernel μ p hp hn hmass hsym r C hu hc hCK x z).congr
    intro t ht
    exact derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)

end BCCK.HeatKernelTimeDerivative
