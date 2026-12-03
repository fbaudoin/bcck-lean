module

public import PAM.PicardLiteralBounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The original absolute-covariance two-heat-row kernel

Absolute covariance is used only as a numerical majorant. No positivity of its
quadratic form is assumed. The supremum is taken after the original mass-weighted
double spatial sum, as in `eq:K-absolute-definition`.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace PAM.HeatAbsoluteCovariance

variable {V : Type*} (G : LocallyFiniteGraph.WeightedGraph V) (Λ : V → V → ℝ)

/-- Product transition weights include the original full target masses. -/
def pairWeight (t : ℝ≥0) (x : V) (p : V × V) : ℝ :=
  G.heatTransitionKernel t x p.1 * G.heatTransitionKernel t x p.2

/-- Product heat weights are nonnegative. -/
theorem pairWeight_nonneg (t : ℝ≥0) (x : V) (p : V × V) : 0 ≤ pairWeight G t x p :=
  mul_nonneg (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.1)
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.2)

/-- The product of two conservative heat rows is a summable probability row. -/
theorem summable_pairWeight (t : ℝ≥0) (x : V) : Summable (pairWeight G t x) := by
  apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.1)
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.2))).mpr
  have hs : Summable (G.heatTransitionKernel t x) :=
    G.summable_heatKernel_mass t t.coe_nonneg x
  have he : (∑' y, G.heatTransitionKernel t x y) = 1 :=
    G.tsum_heatKernel_mass t t.coe_nonneg x
  constructor
  · intro y
    change Summable (fun z ↦ G.heatTransitionKernel t x y * G.heatTransitionKernel t x z)
    exact hs.mul_left _
  · change Summable (fun y ↦ ∑' z,
      G.heatTransitionKernel t x y * G.heatTransitionKernel t x z)
    simp_rw [tsum_mul_left, he, mul_one]
    exact hs

/-- No original heat-row mass is lost in the product. -/
theorem tsum_pairWeight (t : ℝ≥0) (x : V) : (∑' p, pairWeight G t x p) = 1 := by
  rw [(summable_pairWeight G t x).tsum_prod]
  have he : (∑' y, G.heatTransitionKernel t x y) = 1 :=
    G.tsum_heatKernel_mass t t.coe_nonneg x
  simp only [pairWeight, tsum_mul_left, he, mul_one]

/-- The unconditionally summed absolute-covariance row. -/
def row (t : ℝ≥0) (x : V) : ℝ := ∑' p : V × V, pairWeight G t x p * |Λ p.1 p.2|

/-- Every row is nonnegative, with covariance signs used only through absolute values. -/
theorem row_nonneg (t : ℝ≥0) (x : V) : 0 ≤ row G Λ t x :=
  tsum_nonneg (fun p ↦ mul_nonneg (mul_nonneg
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.1)
    (G.heatTransitionKernel_nonneg t t.coe_nonneg x p.2)) (abs_nonneg _))

/-- Bounded entries give absolute convergence of the actual double row. -/
theorem summable_row (L : ℝ) (hentry : ∀ y z, |Λ y z| ≤ L) (t : ℝ≥0) (x : V) :
    Summable (fun p : V × V ↦ pairWeight G t x p * |Λ p.1 p.2|) := by
  have hs : Summable (fun p : V × V ↦ pairWeight G t x p * L) :=
    (summable_pairWeight G t x).mul_right L
  exact hs.of_nonneg_of_le
    (fun p ↦ mul_nonneg (pairWeight_nonneg G t x p) (abs_nonneg _))
    (fun p ↦ mul_le_mul_of_nonneg_left (hentry p.1 p.2) (pairWeight_nonneg G t x p))

/-- The original numerical row is bounded by the entry bound. -/
theorem row_le (L : ℝ) (hentry : ∀ y z, |Λ y z| ≤ L) (t : ℝ≥0) (x : V) :
    row G Λ t x ≤ L := by
  calc
    _ ≤ ∑' p, pairWeight G t x p * L := by
      exact Summable.tsum_le_tsum (fun p : V × V ↦
        mul_le_mul_of_nonneg_left (hentry p.1 p.2) (pairWeight_nonneg G t x p))
        (summable_row G Λ L hentry t x) ((summable_pairWeight G t x).mul_right L)
    _ = L := by rw [tsum_mul_right, tsum_pairWeight, one_mul]

/-- Each absolute row is continuous; summable tails use one larger graph heat row. -/
theorem continuous_row (L : ℝ) (_hL : 0 ≤ L) (hentry : ∀ y z, |Λ y z| ≤ L) (x : V) :
    Continuous (fun t ↦ row G Λ t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := t + 1
  have hs := (summable_pairWeight G T x).mul_left (Real.exp T ^ 2 * L)
  have hc : Continuous (fun r : ℝ≥0 ↦ ∑' p : V × V,
      pairWeight G (min r T) x p * |Λ p.1 p.2|) := by
    apply continuous_tsum (fun p ↦
      (((G.continuous_heatTransitionKernel x p.1).comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const))).mul
        ((G.continuous_heatTransitionKernel x p.2).comp
          (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mul
            continuous_const) hs
    intro p r
    change ‖pairWeight G (min r T) x p * |Λ p.1 p.2|‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (pairWeight_nonneg G (min r T) x p)
      (abs_nonneg _))]
    change G.heatTransitionKernel ((min r T : ℝ≥0) : ℝ) x p.1 *
      G.heatTransitionKernel ((min r T : ℝ≥0) : ℝ) x p.2 * |Λ p.1 p.2| ≤ _
    calc
      _ ≤ (Real.exp T * G.heatTransitionKernel T x p.1) *
          (Real.exp T * G.heatTransitionKernel T x p.2) * L := by
        have hn (y : V) := G.heatTransitionKernel_nonneg _ (min r T).coe_nonneg x y
        have hT (y : V) : 0 ≤ Real.exp T * G.heatTransitionKernel T x y :=
          mul_nonneg (Real.exp_pos _).le (G.heatTransitionKernel_nonneg T T.coe_nonneg x y)
        have hb (y : V) := PicardLiteralBounds.transition_le_static G T _
          (min r T).coe_nonneg (show ((min r T : ℝ≥0) : ℝ) ≤ T by
            exact_mod_cast min_le_right r T) x y
        exact mul_le_mul (mul_le_mul (hb p.1) (hb p.2) (hn p.2) (hT p.1))
          (hentry p.1 p.2) (abs_nonneg _) (mul_nonneg (hT p.1) (hT p.2))
      _ = _ := by unfold pairWeight; ring
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with r hr
  rw [min_eq_left hr.le]
  rfl

/-- The extended supremum keeps the original definition, including empty vertex types. -/
def kernelENN (t : ℝ≥0) : ℝ≥0∞ := ⨆ x, ENNReal.ofReal (row G Λ t x)

/-- Finite entry bounds justify taking a real value of the extended supremum. -/
theorem kernelENN_le (L : ℝ) (hentry : ∀ y z, |Λ y z| ≤ L) (t : ℝ≥0) :
    kernelENN G Λ t ≤ ENNReal.ofReal L :=
  iSup_le (fun x ↦ ENNReal.ofReal_le_ofReal (row_le G Λ L hentry t x))

/-- The original absolute covariance kernel, extended to negative times by its time-zero value. -/
def kernel (r : ℝ) : ℝ := (kernelENN G Λ r.toNNReal).toReal

/-- Its values are nonnegative. -/
theorem kernel_nonneg (r : ℝ) : 0 ≤ kernel G Λ r := ENNReal.toReal_nonneg

/-- The finite graph bound holds for the genuine supremum kernel. -/
theorem kernel_le (L : ℝ) (hL : 0 ≤ L) (hentry : ∀ y z, |Λ y z| ≤ L) (r : ℝ) :
    kernel G Λ r ≤ L := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (kernelENN_le G Λ L hentry _)).trans_eq
    (ENNReal.toReal_ofReal hL)

/-- Each actual double spatial row is below the original supremum. -/
theorem row_le_kernel (L : ℝ) (hentry : ∀ y z, |Λ y z| ≤ L) (t : ℝ≥0) (x : V) :
    row G Λ t x ≤ kernel G Λ t := by
  have hfin : kernelENN G Λ t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (kernelENN_le G Λ L hentry t)
  rw [kernel, Real.toNNReal_coe]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (le_iSup (fun x ↦ ENNReal.ofReal (row G Λ t x)) x)

/-- An arbitrary supremum of continuous rows is lower semicontinuous before
conversion to its finite real value. No measurable spatial supremum is presumed. -/
theorem measurable_kernel (L : ℝ) (hL : 0 ≤ L) (hentry : ∀ y z, |Λ y z| ≤ L) :
    Measurable (kernel G Λ) := by
  have hm : Measurable (kernelENN G Λ) :=
    (lowerSemicontinuous_iSup (fun x ↦
      (ENNReal.continuous_ofReal.comp (continuous_row G Λ L hL hentry x))
        |>.lowerSemicontinuous)).measurable
  exact hm.ennreal_toReal.comp continuous_real_toNNReal.measurable

/-- Local integrability follows from the discharged graph bound. -/
theorem integrableOn_kernel (L : ℝ) (hL : 0 ≤ L) (hentry : ∀ y z, |Λ y z| ≤ L)
    (t : ℝ) : IntegrableOn (kernel G Λ) (Ioc 0 t) := by
  apply (integrableOn_const (C := L) (measure_Ioc_lt_top.ne)).mono'
    (measurable_kernel G Λ L hL hentry).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r ↦ by
    change ‖kernel G Λ r‖ ≤ L
    rw [Real.norm_of_nonneg (kernel_nonneg G Λ r)]
    exact kernel_le G Λ L hL hentry r)

/-- The exponentially weighted integral is finite for every positive rate. -/
theorem integrable_laplace (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hentry : ∀ y z, |Λ y z| ≤ L) :
    IntegrableOn (fun r ↦ Real.exp (-ρ * r) * kernel G Λ r) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hρ) 0).mul_const L).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_kernel G Λ L hL hentry)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun r ↦ by
    change ‖Real.exp (-ρ * r) * kernel G Λ r‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (kernel_nonneg G Λ r))]
    exact mul_le_mul_of_nonneg_left (kernel_le G Λ L hL hentry r) (Real.exp_pos _).le)

end PAM.HeatAbsoluteCovariance
