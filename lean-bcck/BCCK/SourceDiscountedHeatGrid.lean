module
public import BCCK.SourceHuntProperAssociation
public import BCCK.MarkovPastProduct
public import BCCK.FiniteSupermartingaleHit

/-! # Actual discounted heat supermartingales on finite path grids -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceDiscountedHeatGrid

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)

/-- Positive-time grid observations start at δ and have step h. -/
def gridTime (δ h : ℝ≥0) (j : ℕ) : ℝ≥0 := δ + j*h

/-- The original filtration read only on the grid, without independence assumptions. -/
def gridFiltration (δ h : ℝ≥0) : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq j := d.filtration (gridTime δ h j)
  mono' := fun i j hij ↦ d.filtration.mono (show δ+(i:ℝ≥0)*h ≤ δ+(j:ℝ≥0)*h from
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (show (0:ℝ≥0) ≤ h from zero_le)) δ)
  le' j := d.filtration.le (gridTime δ h j)

private theorem gridTime_succ (δ h : ℝ≥0) (j : ℕ) :
    gridTime δ h (j+1) = gridTime δ h j+h := by
  simp only [gridTime,Nat.cast_add,Nat.cast_one]
  ring

variable (hadapt : Adapted d.filtration d.path)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)

include k hadapt hsmp in
/-- A bounded nonnegative test with an original one-step excessive inequality
makes its actual discounted grid evaluations a nonnegative supermartingale. -/
theorem supermartingale (δ h : ℝ≥0) (hδ : 0 < δ) (hh : 0 < h) (x : X)
    (g : X → ℝ) (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1)
    (he : ∀ᵐ y ∂μ, Real.exp (-(h:ℝ)) * (∫ z, p h y z * g z ∂μ) ≤ g y) :
    Supermartingale (fun (j : ℕ) ω ↦ Real.exp (-(h:ℝ)*j) * g (d.path (gridTime δ h j) ω))
      (gridFiltration μ p d δ h) (d.law x) := by
  let : ∀ y, IsProbabilityMeasure (d.law y) := d.probability
  let t := gridTime δ h
  have ht (j : ℕ) : 0 < t j := add_pos_of_pos_of_nonneg hδ (by positivity)
  have hgb (y : X) : ‖g y‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (h0 y)]; exact h1 y
  apply supermartingale_nat
  · intro j
    exact (measurable_const.mul (hg.comp (hadapt (t j)))).stronglyMeasurable
  · intro j
    apply Integrable.of_bound
      ((measurable_const.mul (hg.comp (d.measurable_path (t j)))).aestronglyMeasurable) (Real.exp (-(h:ℝ)*j))
    exact Eventually.of_forall (fun ω ↦ by
      change ‖Real.exp (-(h:ℝ)*j) * g (d.path (t j) ω)‖ ≤ Real.exp (-(h:ℝ)*j)
      rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_pos _).le).trans_eq (mul_one _))
  intro j
  change (d.law x)[(fun ω ↦ Real.exp (-(h:ℝ)*((j+1 : ℕ) : ℝ)) * g (d.path (t (j+1)) ω)) |
      d.filtration (t j)] ≤ᵐ[d.law x] fun ω ↦ Real.exp (-(h:ℝ)*j) * g (d.path (t j) ω)
  rw [Nat.cast_add,Nat.cast_one,show t (j+1) = t j+h from gridTime_succ δ h j]
  have hs := (MarkovPastProduct.conditional d.law d.filtration d.path hsmp x (t j) h hh g hg 1
    zero_le_one hgb).2
  have hc := condExp_smul (μ := d.law x) (Real.exp (-(h:ℝ)*(j+1)))
    (fun ω ↦ g (d.path (t j+h) ω)) (d.filtration (t j))
  have hm := SourceHuntProperAssociation.map_absolutelyContinuous μ p k d (t j) (ht j) x
  have hu := ae_of_ae_map (d.measurable_path (t j)).aemeasurable (hm.ae_le he)
  filter_upwards [hs,hc,hu] with ω hs hc hu
  change (d.law x)[Real.exp (-(h:ℝ)*(j+1)) • (fun a ↦ g (d.path (t j+h) a)) |
    d.filtration (t j)] ω ≤ Real.exp (-(h:ℝ)*j) * g (d.path (t j) ω)
  rw [hc,Pi.smul_apply,smul_eq_mul,hs,
    SourceHuntProperAssociation.integral_eq_heat μ p k d h hh (d.path (t j) ω) g hg,
    show -(h:ℝ)*(j+1) = -(h:ℝ)*j + -(h:ℝ) by ring,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

include k hadapt hsmp in
/-- Every original finite grid hit is bounded by its discounted initial expectation. -/
theorem grid_hit_le (δ h : ℝ≥0) (hδ : 0 < δ) (hh : 0 < h) (x : X) (N : ℕ)
    (g : X → ℝ) (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1)
    (he : ∀ᵐ y ∂μ, Real.exp (-(h:ℝ)) * (∫ z, p h y z * g z ∂μ) ≤ g y)
    (U : Set X) (hU : ∀ᵐ y ∂μ, y ∈ U → 1 ≤ g y) :
    Real.exp (-(h:ℝ)*N) * (d.law x).real
      {ω | ∃ j ≤ N, d.path (gridTime δ h j) ω ∈ U} ≤
      ∫ ω, g (d.path δ ω) ∂d.law x := by
  let : IsProbabilityMeasure (d.law x) := d.probability x
  let t := gridTime δ h
  let F := fun (j : ℕ) ω ↦ Real.exp (-(h:ℝ)*j) * g (d.path (t j) ω)
  let b := Real.exp (-(h:ℝ)*N)
  have hbnd := FiniteSupermartingaleHit.measure_hit_le
    (supermartingale μ p k d hadapt hsmp δ h hδ hh x g hg h0 h1 he)
    (fun j ω ↦ mul_nonneg (Real.exp_pos _).le (h0 _)) N b
  have ht (j : ℕ) : 0 < t j := add_pos_of_pos_of_nonneg hδ (by positivity)
  have hgU (j : ℕ) : ∀ᵐ ω ∂d.law x, d.path (t j) ω ∈ U → 1 ≤ g (d.path (t j) ω) :=
    ae_of_ae_map (d.measurable_path (t j)).aemeasurable
      ((SourceHuntProperAssociation.map_absolutelyContinuous μ p k d (t j) (ht j) x).ae_le hU)
  have hall := ae_all_iff.mpr hgU
  have hm : (d.law x) {ω | ∃ j ≤ N, d.path (t j) ω ∈ U} ≤ (d.law x) {ω | ∃ j ≤ N, b ≤ F j ω} := by
    apply measure_mono_ae
    filter_upwards [hall] with ω hω hhit
    obtain ⟨j,hj,hjU⟩ := hhit
    refine ⟨j,hj,?_⟩
    have hji : (j:ℝ) ≤ N := Nat.cast_le.mpr hj
    have hb : b ≤ Real.exp (-(h:ℝ)*j) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hji (neg_nonpos.mpr h.coe_nonneg))
    exact hb.trans (le_mul_of_one_le_right (Real.exp_pos _).le (hω j hjU))
  have hreal := ENNReal.toReal_mono (measure_ne_top (d.law x) _) hm
  apply (mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le).trans
  change b * (d.law x).real {ω | ∃ j ≤ N, b ≤ F j ω} ≤ ∫ ω, g (d.path δ ω) ∂d.law x
  simpa only [F,gridTime,Nat.cast_zero,mul_zero,add_zero,Real.exp_zero,one_mul,zero_mul,b,t] using hbnd

end BCCK.SourceDiscountedHeatGrid
