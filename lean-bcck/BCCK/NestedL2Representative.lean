module

public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Joint physical representatives of elementary nested L² fields

A simple time function valued in original spatial L² has a genuine jointly
measurable scalar representative. This is a concrete first step toward the
source's nested/product L² identification; no full isomorphism is claimed here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.NestedL2Representative

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (ν : Measure T) (μ : Measure X) [SFinite ν] [SFinite μ]

/-- The actual scalar spatial representative of an elementary L²-valued time field. -/
def physical (G : SimpleFunc T (Lp ℝ 2 μ)) (p : T × X) : ℝ := (G p.1) p.2

omit [SFinite μ] in
/-- Finite-valued time dependence makes these original representatives jointly measurable. -/
theorem measurable_physical (G : SimpleFunc T (Lp ℝ 2 μ)) : Measurable (physical μ G) := by
  classical
  have he : physical μ G = fun p : T × X ↦
      ∑ a ∈ G.range, if G p.1 = a then a p.2 else 0 := by
    funext p
    symm
    rw [Finset.sum_eq_single (G p.1)]
    · simp [physical]
    · intro a _ ha
      exact ite_eq_right (Ne.symm ha)
    · intro h
      exact (h (G.mem_range_self p.1)).elim
  rw [he]
  apply Finset.measurable_sum
  intro a _
  apply Measurable.ite
    ((G.measurableSet_fiber a).preimage measurable_fst)
    ((Lp.stronglyMeasurable a).measurable.comp measurable_snd) measurable_const

omit [SFinite μ] in
/-- The spatial section has exactly the squared norm of its original L² value. -/
theorem integral_square_section (G : SimpleFunc T (Lp ℝ 2 μ)) (t : T) :
    (∫ x, physical μ G (t, x) ^ 2 ∂μ) = ‖G t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by simp only [physical, pow_two])

omit [SFinite ν] in
/-- Tonelli preserves the original nested squared energy, including potential infinity. -/
theorem lintegral_square (G : SimpleFunc T (Lp ℝ 2 μ)) :
    (∫⁻ p : T × X, ENNReal.ofReal (physical μ G p ^ 2) ∂ν.prod μ) =
      ∫⁻ t, ENNReal.ofReal (‖G t‖ ^ 2) ∂ν := by
  rw [lintegral_prod _ ((measurable_physical μ G).pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro t
  have hi := (Lp.memLp (G t)).integrable_sq
  change (∫⁻ x, ENNReal.ofReal ((G t) x ^ 2) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ((G t) x)))]
  exact congrArg ENNReal.ofReal (by simpa only [physical] using integral_square_section μ G t)

omit [SFinite ν] in
/-- A genuinely square-integrable elementary nested field has a scalar product-L² representative. -/
theorem memLp_physical (G : SimpleFunc T (Lp ℝ 2 μ)) (hG : MemLp G 2 ν) :
    MemLp (physical μ G) 2 (ν.prod μ) := by
  apply (memLp_two_iff_integrable_sq (measurable_physical μ G).aestronglyMeasurable).mpr
  refine ⟨((measurable_physical μ G).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun p ↦ sq_nonneg (physical μ G p))), lintegral_square ν μ G]
  have hi := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun t ↦ sq_nonneg ‖G t‖))).mp hi.hasFiniteIntegral

/-- The actual scalar product-L² value of a square-integrable elementary time field. -/
def realize (G : SimpleFunc T (Lp ℝ 2 μ)) (hG : MemLp G 2 ν) : Lp ℝ 2 (ν.prod μ) :=
  (memLp_physical ν μ G hG).toLp (physical μ G)

omit [SFinite ν] in
/-- Its chosen product representative is the actual jointly measurable elementary field a.e. -/
theorem realize_ae (G : SimpleFunc T (Lp ℝ 2 μ)) (hG : MemLp G 2 ν) :
    (realize ν μ G hG : T × X → ℝ) =ᵐ[ν.prod μ] physical μ G :=
  (memLp_physical ν μ G hG).coeFn_toLp

/-- Exact physical product energy of the constructed elementary representative. -/
theorem norm_realize_sq (G : SimpleFunc T (Lp ℝ 2 μ)) (hG : MemLp G 2 ν) :
    ‖realize ν μ G hG‖ ^ 2 = ∫ t, ‖G t‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ p, physical μ G p ^ 2 ∂ν.prod μ := by
      apply integral_congr_ae
      filter_upwards [realize_ae ν μ G hG] with p hp
      rw [hp]
      ring
    _ = ∫ t, ∫ x, physical μ G (t, x) ^ 2 ∂μ ∂ν :=
      integral_prod _ (memLp_physical ν μ G hG).integrable_sq
    _ = _ := by simp_rw [integral_square_section μ G]

/-- Elementary nested and product L² norms are exactly equal on the original measures. -/
theorem norm_realize (G : SimpleFunc T (Lp ℝ 2 μ)) (hG : MemLp G 2 ν) :
    ‖realize ν μ G hG‖ = ‖hG.toLp G‖ := by
  have he : ‖hG.toLp G‖ ^ 2 = ∫ t, ‖G t‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  have hp := norm_realize_sq ν μ G hG
  nlinarith [norm_nonneg (realize ν μ G hG), norm_nonneg (hG.toLp G)]

omit [SFinite ν] in
/-- Addition of the scalar representatives is valid a.e. on the actual product measure. -/
theorem physical_add_ae (G J : SimpleFunc T (Lp ℝ 2 μ)) :
    physical μ (G + J) =ᵐ[ν.prod μ] physical μ G + physical μ J := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_physical μ (G + J))
    ((measurable_physical μ G).add (measurable_physical μ J)))).mpr
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [Lp.coeFn_add (G t) (J t)] with x hx
  simpa only [physical, FunLike.coe_add, Pi.add_apply] using hx

omit [SFinite ν] in
/-- Scalar multiplication of the representatives holds a.e. without a point-evaluation map. -/
theorem physical_smul_ae (c : ℝ) (G : SimpleFunc T (Lp ℝ 2 μ)) :
    physical μ (c • G) =ᵐ[ν.prod μ] c • physical μ G := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_physical μ (c • G))
    ((measurable_physical μ G).const_smul c))).mpr
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [Lp.coeFn_smul c (G t)] with x hx
  simpa only [physical, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hx

end BCCK.NestedL2Representative
