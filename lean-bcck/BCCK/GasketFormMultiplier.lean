module
public import BCCK.BoundedRealL2Multiplier
public import BCCK.GasketResolventUniform
public import BCCK.GasketEnergyProducts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounded finite-energy multipliers on the gasket form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketFormMultiplier
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketHeatEvaluation GasketRegularDirichletForm

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => GasketInfiniteEnergy.energy

theorem profile_bounded (u : Domain) : ∃ A : ℝ, ∀ x, |values u x| ≤ A := by
  obtain ⟨c,C,hc,_,h⟩ := GasketBallVolume.ahlfors
  refine ⟨‖j u‖ / Real.sqrt c + coefficient 1 *
    Real.sqrt (ClosedFormAssociation.energy j u u), fun x ↦ ?_⟩
  have hx : c ≤ (μ).real (GasketBallVolume.ball x 1) := by
    have h' := (h x 1 zero_lt_one).1
    rw [Real.one_rpow,mul_one] at h'
    exact (ENNReal.toReal_ofReal hc.le) ▸
      ENNReal.toReal_mono (ball_finite x 1 zero_lt_one) h'
  exact (GasketResolventUniform.eval_bound 1 zero_lt_one x u).trans
    (add_le_add_left (div_le_div_of_nonneg_left (norm_nonneg _)
      (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt hx)) _)

private theorem clipped_exp_bound {C : ℝ} (hC : 0 ≤ C) (a b : ℝ) :
    |Real.exp (min (max a (-C)) C) - Real.exp (min (max b (-C)) C)| ≤
      Real.exp C * |a-b| := by
  have hm (r : ℝ) : min (max r (-C)) C ∈ Icc (-C) C :=
    ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (s := Icc (-C) C) (C := Real.exp C)
    (fun r _ ↦ Real.differentiable_exp r)
    (fun r hr ↦ by
      rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos r)]
      exact Real.exp_le_exp.mpr hr.2)
    (convex_Icc _ _) (hm b) (hm a)
  simp only [Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos C).le)
  exact ((abs_min_sub_min_le_max (max a (-C)) C (max b (-C)) C).trans
    (by rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)])).trans
      (abs_max_sub_max_le_abs a b (-C))

theorem energy_exp_finite (f : Space → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) (hf : E f < ∞) : E (fun x ↦ Real.exp (f x)) < ∞ := by
  let k := Real.exp C
  let χ := fun a : ℝ ↦ Real.exp (min (max a (-C)) C) / k
  have hk : 0 < k := Real.exp_pos _
  have hχ (a b : ℝ) : |χ a-χ b| ≤ |a-b| := by
    change |(_ / k) - (_ / k)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_comm]
    exact clipped_exp_bound hC a b
  have hEq : (fun x ↦ Real.exp (f x)) = k • (χ ∘ f) := by
    funext x
    obtain ⟨h1,h2⟩ := abs_le.mp (hb x)
    change _ = k * (Real.exp (min (max (f x) (-C)) C) / k)
    rw [max_eq_left h1,min_eq_left h2,mul_div_cancel₀ _ hk.ne']
  rw [hEq,GasketInfiniteEnergyQuadratic.energy_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((GasketInfiniteEnergy.energy_contraction χ hχ f).trans_lt hf)

variable (a : Space → ℝ) (ha : Continuous a) (C : ℝ) (hC : 0 ≤ C)
  (hb : ∀ x, |a x| ≤ C)

local notation "W" => BoundedRealL2Multiplier.operator μ a ha.measurable C hC hb

theorem mul_mem_domain (he : E a < ∞) (u : Domain) :
    W (j u) ∈ GasketInfiniteEnergyDomain.domain := by
  have hm : MemLp (fun x ↦ a x * j u x) 2 μ := BoundedRealL2Multiplier.memLp μ a ha.measurable C hC hb (j u)
  obtain ⟨hu,huc,hue,huj⟩ :=
    GasketInfiniteEnergyDomain.representative_spec (toSubmodule u)
  change Continuous (values u) at huc
  change E (values u) < ∞ at hue
  have hm' : MemLp (a * values u) 2 μ := MemLp.ae_eq
    (by
      filter_upwards [evaluation_ae u] with x hx
      exact congrArg (a x * ·) hx) hm
  have hL : hm'.toLp (a * values u) = W (j u) := by
    apply Lp.ext
    filter_upwards [hm'.coeFn_toLp,BoundedRealL2Multiplier.operator_ae μ a ha.measurable
      C hC hb (j u),evaluation_ae u] with x hx hy hz
    rw [hx,hy,hz]
    rfl
  obtain ⟨A,hA⟩ := profile_bounded u
  have hE : E (a * values u) < ∞ :=
    (GasketEnergyProducts.energy_product a (values u) C A hb hA).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hue,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top he⟩))
  exact ⟨a * values u,hm',ha.mul huc,hE,hL⟩

/-- A bounded continuous multiplier of finite extended energy preserves the actual form domain. -/
def act (he : E a < ∞) (u : Domain) : Domain :=
  ⟨W (j u),mul_mem_domain a ha C hC hb he u⟩

theorem inclusion_act (he : E a < ∞) (u : Domain) :
    j (act a ha C hC hb he u) = W (j u) := rfl

theorem values_act (he : E a < ∞) (u : Domain) :
    values (act a ha C hC hb he u) = a * values u := by
  let v := act a ha C hC hb he u
  change values v = _
  let : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos
  have hc (q : Domain) : Continuous (values q) :=
    (GasketInfiniteEnergyDomain.representative_spec (toSubmodule q)).choose_spec.1
  have hae : values v =ᵐ[μ] a * values u := by
    have hv := evaluation_ae v
    rw [inclusion_act a ha C hC hb he u] at hv
    filter_upwards [hv,BoundedRealL2Multiplier.operator_ae μ a ha.measurable C hC hb (j u),
      evaluation_ae u] with x hx hy hz
    change evaluation x v = a x * evaluation x u
    rw [← hx,hy,hz]
  exact Measure.eq_of_ae_eq hae (hc v) (ha.mul (hc u))

end BCCK.GasketFormMultiplier
