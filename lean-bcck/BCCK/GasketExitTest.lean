module
public import BCCK.GasketUniformCutoff
public import BCCK.GasketResolventUniform
public import BCCK.GasketSmallResolventMarkov

/-! # A uniform bounded generator test for exit from an intrinsic ball -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketExitTest
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation
open GasketHeatPointEvaluation GasketEnergyHilbert

local notation "μ" => normalized
local notation "E" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "j" => GasketEnergyHilbert.inclusion
local notation "Q" => ClosedFormYosidaResolvent.small GasketEnergyHilbert.inclusion
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "R" => GasketUniformCutoff.radius

theorem exists_form_cutoff (x : Space) :
    ∃ u : Domain, E u u ≤ 147 ∧ (∀ y, evaluation y u ∈ Icc (0:ℝ) 1) ∧
      evaluation x u = 1 ∧ ∀ y ∉ GasketBallVolume.ball x R, evaluation y u = 0 := by
  obtain ⟨f,hf,hE,hval,hx,hs⟩ := GasketUniformCutoff.exists_unit_cutoff x
  let : IsFiniteMeasureOnCompacts μ := GasketEnergyDensity.finiteOnCompacts
  have hm : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport hf
  have he : GasketInfiniteEnergy.energy f < ∞ := hE.trans_lt ENNReal.ofReal_lt_top
  let u : Domain := (⟨hm.toLp f,⟨f,hm,f.continuous,he,rfl⟩⟩ : GasketEnergyLinearDomain.submodule)
  have hv : GasketRegularDirichletForm.values u = f :=
    GasketRegularDirichletForm.values_of_representative f f.continuous hm he
  have hev (y : Space) : evaluation y u = f y := (eval_eq_values y u).trans (congrFun hv y)
  refine ⟨u,?_,fun y ↦ hev y ▸ hval y,(hev x).trans hx,?_⟩
  · have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rw [GasketRegularDirichletForm.diagonal,hv]
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 147)] at hh
    exact hh
  · intro y hy
    rw [hev]
    by_contra h
    exact hy (hs h)

theorem interval_of_ae (u : Domain)
    (h : ∀ᵐ y ∂μ, (j u : Space → ℝ) y ∈ Icc (0:ℝ) 1) (x : Space) :
    evaluation x u ∈ Icc (0:ℝ) 1 := by
  let : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos
  have he := (h.and (evaluation_ae u)).mono (fun y ⟨hy,hEq⟩ ↦ hEq ▸ hy)
  have hc : Continuous (fun y ↦ evaluation y u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp continuous_evaluation
  have hs : IsClosed {y : Space | evaluation y u ∈ Icc (0:ℝ) 1} :=
    isClosed_Icc.preimage hc
  have hd := Measure.dense_of_ae he
  have hx := closure_minimal (Subset.refl _) hs (hd x)
  exact hx

/-- At unit scale the bounded trace of the generator is uniform over all centers. -/
theorem exists_exit_test :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space, ∃ v : Domain,
      (∀ y, evaluation y v ∈ Icc (0:ℝ) 1) ∧
      7/8 ≤ evaluation x v ∧ (∀ y ∉ GasketBallVolume.ball x R, evaluation y v ≤ 1/8) ∧
      ∀ t : ℝ≥0, ∀ y : Space, ‖evaluation y (formAction S t v)-evaluation y v‖ ≤ C*(t:ℝ) := by
  obtain ⟨δ,hδ,hδ₁,hApprox⟩ :=
    GasketResolventUniform.uniform_profile_approximation 147 (1/8) (by norm_num) (by norm_num)
  refine ⟨δ⁻¹,inv_pos.mpr hδ,fun x ↦ ?_⟩
  obtain ⟨u,hE,hval,hx,hout⟩ := exists_form_cutoff x
  obtain ⟨v,hv,hclose⟩ := hApprox u hE
  have hAE : ∀ᵐ y ∂μ, (j u : Space → ℝ) y ∈ Icc (0:ℝ) 1 :=
    (evaluation_ae u).mono (fun y hy ↦ hy.symm ▸ hval y)
  have hvRange : ∀ y, evaluation y v ∈ Icc (0:ℝ) 1 := by
    apply interval_of_ae
    rw [hv]
    exact GasketSmallResolventMarkov.unit_interval δ hδ hδ₁ (j u) hAE
  refine ⟨v,hvRange,?_,?_,?_⟩
  · have h := (abs_sub_lt_iff.mp (hclose x)).2
    rw [hx] at h
    linarith
  · intro y hy
    have h := (abs_sub_lt_iff.mp (hclose y)).1
    rw [hout y hy,sub_zero] at h
    exact h.le
  · let w : Domain := δ⁻¹ • (v-u)
    have hw : ClosedFormAssociation.WeakGraph j (j v) (j w) := by
      have h := ClosedFormYosidaResolvent.small_weakGraph j
        GasketEnergyHilbert.ambient_norm_le δ hδ hδ₁ (j u)
      rw [← hv] at h
      simpa only [w,map_smul,map_sub] using h
    have hb (y : Space) : ‖evaluation y w‖ ≤ δ⁻¹ := by
      rw [show evaluation y w = δ⁻¹*(evaluation y v-evaluation y u) from by
        simp only [w,map_smul,map_sub,smul_eq_mul],Real.norm_eq_abs,abs_mul,
        abs_of_pos (inv_pos.mpr hδ)]
      apply mul_le_of_le_one_right (inv_nonneg.mpr hδ.le)
      rcases hval y with ⟨h0,h1⟩
      rcases hvRange y with ⟨g0,g1⟩
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    exact GasketHeatDynkin.displacement_le v w hw δ⁻¹ hb

end BCCK.GasketExitTest
