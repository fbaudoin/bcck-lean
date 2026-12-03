module
public import BCCK.GasketRegularDirichletForm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positivity and the recurrence argument for original gasket form resolvents -/

@[expose] public section
open Filter Function MeasureTheory
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.GasketResolventRecurrence
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketRegularDirichletForm GasketInfiniteEnergyDomain

local notation "ν" => normalized
local notation "D" => Domain
local notation "H" => Lp ℝ (2:ℝ≥0∞) ν
local notation "J" => inclusion
local notation "𝓔" => ClosedFormAssociation.energy J

/-- The actual canonical continuous representative agrees with the ambient class. -/
theorem ambient_ae (u : D) : (J u : Space → ℝ) =ᵐ[ν] values u := by
  obtain ⟨h,_,_,he⟩ := representative_spec (toSubmodule u)
  change h.toLp (values u) = J u at he
  rw [← he]
  exact h.coeFn_toLp

theorem inner_profile (f : H) (u : D) :
    inner ℝ f (J u) = ∫ x, f x * values u x ∂ν := by
  simp only [L2.inner_def, Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [ambient_ae u] with x hx
  rw [hx]

theorem inner_profiles (u v : D) :
    inner ℝ (J u) (J v) = ∫ x, values u x * values v x ∂ν := by
  rw [inner_profile]
  apply integral_congr_ae
  filter_upwards [ambient_ae u] with x hx
  rw [hx]

private theorem energy_mesh (u v : D) :
    𝓔 u v = GasketBilinearEnergy.form (toSubmodule u) (toSubmodule v) := original_energy u v

private theorem energy_sub_self (u v : D) :
    𝓔 (u-v) (u-v) = 𝓔 u u - 2 * 𝓔 v u + 𝓔 v v := by
  simp only [energy_mesh, map_sub, LinearMap.sub_apply]
  rw [GasketBilinearEnergy.symmetric (toSubmodule u) (toSubmodule v)]
  ring

/-- A nonnegative right-hand side of the shifted weak equation has a nonnegative
canonical continuous representative. -/
theorem nonnegative_of_weak (δ : ℝ) (hδ : 0 ≤ δ) (f : H)
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (u : D)
    (hweak : ∀ v : D, δ * 𝓔 u v + inner ℝ (J u) (J v) = inner ℝ f (J v)) :
    ∀ x, 0 ≤ values u x := by
  let χ : ℝ → ℝ := abs
  have hχ : LipschitzWith 1 χ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [χ,Real.dist_eq,NNReal.coe_one,one_mul] using abs_abs_sub_abs_le_abs_sub a b
  have h0 : χ 0 = 0 := abs_zero
  let v : D := GasketEnergyMarkov.contract χ hχ h0 u
  have hv (x : Space) : values v x = |values u x| :=
    congrFun (GasketEnergyMarkov.profile_contract χ hχ h0 u) x
  have hE : 𝓔 v v ≤ 𝓔 u u := GasketEnergyMarkov.contraction_energy χ hχ h0 u
  have hnorm : inner ℝ (J v) (J v) = inner ℝ (J u) (J u) := by
    rw [inner_profiles,inner_profiles]
    congr 1
    funext x
    rw [hv,← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
  have hfu : inner ℝ f (J u) ≤ inner ℝ f (J v) := by
    rw [inner_profile,inner_profile]
    have gi (w : D) : Integrable (fun x ↦ f x * values w x) ν := by
      obtain ⟨hm,_,_,_⟩ := representative_spec (toSubmodule w)
      exact (Lp.memLp f).integrable_mul hm
    exact integral_mono_ae (gi u) (gi v) (hf.mono fun x hx ↦
      mul_le_mul_of_nonneg_left (by rw [hv]; exact le_abs_self _) hx)
  have hsum : δ * 𝓔 (v-u) (v-u) + inner ℝ (J (v-u)) (J (v-u)) ≤ 0 := by
    have hs : inner ℝ (J v) (J u) = inner ℝ (J u) (J v) := real_inner_comm _ _
    rw [energy_sub_self,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs,hnorm]
    have hdiag := hweak u
    have hcross := hweak v
    have hdE := mul_le_mul_of_nonneg_left hE hδ
    nlinarith
  have hz : inner ℝ (J (v-u)) (J (v-u)) = 0 :=
    le_antisymm ((le_add_of_nonneg_left (mul_nonneg hδ (nonnegative _))).trans hsum)
      real_inner_self_nonneg
  have heq : v = u := by
    apply sub_eq_zero.mp
    apply inclusion_injective
    rw [GasketEnergyHilbert.inclusion.map_zero]
    exact inner_self_eq_zero.mp hz
  intro x
  have h := hv x
  rw [heq] at h
  rw [h]
  exact abs_nonneg _

private theorem variational_difference (δ : ℝ) (f : H) (u v : D)
    (hweak : ∀ w : D, δ * 𝓔 u w + inner ℝ (J u) (J w) = inner ℝ f (J w)) :
    (δ * 𝓔 v v + ‖J v-f‖^2) - (δ * 𝓔 u u + ‖J u-f‖^2) =
      δ * 𝓔 (v-u) (v-u) + ‖J (v-u)‖^2 := by
  have hfu : inner ℝ (J u) f = inner ℝ f (J u) := real_inner_comm _ _
  have hfv : inner ℝ (J v) f = inner ℝ f (J v) := real_inner_comm _ _
  have huv : inner ℝ (J v) (J u) = inner ℝ (J u) (J v) := real_inner_comm _ _
  rw [norm_sub_sq_real,norm_sub_sq_real,energy_sub_self,map_sub,norm_sub_sq_real,hfu,hfv,huv]
  have h₁ := hweak u
  rw [real_inner_self_eq_norm_sq] at h₁
  have h₂ := hweak v
  nlinarith

/-- The unit interval is preserved by the shifted weak equation. -/
theorem unit_interval_of_weak (δ : ℝ) (hδ : 0 ≤ δ) (f : H)
    (hf : ∀ᵐ x ∂ν, f x ∈ Set.Icc 0 1) (u : D)
    (hweak : ∀ v : D, δ * 𝓔 u v + inner ℝ (J u) (J v) = inner ℝ f (J v)) :
    ∀ x, values u x ∈ Set.Icc 0 1 := by
  let χ (x : ℝ) := max 0 (min x 1)
  have hχ : LipschitzWith 1 χ :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const 1).const_max 0
  have h0 : χ 0 = 0 := by norm_num [χ]
  let v := GasketEnergyMarkov.contract χ hχ h0 u
  have hv (x : Space) : values v x = χ (values u x) :=
    congrFun (GasketEnergyMarkov.profile_contract χ hχ h0 u) x
  have hE := GasketEnergyMarkov.contraction_energy χ hχ h0 u
  have hL : ‖J v-f‖ ≤ ‖J u-f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf,ambient_ae u,ambient_ae v,Lp.coeFn_sub (J u) f,Lp.coeFn_sub (J v) f]
      with x hx hu hv' hdiff hdiff'
    have hfix : χ (f x) = f x := by
      simp [χ,min_eq_left hx.2,max_eq_right hx.1]
    have h := hχ.dist_le_mul (values u x) (f x)
    rw [hdiff,hdiff']
    change ‖(J v) x - f x‖ ≤ ‖(J u) x - f x‖
    rw [hu,hv',hv]
    simpa only [hfix,NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs] using h
  have hL' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hL
  have hΔ := variational_difference δ f u v hweak
  have hle := mul_le_mul_of_nonneg_left hE hδ
  have hz : ‖J (v-u)‖^2 ≤ 0 := by
    have hpos := mul_nonneg hδ (nonnegative (v-u))
    linarith
  have hsame : v = u := by
    apply sub_eq_zero.mp
    apply inclusion_injective
    rw [GasketEnergyHilbert.inclusion.map_zero]
    have hn : ‖J (v-u)‖^2 = 0 := le_antisymm hz (sq_nonneg _)
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hn)
  intro x
  rw [← hsame,hv]
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

private theorem energy_polynomial (u v : D) (t : ℝ) :
    0 ≤ t^2 * 𝓔 v v + 2*t*𝓔 u v + 𝓔 u u := by
  have h := nonnegative (u + t • v)
  simp only [energy_mesh,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h ⊢
  rw [GasketBilinearEnergy.symmetric (toSubmodule v) (toSubmodule u)] at h
  nlinarith

/-- Cauchy--Schwarz holds for the real unshifted gasket energy. -/
theorem energy_abs_le (u v : D) : |𝓔 u v| ≤ Real.sqrt (𝓔 u u * 𝓔 v v) := by
  apply Real.abs_le_sqrt
  set A := 𝓔 u u
  set B := 𝓔 v v
  set C := 𝓔 u v
  have hp (t : ℝ) : 0 ≤ t^2*B+2*t*C+A := energy_polynomial u v t
  have hB : 0 ≤ B := nonnegative v
  by_cases hz : B = 0
  · rw [hz,mul_zero]
    by_contra hc
    have hC : C ≠ 0 := by
      intro he
      apply hc
      rw [he,zero_pow (by norm_num : (2:ℕ)≠0)]
    let t := -(A+1)/(2*C)
    have ht : 2*t*C = -(A+1) := by dsimp [t]; field_simp
    have hh := hp t
    rw [hz,mul_zero,zero_add,ht] at hh
    linarith
  · let t := -C/B
    have ht : B*(t^2*B+2*t*C+A) = A*B-C^2 := by
      dsimp [t]
      field_simp
      ring
    exact sub_nonneg.mp (ht ▸ mul_nonneg hB (hp t))

private theorem continuous_values (u : D) : Continuous (values u) :=
  (representative_spec (toSubmodule u)).choose_spec.1

private theorem integrable_mul_values (f : H) (u : D) :
    Integrable (fun x ↦ f x * values u x) ν := by
  obtain ⟨hm,_,_,_⟩ := representative_spec (toSubmodule u)
  exact (Lp.memLp f).integrable_mul hm

private theorem integral_mul_cutoffs (φ : ℕ → D)
    (hφR : ∀ n x, values (φ n) x ∈ Set.Icc 0 1)
    (hφ1 : ∀ x, ∀ᶠ n in atTop, values (φ n) x = 1)
    (h : Space → ℝ) (hh : Integrable h ν) :
    Tendsto (fun n ↦ ∫ x, h x * values (φ n) x ∂ν) atTop (𝓝 (∫ x, h x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
  · intro n
    exact hh.aestronglyMeasurable.mul (continuous_values (φ n)).aestronglyMeasurable
  · exact hh.norm
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_eq_abs (values (φ n) x),abs_of_nonneg (hφR n x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφR n x).2
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ1 x] with n hn
    simp [hn]

/-- Nonnegative integrable data keep their full mass under any positive shifted
weak resolvent of the actual form. Integrability of the output follows from the
same calculation and the recurrent cutoffs. -/
theorem mass_of_weak (δ : ℝ) (hδ : 0 ≤ δ) (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf₁ : Integrable (f : Space → ℝ) ν) (u : D)
    (hweak : ∀ v : D, δ * 𝓔 u v + inner ℝ (J u) (J v) = inner ℝ f (J v)) :
    Integrable (values u) ν ∧ (∫ x, values u x ∂ν) = ∫ x, f x ∂ν := by
  have hu := nonnegative_of_weak δ hδ f hf u hweak
  obtain ⟨φ,_,hφR,hφ1,hφE⟩ := recurrent_cutoffs
  have hbound : Tendsto (fun n ↦ Real.sqrt (𝓔 u u * 𝓔 (φ n) (φ n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ 𝓔 u u * 𝓔 (φ n) (φ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφE.const_mul (𝓔 u u)
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
  have hE : Tendsto (fun n ↦ 𝓔 u (φ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ energy_abs_le u (φ n)) hbound
  have hF : Tendsto (fun n ↦ inner ℝ f (J (φ n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
    simpa only [inner_profile] using integral_mul_cutoffs φ hφR hφ1 f hf₁
  have hU : Tendsto (fun n ↦ ∫ x, values u x * values (φ n) x ∂ν)
      atTop (𝓝 (∫ x, f x ∂ν)) := by
    have he (n : ℕ) : inner ℝ f (J (φ n)) - δ * 𝓔 u (φ n) =
        ∫ x, values u x * values (φ n) x ∂ν := by
      rw [← inner_profiles]
      linarith [hweak (φ n)]
    simpa only [he,mul_zero,sub_zero] using hF.sub (hE.const_mul δ)
  let F : ℕ → Space → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (values u x * values (φ n) x)
  have hFn (n : ℕ) : Measurable (F n) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_values u).mul (continuous_values (φ n))).measurable
  have hFmass (n : ℕ) : (∫⁻ x, F n x ∂ν) =
      ENNReal.ofReal (∫ x, values u x * values (φ n) x ∂ν) := by
    have hInt : Integrable (fun x ↦ values u x * values (φ n) x) ν := by
      obtain ⟨hm,_,_,_⟩ := representative_spec (toSubmodule u)
      obtain ⟨hn,_,_,_⟩ := representative_spec (toSubmodule (φ n))
      exact hm.integrable_mul hn
    exact (ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun x ↦ mul_nonneg (hu x) (hφR n x).1)).symm
  have htF : Tendsto (fun n ↦ ∫⁻ x, F n x ∂ν) atTop (𝓝 (ENNReal.ofReal (∫ x, f x ∂ν))) := by
    simpa only [hFmass] using ENNReal.tendsto_ofReal hU
  have hPx (x : Space) : Tendsto (fun n ↦ F n x) atTop (𝓝 (ENNReal.ofReal (values u x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ1 x] with n hn
    simp [F,hn]
  have hliminf := lintegral_liminf_le (μ := ν) (u := atTop) hFn
  have hfinite : (∫⁻ x, ENNReal.ofReal (values u x) ∂ν) < ∞ := by
    simp only [(fun x ↦ (hPx x).liminf_eq),htF.liminf_eq] at hliminf
    exact hliminf.trans_lt ENNReal.ofReal_lt_top
  have hu₁ : Integrable (values u) ν := ⟨(continuous_values u).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hu)).mpr hfinite⟩
  exact ⟨hu₁,tendsto_nhds_unique (integral_mul_cutoffs φ hφR hφ1 _ hu₁) hU⟩

end BCCK.GasketResolventRecurrence
