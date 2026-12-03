module
public import BCCK.GasketSmallResolventMarkov

/-! # Reverse mass for associated positive semigroups from the actual conservative resolvent -/

@[expose] public section
open Filter Function MeasureTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.GasketSemigroupRecurrence
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketRegularDirichletForm GasketResolventRecurrence GasketInfiniteEnergyDomain

local notation "ν" => normalized
local notation "D" => Domain
local notation "H" => Lp ℝ (2:ℝ≥0∞) ν
local notation "𝒥" => GasketEnergyHilbert.inclusion
local notation "R" => ClosedFormResolvent.resolvent 𝒥

/-- The shifted form resolvent at parameter one is conservative for the original measure. -/
theorem shifted_preserves_mass (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf₁ : Integrable (f : Space → ℝ) ν) :
    Integrable (R f : Space → ℝ) ν ∧ (∫ x, (R f) x ∂ν) = ∫ x, f x ∂ν := by
  let u : D := GasketEnergyHilbert.inclusion.adjoint f
  have hu : R f = 𝒥 u := rfl
  have hw (v : D) : 1 * ClosedFormAssociation.energy 𝒥 u v +
      inner ℝ (𝒥 u) (𝒥 v) = inner ℝ f (𝒥 v) := by
    rw [ClosedFormAssociation.energy,one_mul]
    dsimp [u]
    rw [ContinuousLinearMap.adjoint_inner_left]
    ring
  obtain ⟨hI,hM⟩ := mass_of_weak 1 zero_le_one f hf hf₁ u hw
  rw [hu]
  exact ⟨(integrable_congr (ambient_ae u)).mpr hI, (integral_congr_ae (ambient_ae u)).trans hM⟩

private theorem continuous_values (u : D) : Continuous (values u) :=
  (representative_spec (toSubmodule u)).choose_spec.1

private theorem pairing_tendsto_mass (φ : ℕ → D)
    (hφR : ∀ n x, values (φ n) x ∈ Icc 0 1)
    (hφ1 : ∀ x, ∀ᶠ n in atTop, values (φ n) x = 1)
    (f : H) (hf : Integrable (f : Space → ℝ) ν) :
    Tendsto (fun n ↦ inner ℝ f (𝒥 (φ n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  simp only [inner_profile]
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · intro n
    exact hf.aestronglyMeasurable.mul (continuous_values (φ n)).aestronglyMeasurable
  · exact hf.norm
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

private theorem pairing_bounds (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf₁ : Integrable (f : Space → ℝ) ν) (u : D)
    (hu : ∀ x, values u x ∈ Icc 0 1) :
    0 ≤ inner ℝ f (𝒥 u) ∧ inner ℝ f (𝒥 u) ≤ ∫ x, f x ∂ν := by
  rw [inner_profile]
  obtain ⟨hm,_,_,_⟩ := representative_spec (toSubmodule u)
  refine ⟨integral_nonneg_of_ae (hf.mono fun x hx ↦ mul_nonneg hx (hu x).1),?_⟩
  exact integral_mono_ae ((Lp.memLp f).integrable_mul hm) hf₁
    (hf.mono fun x hx ↦ mul_le_of_le_one_right hx (hu x).2)

/-- Positivity, symmetry and preservation of the unit interval imply submass
for integrable nonnegative data on the original infinite gasket. -/
theorem submass_of_symmetric_unit (A : H →L[ℝ] H)
    (hA : ∀ f g, inner ℝ (A f) g = inner ℝ f (A g))
    (hposA : ∀ f : H, (∀ᵐ x ∂ν, 0 ≤ f x) → ∀ᵐ x ∂ν, 0 ≤ (A f) x)
    (hunit : ∀ f : H, (∀ᵐ x ∂ν, f x ∈ Icc 0 1) → ∀ᵐ x ∂ν, (A f) x ∈ Icc 0 1)
    (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (hf₁ : Integrable (f : Space → ℝ) ν) :
    Integrable (A f : Space → ℝ) ν ∧ (∫ x, (A f) x ∂ν) ≤ ∫ x, f x ∂ν := by
  obtain ⟨φ,_,hφR,hφ1,_⟩ := recurrent_cutoffs
  have hfa := hposA f hf
  let M := ∫ x, f x ∂ν
  let F : ℕ → Space → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal ((A f) x * values (φ n) x)
  have hFn (n : ℕ) : AEMeasurable (F n) ν :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((Lp.memLp (A f)).aestronglyMeasurable.mul (continuous_values (φ n)).aestronglyMeasurable).aemeasurable
  have hFbound (n : ℕ) : (∫⁻ x, F n x ∂ν) ≤ ENNReal.ofReal M := by
    have hp : inner ℝ (A f) (𝒥 (φ n)) ≤ M := by
      rw [hA,L2.inner_def]
      simp only [Real.inner_apply]
      have hu : ∀ᵐ x ∂ν, (A (𝒥 (φ n))) x ∈ Icc 0 1 :=
        hunit _ ((ambient_ae (φ n)).mono fun x hx ↦ hx.symm ▸ hφR n x)
      exact integral_mono_ae ((Lp.memLp f).integrable_mul (Lp.memLp _)) hf₁
        (by filter_upwards [hf,hu] with x hx hx'; exact mul_le_of_le_one_right hx hx'.2)
    rw [inner_profile] at hp
    have hInt : Integrable (fun x ↦ (A f) x * values (φ n) x) ν := by
      obtain ⟨hm,_,_,_⟩ := representative_spec (toSubmodule (φ n))
      exact (Lp.memLp (A f)).integrable_mul hm
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (hfa.mono fun x hx ↦ mul_nonneg hx (hφR n x).1)]
    exact ENNReal.ofReal_le_ofReal hp
  have hPx (x : Space) : Tendsto (fun n ↦ F n x) atTop (𝓝 (ENNReal.ofReal ((A f) x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ1 x] with n hn
    simp [F,hn]
  have hlim := lintegral_liminf_le' (μ := ν) (u := atTop) hFn
  simp only [(fun x ↦ (hPx x).liminf_eq)] at hlim
  have hle : (∫⁻ x, ENNReal.ofReal ((A f) x) ∂ν) ≤ ENNReal.ofReal M :=
    hlim.trans (liminf_le_of_frequently_le' (Eventually.of_forall hFbound).frequently)
  have hI : Integrable (A f : Space → ℝ) ν :=
    ⟨(Lp.memLp (A f)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hfa).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hfa] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf)).mp hle

variable (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ s t, (T s).comp (T t) = T (s+t))
  (hpos : ∀ t (f : H), (∀ᵐ x ∂ν, 0 ≤ f x) → ∀ᵐ x ∂ν, 0 ≤ (T t f) x)
  (hsub : ∀ t (f : H), (∀ᵐ x ∂ν, 0 ≤ f x) → Integrable (f : Space → ℝ) ν →
    Integrable (T t f : Space → ℝ) ν ∧ (∫ x, (T t f) x ∂ν) ≤ ∫ x, f x ∂ν)

include hc hcon hadd hpos hsub in
/-- The semigroup law and weak resolvent association upgrade normalized L¹ submass
to full conservation using the exact recurrent form resolvent. -/
theorem conservative_of_laplace
    (hLap : SymmetricSemigroupResolvent.operator T hc hcon = R)
    (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (hf₁ : Integrable (f : Space → ℝ) ν) (s : ℝ≥0) :
    (∫ x, (T s f) x ∂ν) = ∫ x, f x ∂ν := by
  let M : ℝ := ∫ x, f x ∂ν
  let m (t : ℝ≥0) : ℝ := ∫ x, (T t f) x ∂ν
  have hM : 0 ≤ M := integral_nonneg_of_ae hf
  have hI (t : ℝ≥0) : Integrable (T t f : Space → ℝ) ν := (hsub t f hf hf₁).1
  have hmb (t : ℝ≥0) : m t ≤ M := (hsub t f hf hf₁).2
  have hmanti : Antitone m := by
    intro a b hab
    have hstep : T b f = T (b-a) (T a f) := by
      rw [← ContinuousLinearMap.comp_apply,hadd,tsub_add_cancel_of_le hab]
    change (∫ x, (T b f) x ∂ν) ≤ ∫ x, (T a f) x ∂ν
    rw [hstep]
    exact (hsub (b-a) (T a f) (hpos a f hf) (hI a)).2
  obtain ⟨φ,_,hφR,hφ1,_⟩ := recurrent_cutoffs
  let τ := volume.restrict (Ioi (0:ℝ))
  let W : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-t)*inner ℝ (T t.toNNReal f) (𝒥 (φ n))
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t)*m t.toNNReal
  let b : ℝ → ℝ := fun t ↦ Real.exp (-t)*M
  have hW (n : ℕ) : Continuous (W n) :=
    (Real.continuous_exp.comp continuous_neg).mul (((hc f).comp continuous_real_toNNReal).inner continuous_const)
  have hwt (t : ℝ) : Tendsto (fun n ↦ W n t) atTop (𝓝 (w t)) :=
    (pairing_tendsto_mass φ hφR hφ1 (T t.toNNReal f) (hI t.toNNReal)).const_mul _
  have hb : Integrable b τ := (integrableOn_exp_neg_Ioi 0).mul_const M
  have hdom (n : ℕ) : ∀ᵐ t ∂τ, ‖W n t‖ ≤ b t := Eventually.of_forall fun t ↦ by
    obtain ⟨h₀,h₁⟩ := pairing_bounds (T t.toNNReal f) (hpos t.toNNReal f hf)
      (hI t.toNNReal) (φ n) (hφR n)
    change ‖Real.exp (-t)*inner ℝ (T t.toNNReal f) (𝒥 (φ n))‖ ≤ Real.exp (-t)*M
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h₀)]
    exact mul_le_mul_of_nonneg_left (h₁.trans (hmb _)) (Real.exp_pos _).le
  have hwT := tendsto_integral_of_dominated_convergence (μ := τ) (f := w) b
    (fun n ↦ (hW n).aestronglyMeasurable) hb hdom (Eventually.of_forall hwt)
  have hwi (n : ℕ) : (∫ t, W n t ∂τ) = inner ℝ (R f) (𝒥 (φ n)) := by
    rw [real_inner_comm,← hLap]
    change (∫ t in Ioi (0:ℝ), W n t) =
      inner ℝ (𝒥 (φ n)) (SymmetricSemigroupResolvent.value T f)
    rw [SymmetricSemigroupResolvent.inner_value T hc hcon]
    simp only [W, SourceSemigroupKernelSymmetry.extend]
    apply integral_congr_ae
    exact Eventually.of_forall fun t ↦ congrArg (Real.exp (-t) * ·) (real_inner_comm _ _)
  obtain ⟨hR,hRm⟩ := shifted_preserves_mass f hf hf₁
  have hRT : Tendsto (fun n ↦ ∫ t, W n t ∂τ) atTop (𝓝 M) := by
    simpa only [hwi,hRm,M] using pairing_tendsto_mass φ hφR hφ1 (R f) hR
  have hwi' : (∫ t, w t ∂τ) = M := tendsto_nhds_unique hwT hRT
  have hw_aesm : AEStronglyMeasurable w τ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hW n).aestronglyMeasurable)
      (Eventually.of_forall hwt)
  have hw_int : Integrable w τ := by
    apply hb.mono' hw_aesm
    apply Eventually.of_forall
    intro t
    have hn : 0 ≤ m t.toNNReal := integral_nonneg_of_ae (hpos _ f hf)
    change ‖Real.exp (-t)*m t.toNNReal‖ ≤ Real.exp (-t)*M
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hn)]
    exact mul_le_mul_of_nonneg_left (hmb _) (Real.exp_pos _).le
  let d := b-w
  have hd : Integrable d τ := hb.sub hw_int
  have hdn (t : ℝ) : 0 ≤ d t := by
    change 0 ≤ Real.exp (-t)*M - Real.exp (-t)*m t.toNNReal
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hmb _) (Real.exp_pos _).le)
  have hdz : (∫ t, d t ∂τ) = 0 := by
    change (∫ t, b t-w t ∂τ) = 0
    rw [integral_sub hb hw_int,hwi']
    change (∫ t in Ioi (0:ℝ), Real.exp (-t)*M)-M = 0
    rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul,sub_self]
  apply le_antisymm (hmb s)
  by_contra hs
  have hs' : m s < M := lt_of_not_ge hs
  let U := Ioo (s:ℝ) ((s:ℝ)+1)
  have hUs : U ⊆ support d := by
    intro t ht
    have hst : s ≤ t.toNNReal := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht.1.le
    have hdiff : 0 < d t := by
      change 0 < Real.exp (-t)*M - Real.exp (-t)*m t.toNNReal
      exact sub_pos.mpr (mul_lt_mul_of_pos_left ((hmanti hst).trans_lt hs') (Real.exp_pos _))
    exact hdiff.ne'
  have hU0 : U ⊆ Ioi (0:ℝ) := fun t ht ↦ NNReal.coe_nonneg s |>.trans_lt ht.1
  have hUpos : 0 < τ U := by
    rw [show τ = volume.restrict (Ioi (0:ℝ)) from rfl,
      Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hU0,Real.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    linarith
  have hp : 0 < (∫ t, d t ∂τ) :=
    (integral_pos_iff_support_of_nonneg hdn hd).mpr (hUpos.trans_le (measure_mono hUs))
  rw [hdz] at hp
  exact (lt_irrefl 0) hp

include hc hcon hadd hpos in
/-- An associated, symmetric, positive semigroup that preserves the unit interval
is conservative on nonnegative integrable normalized L² data. -/
theorem conservative_of_association
    (hzero : T 0 = ContinuousLinearMap.id ℝ H)
    (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
      ClosedFormAssociation.WeakGraph 𝒥 f a)
    (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
    (hunit : ∀ t (f : H), (∀ᵐ x ∂ν, f x ∈ Icc 0 1) → ∀ᵐ x ∂ν, (T t f) x ∈ Icc 0 1)
    (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (hf₁ : Integrable (f : Space → ℝ) ν) (s : ℝ≥0) :
    Integrable (T s f : Space → ℝ) ν ∧ (∫ x, (T s f) x ∂ν) = ∫ x, f x ∂ν := by
  have hsub t := submass_of_symmetric_unit (T t) (hsym t) (hpos t) (hunit t)
  have hLap : SymmetricSemigroupResolvent.operator T hc hcon = R :=
    ClosedFormAssociation.laplace_factorization 𝒥 T hc hcon hadd hzero hassoc
  exact ⟨(hsub s f hf hf₁).1,
    conservative_of_laplace T hc hcon hadd hpos hsub hLap f hf hf₁ s⟩

end BCCK.GasketSemigroupRecurrence
