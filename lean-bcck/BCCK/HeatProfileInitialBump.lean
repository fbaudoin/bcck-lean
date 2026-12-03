module
public import BCCK.HeatProfileSourceMinorization

/-! # The bounded positive-measure level set of the original initial datum -/

@[expose] public section
open MeasureTheory Filter Set Metric
open scoped ENNReal
noncomputable section

namespace BCCK.HeatProfileSourceMinorization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (f : X → ℝ)

/-- An essentially nonzero nonnegative bounded initial datum dominates a positive
constant on a bounded measurable set of positive measure. -/
theorem initial_bump (hf : MemLp f ⊤ μ) (h₀ : 0 ≤ᵐ[μ] f) (hne : ¬ f =ᵐ[μ] 0) :
    ∃ (b : ℝ) (A : Set X) (R : ℝ), 0 < b ∧ 0 < R ∧
      MeasurableSet A ∧ 0 < μ A ∧ A ⊆ ball o R ∧
      ∀ᵐ x ∂μ, b * A.indicator (fun _ ↦ (1 : ℝ)) x ≤ f x := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let A := fun n k : ℕ ↦ ball o (k+1) ∩ g ⁻¹' Ioi (1/((n : ℝ)+1))
  have hA : ∀ n k, MeasurableSet (A n k) :=
    fun _ _ ↦ measurableSet_ball.inter (hg measurableSet_Ioi)
  have hpos : ∃ n k, 0 < μ (A n k) := by
    by_contra! h
    have hb : ∀ᵐ x ∂μ, ∀ n k, x ∉ A n k := ae_all_iff.mpr fun n ↦
      ae_all_iff.mpr fun k ↦ ae_iff.mpr (by
        have hset : {x | ¬ x ∉ A n k} = A n k := by ext x; simp
        rw [hset]
        exact nonpos_iff_eq_zero.mp (h n k))
    apply hne
    filter_upwards [hfg,h₀,hb] with x hfgx h₀x hbx
    apply le_antisymm _ h₀x
    by_contra! hfx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < g x from hfgx ▸ hfx)
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x o)
    exact hbx n k ⟨lt_trans hk (lt_add_of_pos_right _ zero_lt_one), hn⟩
  obtain ⟨n,k,hk⟩ := hpos
  refine ⟨1/((n:ℝ)+1), A n k, (k:ℝ)+1, by positivity, by positivity, hA n k, hk, inter_subset_left, ?_⟩
  filter_upwards [hfg,h₀] with x hfgx h₀x
  by_cases hx : x ∈ A n k
  · have h : 1/((n:ℝ)+1) < g x := hx.2
    simpa only [Set.indicator_of_mem hx, mul_one, hfgx] using h.le
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact h₀x

omit [BorelSpace X] in
/-- The lower heat bound integrated over the actual bounded level set
gives a global positive multiple of the reference heat row. -/
theorem initial_of_bump (p : ℝ → X → X → ℝ) (r dw c C : ℝ)
    (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ t > 0, ∀ x y,
      c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
    (hu : ∀ t > 0, ∀ x y,
      p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
    (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (σ : ℝ) (hσ : 0 < σ) (hf : MemLp f ⊤ μ)
    (A : Set X) (hA : MeasurableSet A) (hμ : 0 < μ A) (hfin : μ A < ⊤)
    (R b : ℝ) (_hR : 0 < R) (hb : 0 < b) (hAR : A ⊆ ball o R)
    (hdom : ∀ᵐ z ∂μ, b * A.indicator (fun _ ↦ (1 : ℝ)) z ≤ f z) :
    ∃ L > 1, ∃ m > 0, ∀ x, m*p σ o x ≤ HeatInitialProfile.value μ p f L x := by
  let q := 1/(dw-1)
  let k := c*σ^(-r)*Real.exp (-(C*(R^dw/σ)^q))
  have hk : 0 < k := by
    dsimp only [k]
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos hσ _)) (Real.exp_pos _)
  have hk_row : ∀ z ∈ A, k ≤ p σ o z := by
    intro z hz
    have hdist : dist o z ≤ R := by rw [dist_comm]; exact (hAR hz).le
    have hrad := Real.rpow_le_rpow dist_nonneg hdist (zero_lt_one.trans hdw).le
    have harg := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg dist_nonneg _) hσ.le)
      (div_le_div_of_nonneg_right hrad hσ.le) (one_div_pos.mpr (sub_pos.mpr hdw)).le
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left harg hC.le)))
      (mul_pos hc (Real.rpow_pos_of_pos hσ _)).le).trans (hl σ hσ o z)
  obtain ⟨L,hL,a,ha,hcompare⟩ := product p r dw c C hdw hc hC hl hu σ hσ o
  have hL0 := zero_lt_one.trans hL
  have hpositive (t : ℝ) (ht : 0 < t) (x z : X) : 0 < p t x z :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le (hl t ht x z)
  have hμReal : 0 < μ.real A := ENNReal.toReal_pos hμ.ne' hfin.ne
  refine ⟨L,hL,a*k*b*μ.real A,by positivity,?_⟩
  intro x
  let m := a*p σ o x*k*b
  have hI : Integrable (A.indicator (fun _ ↦ m)) μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hfin.ne)
  have hJ := HeatInitialProfile.integrable μ p hm f hf L hL0 x
  have hle : ∀ᵐ z ∂μ, A.indicator (fun _ ↦ m) z ≤ p L x z*f z := by
    filter_upwards [hdom] with z hz
    by_cases hAz : z ∈ A
    · rw [Set.indicator_of_mem hAz] at hz ⊢
      have h₁ := mul_le_mul_of_nonneg_left (hk_row z hAz) (mul_pos ha (hpositive σ hσ o x)).le
      exact (mul_le_mul_of_nonneg_right (h₁.trans (hcompare x z)) hb.le).trans
        (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hz) (hpositive L hL0 x z).le)
    · rw [Set.indicator_of_notMem hAz] at hz ⊢
      exact mul_nonneg (hpositive L hL0 x z).le (by simpa only [mul_zero] using hz)
  have h := integral_mono_ae hI hJ hle
  rw [integral_indicator_const m hA, smul_eq_mul] at h
  rw [HeatInitialProfile.value, ite_eq_left hL0, HeatSpatialSmoothing.average]
  calc
    a*k*b*μ.real A*p σ o x = μ.real A*m := by dsimp only [m]; ring
    _ ≤ ∫ y, p L x y*f y ∂μ := h

end BCCK.HeatProfileSourceMinorization
