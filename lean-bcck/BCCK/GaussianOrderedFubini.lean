module

public import BCCK.GaussianOrderedOccupation

/-! # Absolute integrability on the actual ordered time simplex and diffusion law -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.GaussianOrderedFubini

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (Q : Measure A) [IsProbabilityMeasure Q] (x : X)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (u V Vabs : X → ℝ) (hu : Measurable u) (hV : Measurable V)
  (hu₀ : MemLp u ∞ μ) (hVa : MemLp Vabs ∞ μ)
  (hdom : ∀ᵐ y ∂μ, ‖V y‖ ≤ ‖Vabs y‖)
  (T : ℝ≥0) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β)

local notation "time" => volume.restrict (Ioo (0 : ℝ) (T : ℝ))
local notation "tuple" => FiniteProductL2Tensor.tupleMeasure (time)

/-- Lebesgue time on the original open, strictly ordered region. -/
def simplex (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  (tuple (n + 1)).restrict {s | StrictMono s}

instance simplexFinite (n : ℕ) : IsFiniteMeasure (simplex T n) := by
  let : IsFiniteMeasure (time) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  change IsFiniteMeasure ((Measure.pi (fun _ : Fin (n + 1) ↦ time)).restrict _)
  infer_instance

theorem simplex_real_univ (n : ℕ) :
    (simplex T n).real univ = (T : ℝ) ^ (n + 1) / (n + 1).factorial := by
  let : IsFiniteMeasure (time) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have e := GaussianOccupationSimplex.pow_eq_ordered n T (fun _ ↦ (1 : ℝ)) (integrable_const _)
  have eT : (∫ s in Ioo (0 : ℝ) T, (1 : ℝ)) = (T : ℝ) := by
    rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left T.coe_nonneg,
      smul_eq_mul, mul_one]
  simp only [eT, Finset.prod_const_one, integral_const, smul_eq_mul, mul_one] at e
  change (T : ℝ) ^ (n + 1) = ((n + 1).factorial : ℝ) * (simplex T n).real univ at e
  have hn : 0 < ((n + 1).factorial : ℝ) := by positivity
  exact (eq_div_iff hn.ne').mpr (by rw [mul_comm, ← e])

/-- The exact signed integrand before either the time or path integration. -/
def raw (n : ℕ) (q : A × (Fin (n + 1) → ℝ)) : ℝ :=
  u (B T q.1) * β ^ (n + 1) * ∏ i, V (B ((T : ℝ) - q.2 i).toNNReal q.1)

include hB hu hV in
theorem measurable_raw (n : ℕ) : Measurable (raw B u V T β n) := by
  have huB : Measurable (fun q : A × (Fin (n + 1) → ℝ) ↦ u (B T q.1)) :=
    hu.comp (hB.comp (measurable_const.prodMk measurable_fst))
  apply (huB.mul measurable_const).mul
  apply Finset.measurable_prod
  intro i _
  have hs : Measurable (fun q : A × (Fin (n + 1) → ℝ) ↦ (T : ℝ) - q.2 i) :=
    measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)
  exact hV.comp (hB.comp (hs.real_toNNReal.prodMk measurable_fst))

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- The positive-time transition transfers the two essential bounds to the
literal path/time product, before any exchange of integrals. -/
theorem ae_raw_bound (n : ℕ) :
    ∀ᵐ q ∂Q.prod (simplex T n), ‖raw B u V T β n q‖ ≤
      lpNorm u ∞ μ * β ^ (n + 1) * (lpNorm Vabs ∞ μ) ^ (n + 1) := by
  let M := lpNorm Vabs ∞ μ
  have hinit := ae_of_ae_map (hB.comp (measurable_const.prodMk measurable_id)).aemeasurable
    ((WhiteRegularizedWick.law_ac μ p k Q B hB T (NNReal.coe_pos.mpr hT) x
      (hlaw T hT)).ae_le (ae_le_lpNorm_exponent_top hu₀))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (measurable_raw B hB u V hu hV T β n).norm measurable_const)).mpr
  filter_upwards [hinit, GaussianOccupationMajorant.ae_path_bound μ p k Q x B hB hlaw
    V Vabs hV hVa hdom T] with a hua hva
  have hr := (FundamentalTimeReversal.time_measurePreserving (T : ℝ)).quasiMeasurePreserving.ae hva
  have hc (i : Fin (n + 1)) : ∀ᵐ s ∂tuple (n + 1), ‖V (B ((T : ℝ) - s i).toNNReal a)‖ ≤ M :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) ↦ time) i).ae hr
  have ha : ∀ᵐ s ∂simplex T n, ∀ i, ‖V (B ((T : ℝ) - s i).toNNReal a)‖ ≤ M :=
    ae_mono Measure.restrict_le_self (ae_all_iff.mpr hc)
  filter_upwards [ha] with s hs
  simp only [raw, norm_mul, norm_pow, Real.norm_of_nonneg hβ, norm_prod]
  have hprod : (∏ i : Fin (n + 1), ‖V (B ((T : ℝ) - s i).toNNReal a)‖) ≤
      ∏ _ : Fin (n + 1), M := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (V (B ((T : ℝ) - s i).toNNReal a)))
    (fun i _ ↦ hs i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact mul_le_mul (mul_le_mul_of_nonneg_right hua (pow_nonneg hβ _)) hprod
    (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
    (mul_nonneg lpNorm_nonneg (pow_nonneg hβ _))

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- The source absolute integrability holds on the original joint domain. -/
theorem integrable_raw (n : ℕ) :
    Integrable (raw B u V T β n) (Q.prod (simplex T n)) := by
  exact Integrable.of_bound (measurable_raw B hB u V hu hV T β n).aestronglyMeasurable _
    (ae_raw_bound μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hVa hdom T hT β hβ n)

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- The source factorial controls the full joint absolute integral, with the
literal essential norm of the absolute potential. -/
theorem absolute_integral_le (n : ℕ) :
    (∫ q, ‖raw B u V T β n q‖ ∂Q.prod (simplex T n)) ≤
      lpNorm u ∞ μ * (β * (T : ℝ) * lpNorm Vabs ∞ μ) ^ (n + 1) / (n + 1).factorial := by
  have hb := ae_raw_bound μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hVa hdom T hT β hβ n
  have he := norm_integral_le_of_norm_le_const (f := fun q ↦ ‖raw B u V T β n q‖)
    (by simpa only [norm_norm] using hb)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine he.trans_eq ?_
  rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.real, simplex_real_univ, mul_pow, mul_pow]
  ring

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- Fubini applies to the original ordered path coefficient before summation. -/
theorem swap (n : ℕ) :
    (∫ a, ∫ s, raw B u V T β n (a, s) ∂simplex T n ∂Q) =
      ∫ s, ∫ a, raw B u V T β n (a, s) ∂Q ∂simplex T n :=
  integral_integral_swap
    (integrable_raw μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hVa hdom T hT β hβ n)

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- The joint absolute integrals themselves form a summable series. -/
theorem summable_absolute :
    Summable (fun n : ℕ ↦ ∫ q, ‖raw B u V T β n q‖ ∂Q.prod (simplex T n)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    (absolute_integral_le μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hVa hdom T hT β hβ) ?_
  have h := (Real.summable_pow_div_factorial (β * (T : ℝ) * lpNorm Vabs ∞ μ)).mul_left
    (lpNorm u ∞ μ)
  simpa only [mul_div_assoc] using (summable_nat_add_iff 1).mpr h

include k hB hlaw hu hV hu₀ hVa hdom hT hβ in
/-- The joint integral agrees with the literal starting-law ordered coefficient. -/
theorem integral_raw_eq (n : ℕ) :
    (∫ q, raw B u V T β n q ∂Q.prod (simplex T n)) =
      β ^ (n + 1) * (∫ a, u (B T a) * GaussianOrderedOccupation.ordered B V T n a ∂Q) := by
  rw [integral_prod _ (integrable_raw μ p k Q x B hB hlaw u V Vabs hu hV
    hu₀ hVa hdom T hT β hβ n), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  change (∫ s, u (B T a) * β ^ (n + 1) *
      (∏ i, V (B ((T : ℝ) - s i).toNNReal a)) ∂simplex T n) = _
  rw [integral_const_mul]
  change u (B T a) * β ^ (n + 1) * GaussianOrderedOccupation.ordered B V T n a = _
  ring

end BCCK.GaussianOrderedFubini
