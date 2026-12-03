module

public import PAM.MildFieldOperations
public import PAM.FiniteDiagonalBound
public import PAM.FiniteHilbertEnergy

/-!
# Sharp finite spatial stochastic-energy estimates

Finite heat-row weights are nonnegative and have total mass at most one. The
Hilbert norm inequality therefore gives the diagonal-bound estimate without
any factor from heat-kernel time comparison. All stochastic fields and their
integrals are the existing constructed ones.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section

namespace PAM.FiniteStochasticEnergy

section Normed

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite subprobability combination obeys the sharp weighted square bound. -/
theorem norm_sum_sq_le (F : Finset ι) (p a : ι → ℝ) (v : ι → E) (β L : ℝ)
    (hL : 0 ≤ L) (hp : ∀ y ∈ F, 0 ≤ p y) (hpSum : ∑ y ∈ F, p y ≤ 1)
    (hv : ∀ y ∈ F, ‖v y‖ ^ 2 ≤ L) :
    ‖∑ y ∈ F, (β * p y * a y) • v y‖ ^ 2 ≤
      β ^ 2 * L * (∑ y ∈ F, p y * (a y) ^ 2) := by
  have hr : 0 ≤ ∑ y ∈ F, p y * |a y| :=
    Finset.sum_nonneg (fun y hy ↦ mul_nonneg (hp y hy) (abs_nonneg _))
  have hs : 0 ≤ ∑ y ∈ F, p y * (a y) ^ 2 :=
    Finset.sum_nonneg (fun y hy ↦ mul_nonneg (hp y hy) (sq_nonneg _))
  have hCS : (∑ y ∈ F, p y * |a y|) ^ 2 ≤ ∑ y ∈ F, p y * (a y) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F hp
      (fun y hy ↦ mul_nonneg (hp y hy) (sq_nonneg (a y)))
      (r := fun y ↦ p y * |a y|) (fun y _ ↦ by
        simp only [mul_pow, sq_abs]
        exact le_of_eq (by ring))
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hpSum hs)
  have hb : ‖∑ y ∈ F, (β * p y * a y) • v y‖ ≤
      (|β| * Real.sqrt L) * (∑ y ∈ F, p y * |a y|) := by
    calc
      _ ≤ ∑ y ∈ F, ‖(β * p y * a y) • v y‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ F, (|β| * Real.sqrt L) * (p y * |a y|) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp y hy)]
        calc
          _ ≤ (|β| * p y * |a y|) * Real.sqrt L :=
            mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hv y hy))
              (mul_nonneg (mul_nonneg (abs_nonneg β) (hp y hy)) (abs_nonneg _))
          _ = _ := by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ ((|β| * Real.sqrt L) * (∑ y ∈ F, p y * |a y|)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    _ = (β ^ 2 * L) * (∑ y ∈ F, p y * |a y|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hL]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (mul_nonneg (sq_nonneg β) hL)

end Normed

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The expected energy of a finite subprobability combination is controlled by
a common scalar second-moment bound. Every integrand is genuinely integrable. -/
theorem integral_norm_sum_sq_le (F : Finset ι) (p : ι → ℝ) (H : ι → Ω → ℝ)
    (v : ι → E) (β L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hp : ∀ y ∈ F, 0 ≤ p y) (hpSum : ∑ y ∈ F, p y ≤ 1)
    (hv : ∀ y ∈ F, ‖v y‖ ^ 2 ≤ L) (hH : ∀ y ∈ F, MemLp (H y) 2 μ)
    (hbound : ∀ y ∈ F, (∫ ω, (H y ω) ^ 2 ∂μ) ≤ B) :
    (∫ ω, ‖∑ y ∈ F, (β * p y * H y ω) • v y‖ ^ 2 ∂μ) ≤ β ^ 2 * L * B := by
  have hleft : Integrable (fun ω ↦ ‖∑ y ∈ F, (β * p y * H y ω) • v y‖ ^ 2) μ :=
    by simpa only [FiniteHilbertEnergy.vector] using
      FiniteHilbertEnergy.integrable_norm_vector_sq F v
        (fun y ω ↦ β * p y * H y ω) (fun y hy ↦ (hH y hy).const_mul _)
  have hright : Integrable (fun ω ↦ β ^ 2 * L *
      (∑ y ∈ F, p y * (H y ω) ^ 2)) μ :=
    (integrable_finsetSum F (fun y hy ↦ ((hH y hy).integrable_sq).const_mul _)).const_mul _
  calc
    _ ≤ ∫ ω, β ^ 2 * L * (∑ y ∈ F, p y * (H y ω) ^ 2) ∂μ :=
      integral_mono hleft hright (fun ω ↦ norm_sum_sq_le F p (fun y ↦ H y ω) v
        β L hL hp hpSum hv)
    _ = β ^ 2 * L * (∑ y ∈ F, p y * (∫ ω, (H y ω) ^ 2 ∂μ)) := by
      rw [integral_const_mul, integral_finsetSum F
        (fun y hy ↦ ((hH y hy).integrable_sq).const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ β ^ 2 * L * (∑ y ∈ F, p y * B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y hy ↦
        mul_le_mul_of_nonneg_left (hbound y hy) (hp y hy))) (by positivity)
    _ ≤ β ^ 2 * L * B := by
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right hpSum hB
      exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)

end PAM.FiniteStochasticEnergy

namespace PAM.FiniteStochasticEnergy

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (u : MildSolution.Field N)

/-- A finite spatial collection of the actual local heat integrands. -/
def finiteIntegrand (F : Finset V) (β : ℝ) (t : ℝ≥0) (x : V) :
    LocalStochasticIntegral.Target G N := ∑ y ∈ F, u.heatIntegrand G β t x y

/-- Finite spatial summation preserves the actual physical representative product a.e. -/
theorem finiteIntegrand_ae_eq (F : Finset V) (β : ℝ) (t : ℝ≥0) (x : V) :
    (finiteIntegrand G N u F β t x).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p : ℝ≥0 × Ω ↦ ∑ y ∈ F,
        (β * G.heatTransitionKernel ((t : ℝ) - p.1) x y * u.value p.1 y p.2) •
          CoordinateNoiseIntegral.vector G N y) := by
  have hsum := AEEqFun.coeFn_fun_finsetSum F
    (fun y ↦ (u.heatIntegrand G β t x y).val)
  have hrep := (Filter.eventually_all_finset F).mpr
    (fun y _ ↦ u.heatIntegrand_ae_eq G β t x y)
  filter_upwards [hsum, hrep] with p hs hp
  simp only [finiteIntegrand, Submodule.coe_sum]
  rw [hs]
  exact Finset.sum_congr rfl (fun y hy ↦ hp y hy)

/-- Finite stochastic sums are the actual integral of the finite spatial field. -/
theorem integral_finiteIntegrand (F : Finset V) (β : ℝ) (t : ℝ≥0) (x : V) :
    LocalStochasticIntegral.atTime G N t (finiteIntegrand G N u F β t x) =
      ∑ y ∈ F, u.component G β t x y := by
  rw [finiteIntegrand, map_sum]
  rfl

/-- Finite transition-mass rows are subprobabilities, with the original full target masses. -/
theorem sum_heatTransitionKernel_le_one (F : Finset V) (r : ℝ) (hr : 0 ≤ r) (x : V) :
    ∑ y ∈ F, G.heatTransitionKernel r x y ≤ 1 := by
  have hs := (G.summable_heatKernel_mass r hr x).sum_le_tsum F
    (fun y _ ↦ G.heatTransitionKernel_nonneg r hr x y)
  exact hs.trans_eq (G.tsum_heatKernel_mass r hr x)

/-- Sharp energy estimate for every finite sum of the constructed stochastic
heat components. The time majorant need only be integrable on this horizon. -/
theorem finite_component_sum_norm_sq_le (F : Finset V) (β : ℝ) (t : ℝ≥0) (x : V)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖∑ y ∈ F, u.component G β t x y‖ ^ 2 ≤
      β ^ 2 * L * ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  let A (p : ℝ≥0 × Ω) := ∑ y ∈ F,
    (β * G.heatTransitionKernel ((t : ℝ) - p.1) x y * u.value p.1 y p.2) •
      CoordinateNoiseIntegral.vector G N y
  have hae : (fun p ↦ ‖(finiteIntegrand G N u F β t x).val p‖ ^ 2) =ᵐ[
      HilbertStepEnergy.timeMeasure.prod μ] (fun p ↦ ‖A p‖ ^ 2) := by
    filter_upwards [finiteIntegrand_ae_eq G N u F β t x] with p hp
    rw [hp]
  have hi : IntegrableOn (fun p ↦ ‖A p‖ ^ 2) (Ioc 0 t ×ˢ univ)
      (HilbertStepEnergy.timeMeasure.prod μ) :=
    (LocallyPredictableLp.integrableOn_norm_sq
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
      (finiteIntegrand G N u F β t x)).congr (ae_restrict_of_ae hae)
  have hiTime : IntegrableOn (fun s ↦ ∫ ω, ‖A (s, ω)‖ ^ 2 ∂μ)
      (Ioc 0 t) HilbertStepEnergy.timeMeasure := by
    have hp := hi
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hp
    exact hp.integral_prod_left
  calc
    _ = ‖LocalStochasticIntegral.atTime G N t
        (finiteIntegrand G N u F β t x)‖ ^ 2 := by rw [integral_finiteIntegrand]
    _ = ∫ p in Ioc 0 t ×ˢ univ, ‖A p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
      rw [LocalStochasticIntegral.atTime_norm_sq]
      exact integral_congr_ae (ae_restrict_of_ae hae)
    _ = ∫ s in Ioc 0 t, (∫ ω, ‖A (s, ω)‖ ^ 2 ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
      simpa only [Measure.restrict_univ] using
        setIntegral_prod (s := Ioc 0 t) (t := univ) (fun p ↦ ‖A p‖ ^ 2) hi
    _ ≤ ∫ s in Ioc 0 t, β ^ 2 * L * B s ∂HilbertStepEnergy.timeMeasure := by
      apply setIntegral_mono_on hiTime (hBi.const_mul _) measurableSet_Ioc
      intro s hs
      apply integral_norm_sum_sq_le F (G.heatTransitionKernel ((t : ℝ) - s) x)
        (fun y ω ↦ u.value s y ω) (CoordinateNoiseIntegral.vector G N) β L (B s)
        hL (hB s hs)
      · exact fun y _ ↦ G.heatTransitionKernel_nonneg _
          (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs.2)) x y
      · exact sum_heatTransitionKernel_le_one G F _
          (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs.2)) x
      · intro y _
        rw [CoordinateNoiseIntegral.norm_vector_sq]
        exact hdiag y
      · exact fun y _ ↦ u.sectionL2 s y
      · exact fun y _ ↦ hbound s hs y
    _ = _ := integral_const_mul _ _

/-- The finite stochastic-energy estimate uses exactly the real value of the
proved finite extended covariance supremum. -/
theorem finite_component_sum_norm_sq_le_diagonalBound (F : Finset V) (β : ℝ)
    (t : ℝ≥0) (x : V) (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (B : ℝ≥0 → ℝ) (hB : ∀ s ∈ Ioc 0 t, 0 ≤ B s)
    (hBi : IntegrableOn B (Ioc 0 t) HilbertStepEnergy.timeMeasure)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ B s) :
    ‖∑ y ∈ F, u.component G β t x y‖ ^ 2 ≤
      β ^ 2 * (Covariance.diagonalBound N.covariance).toReal *
        ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure :=
  finite_component_sum_norm_sq_le G N u F β t x _
    Covariance.toReal_diagonalBound_nonneg
    (Covariance.diag_le_toReal_diagonalBound hfin) B hB hBi hbound

end PAM.FiniteStochasticEnergy
