module
public import BCCK.EuclideanGaussianHeat

/-! # The Euclidean transition is the independent coordinate Gaussian law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.EuclideanGaussianHeat

local notation "q" => EuclideanGaussianScalar.pdf

/-- The positive-time heat transition is the actual law of independent
normal coordinates, each with variance twice the elapsed time. -/
theorem transition_eq_gaussianPi {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Space n) :
    transition t x =
      (Measure.pi (fun i : Fin n ↦ gaussianReal (x i) (2*t).toNNReal)).map
        (WithLp.toLp 2) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hv : 0 < 2*t := by positivity
  have hvn : (2*t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hpi : Measure.pi (fun i : Fin n ↦ gaussianReal (x i) (2*t).toNNReal) =
      (transition t x).map e.symm := by
    apply Measure.pi_eq
    intro A hA
    have hm : MeasurableSet (univ.pi A) := MeasurableSet.univ_pi hA
    have hs : MeasurableSet (e.symm ⁻¹' univ.pi A) := e.symm.measurable hm
    have hpre : e ⁻¹' (e.symm ⁻¹' univ.pi A) = univ.pi A := by
      ext y
      simp
    rw [Measure.map_apply e.symm.measurable hm, transition, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_row t x).integrableOn
        (Filter.Eventually.of_forall fun z ↦ (positive t ht x z).le),
      ← (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb e.measurableEmbedding
        (kernel t x) (e.symm ⁻¹' univ.pi A)]
    change ENNReal.ofReal (∫ z : Fin n → ℝ in e ⁻¹' (e.symm ⁻¹' univ.pi A),
      ∏ i, q (2*t) (x i) (z i)) = _
    rw [hpre]
    change ENNReal.ofReal (∫ z, (∏ i, q (2*t) (x i) (z i))
      ∂(Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).restrict (univ.pi A)) = _
    rw [Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun i z ↦ q (2*t) (x i) z),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
        integral_nonneg (fun z ↦ (EuclideanGaussianScalar.pdf_pos _ _ _ hv).le))]
    apply Finset.prod_congr rfl
    intro i _
    exact (gaussianReal_apply_eq_integral (x i) hvn (A i)).symm
  change transition t x = (Measure.pi _).map e
  rw [hpi, Measure.map_map e.measurable e.symm.measurable]
  simp

end BCCK.EuclideanGaussianHeat
