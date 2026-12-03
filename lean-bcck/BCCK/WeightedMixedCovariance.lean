module
public import BCCK.PositiveMixedCovariance

/-! Splitting the last spatial pair in the original positive covariance energy. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.WeightedMixedCovariance
open ExtendedCovarianceEnergy

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  (P : Measure A) (μ : Measure X) (ν : Measure Y) [SFinite P] [SFinite μ] [SFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
  (F : (A × X) × Y → ℝ) (hF : Measurable F) (g : X → ℝ) (hg : Measurable g)

include hK hL hF hg in
theorem integrated_energy_eq :
    (∫⁻ a, AdmissibleTests.energy (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L))
      (fun q ↦ g q.1 * F ((a,q.1),q.2)) ∂P) =
      ∫⁻ z, ∫⁻ z',
        (ENNReal.ofReal |g z| * ENNReal.ofReal |g z'| * AdmissibleTests.covariance μ K z z') *
          PositiveMixedCovariance.mixed P ν (K := L)
            (fun q ↦ F ((q.1,z),q.2)) (fun q ↦ F ((q.1,z'),q.2)) ∂μ ∂μ := by
  let U := integratedPrior ν F (L := L)
  let H := fun q : X × X ↦
    ENNReal.ofReal |g q.1| * ENNReal.ofReal |g q.2| * AdmissibleTests.covariance μ K q.1 q.2
  let J := fun q : (A × Y) × (X × X) ↦ H q.2 * (U (q.1,q.2.1) * U (q.1,q.2.2))
  have hU : Measurable U := measurable_integratedPrior ν hL F hF
  have hH : Measurable H :=
    (((measurable_norm.comp hg).ennreal_ofReal.comp measurable_fst).mul
      ((measurable_norm.comp hg).ennreal_ofReal.comp measurable_snd)).mul
      (AdmissibleTests.measurable_covariance μ hK)
  have hJ : Measurable J := (hH.comp measurable_snd).mul
    ((hU.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hU.comp (measurable_fst.prodMk measurable_snd.snd)))
  calc
    _ = ∫⁻ a, ∫⁻ b, ∫⁻ z, ∫⁻ z', J ((a,b),(z,z')) ∂μ ∂μ ∂ν ∂P := by
      apply lintegral_congr
      intro a
      let F_a := fun q : X × Y ↦ F ((a,q.1),q.2)
      have hFa : Measurable F_a := hF.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hraw : Measurable (fun q : X × Y ↦ g q.1 * F_a q) :=
        (hg.comp measurable_fst).mul hFa
      rw [product_energy_expected μ ν hK hL _ hraw]
      simp_rw [priorPotential_weighted ν F_a g]
      apply lintegral_congr
      intro b
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro z'
      change (ENNReal.ofReal |g z| * U ((a,b),z)) *
        (ENNReal.ofReal |g z'| * U ((a,b),z')) * AdmissibleTests.covariance μ K z z' = _
      unfold J H
      ac_rfl
    _ = ∫⁻ q : A × Y, ∫⁻ zz : X × X, J (q,zz) ∂μ.prod μ ∂P.prod ν := by
      rw [lintegral_prod _ hJ.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact (lintegral_prod _ (hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = ∫⁻ zz : X × X, ∫⁻ q : A × Y, J (q,zz) ∂P.prod ν ∂μ.prod μ :=
      lintegral_lintegral_swap (f := fun q zz ↦ J (q,zz)) hJ.aemeasurable
    _ = _ := by
      have hJ' : Measurable (fun q : (X × X) × (A × Y) ↦ J (q.2,q.1)) :=
        hJ.comp measurable_swap
      rw [lintegral_prod _ hJ'.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro z'
      change (∫⁻ q : A × Y, H (z,z')*(U (q,z)*U (q,z')) ∂P.prod ν) = _
      have hmul : Measurable (fun q : A × Y ↦ U (q,z) * U (q,z')) :=
        (hU.comp (measurable_id.prodMk measurable_const)).mul
          (hU.comp (measurable_id.prodMk measurable_const))
      exact lintegral_const_mul _ hmul

end BCCK.WeightedMixedCovariance
