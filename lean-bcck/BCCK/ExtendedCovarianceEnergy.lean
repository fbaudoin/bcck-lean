module

public import BCCK.RandomCovarianceEnergy
public import BCCK.ProductFactorKernel
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Genuine extended-valued prior-potential energy recursion

Hölder and Tonelli handle infinite intermediate absolute potentials directly.
Full nonseparated product covariance energy is controlled by actual earlier
time-integrated prior spatial energy, without representing temporal whiteness
by a scalar kernel or normalizing earlier coordinates to probability.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ExtendedCovarianceEnergy
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)

theorem pair_bound (U : Ω × X → ℝ≥0∞) (hU : Measurable U) (M : ℝ≥0∞)
    (hsecond : ∀ y, (∫⁻ ω, U (ω, y) ^ 2 ∂P) ≤ M) (y z : X) :
    (∫⁻ ω, U (ω, y) * U (ω, z) ∂P) ≤ M := by
  have hy : AEMeasurable (fun ω : Ω ↦ U (ω, y)) P :=
    (hU.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hz : AEMeasurable (fun ω : Ω ↦ U (ω, z)) P :=
    (hU.comp (measurable_id.prodMk measurable_const)).aemeasurable
  calc
    _ ≤ (∫⁻ ω, U (ω, y) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, U (ω, z) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hy hz
    _ ≤ M ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)) := by
      apply mul_le_mul'
      · exact ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using hsecond y)
          (by norm_num)
      · exact ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using hsecond z)
          (by norm_num)
    _ = M := by
      rw [← ENNReal.rpow_add_of_nonneg (1 / (2 : ℝ)) (1 / (2 : ℝ)) (by norm_num) (by norm_num)]
      norm_num


variable (μ : Measure X) [SFinite μ] [SFinite P]

theorem weighted_energy_le (C : X × X → ℝ≥0∞) (hC : Measurable C)
    (g : X → ℝ≥0∞) (hg : Measurable g)
    (U : Ω × X → ℝ≥0∞) (hU : Measurable U) (M : ℝ≥0∞)
    (hsecond : ∀ y, (∫⁻ ω, U (ω, y) ^ 2 ∂P) ≤ M) :
    (∫⁻ ω, ∫⁻ y, ∫⁻ z,
      (g y * U (ω, y)) * (g z * U (ω, z)) * C (y, z) ∂μ ∂μ ∂P) ≤
      M * ∫⁻ y, ∫⁻ z, g y * g z * C (y, z) ∂μ ∂μ := by
  let W : X × X → ℝ≥0∞ := fun q ↦ g q.1 * g q.2 * C q
  let F : Ω × (X × X) → ℝ≥0∞ := fun q ↦
    W q.2 * (U (q.1, q.2.1) * U (q.1, q.2.2))
  have hW : Measurable W := ((hg.comp measurable_fst).mul
    (hg.comp measurable_snd)).mul hC
  have hF : Measurable F := (hW.comp measurable_snd).mul
    ((hU.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hU.comp (measurable_fst.prodMk measurable_snd.snd)))
  calc
    _ = ∫⁻ ω, ∫⁻ q, F (ω, q) ∂μ.prod μ ∂P := by
      apply lintegral_congr
      intro ω
      have hFw : Measurable (fun q : X × X ↦ F (ω, q)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hFw.aemeasurable]
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro z
      dsimp [F, W]
      ring
    _ = ∫⁻ q, ∫⁻ ω, F (ω, q) ∂P ∂μ.prod μ :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ q, W q * (∫⁻ ω, U (ω, q.1) * U (ω, q.2) ∂P) ∂μ.prod μ := by
      apply lintegral_congr
      intro q
      have hm : Measurable (fun ω : Ω ↦ U (ω, q.1) * U (ω, q.2)) :=
        (hU.comp (measurable_id.prodMk measurable_const)).mul
          (hU.comp (measurable_id.prodMk measurable_const))
      exact lintegral_const_mul (W q) hm
    _ ≤ ∫⁻ q, W q * M ∂μ.prod μ := by
      apply lintegral_mono
      intro q
      exact mul_le_mul' le_rfl (pair_bound P U hU M hsecond q.1 q.2)
    _ = _ := by
      rw [lintegral_mul_const _ hW, mul_comm]
      congr 1
      exact lintegral_prod _ hW.aemeasurable


theorem square_potential_integral {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ 2 ∂μ) =
      ∫⁻ y, ∫⁻ z, f y * f z * AdmissibleTests.covariance μ K y z ∂μ ∂μ := by
  have hm (x : X) : Measurable (fun y ↦ K x y * f y) :=
    (hK.comp (measurable_const.prodMk measurable_id)).mul hf
  have hthree : Measurable (fun q : X × X ↦
      ∫⁻ z, (K q.1 q.2 * f q.2) * (K q.1 z * f z) ∂μ) := by
    apply Measurable.lintegral_prod_right
    exact ((hK.comp (measurable_fst.fst.prodMk measurable_fst.snd)).mul
      (hf.comp measurable_fst.snd)).mul
      ((hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hf.comp measurable_snd))
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, (K x y * f y) * (K x z * f z) ∂μ ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      rw [pow_two]
      exact (lintegral_lintegral_mul (hm x).aemeasurable (hm x).aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, ∫⁻ z, (K x y * f y) * (K x z * f z) ∂μ ∂μ ∂μ :=
      lintegral_lintegral_swap hthree.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have hswap : Measurable (fun q : X × X ↦
          (K q.1 y * f y) * (K q.1 q.2 * f q.2)) :=
        (((hK.comp (measurable_id.prodMk measurable_const)).comp measurable_fst).mul
          measurable_const).mul (hK.mul (hf.comp measurable_snd))
      rw [lintegral_lintegral_swap hswap.aemeasurable]
      apply lintegral_congr
      intro z
      simp_rw [show ∀ x, (K x y * f y) * (K x z * f z) =
          (f y * f z) * (K x y * K x z) by intro x; ring]
      exact lintegral_const_mul _
        ((hK.comp (measurable_id.prodMk measurable_const)).mul
          (hK.comp (measurable_id.prodMk measurable_const)))


section Product
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
  (F : X × Y → ℝ) (hF : Measurable F)

omit [SFinite μ] in
include hK hL hF in
theorem absolutePotential_product (a : X × Y) :
    AdmissibleTests.absolutePotential (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L)) F a =
      ∫⁻ z, K a.1 z * AdmissibleTests.absolutePotential ν L (fun w ↦ F (z, w)) a.2 ∂μ := by
  unfold AdmissibleTests.absolutePotential
  have hm : Measurable (fun q : X × Y ↦
      (K a.1 q.1 * L a.2 q.2) * ENNReal.ofReal |F q|) :=
    (((hK.comp (measurable_const.prodMk measurable_id)).comp measurable_fst).mul
      ((hL.comp (measurable_const.prodMk measurable_id)).comp measurable_snd)).mul
      hF.norm.ennreal_ofReal
  change (∫⁻ q, (K a.1 q.1 * L a.2 q.2) * ENNReal.ofReal |F q| ∂μ.prod ν) = _
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro z
  simp_rw [mul_assoc]
  exact lintegral_const_mul _
    ((hL.comp (measurable_const.prodMk measurable_id)).mul
      (hF.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal)

def priorPotential (q : Y × X) : ℝ≥0∞ :=
  AdmissibleTests.absolutePotential ν L (fun w ↦ F (q.2, w)) q.1

include hL hF in
theorem measurable_priorPotential : Measurable (priorPotential ν F (L := L)) := by
  apply Measurable.lintegral_prod_right
  exact (hL.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hF.comp (measurable_fst.snd.prodMk measurable_snd)).norm.ennreal_ofReal

include hK hL hF in
theorem product_energy_expected :
    AdmissibleTests.energy (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L)) F =
      ∫⁻ a, ∫⁻ y, ∫⁻ z,
        priorPotential ν F (L := L) (a, y) * priorPotential ν F (L := L) (a, z) *
          AdmissibleTests.covariance μ K y z ∂μ ∂μ ∂ν := by
  rw [AdmissibleTests.energy_eq_square (μ.prod ν)
    (ProductFactorKernel.measurable_kernel hK hL) hF]
  simp_rw [absolutePotential_product μ ν hK hL F hF]
  have hm := (AdmissibleTests.measurable_absolutePotential (μ.prod ν)
    (ProductFactorKernel.measurable_kernel hK hL) hF).pow_const 2
  have hm' : Measurable (fun q : X × Y ↦
      (∫⁻ z, K q.1 z * priorPotential ν F (L := L) (q.2, z) ∂μ) ^ 2) := by
    simpa only [absolutePotential_product μ ν hK hL F hF, priorPotential] using hm
  change (∫⁻ q : X × Y,
    (∫⁻ z, K q.1 z * priorPotential ν F (L := L) (q.2, z) ∂μ) ^ 2 ∂μ.prod ν) = _
  rw [lintegral_prod _ hm'.aemeasurable]
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  apply lintegral_congr
  intro a
  exact square_potential_integral μ hK (fun y ↦ priorPotential ν F (L := L) (a, y))
    ((measurable_priorPotential ν hL F hF).comp (measurable_const.prodMk measurable_id))

omit [MeasurableSpace X] [SFinite ν] in
theorem priorPotential_weighted (g : X → ℝ) (a : Y × X) :
    priorPotential ν (fun q ↦ g q.1 * F q) (L := L) a =
      ENNReal.ofReal |g a.2| * priorPotential ν F (L := L) a := by
  unfold priorPotential AdmissibleTests.absolutePotential
  simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [show ∀ w, L a.1 w * (ENNReal.ofReal |g a.2| * ENNReal.ofReal |F (a.2, w)|) =
      ENNReal.ofReal |g a.2| * (L a.1 w * ENNReal.ofReal |F (a.2, w)|) by intro w; ring]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Product


section Integrated
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
  (F : (Ω × X) × Y → ℝ) (hF : Measurable F)
  (g : X → ℝ) (hg : Measurable g)

def integratedPrior (q : (Ω × Y) × X) : ℝ≥0∞ :=
  ∫⁻ w, L q.1.2 w * ENNReal.ofReal |F ((q.1.1, q.2), w)| ∂ν

include hL hF in
theorem measurable_integratedPrior : Measurable (integratedPrior ν F (L := L)) := by
  apply Measurable.lintegral_prod_right
  exact (hL.comp (measurable_fst.fst.snd.prodMk measurable_snd)).mul
    (hF.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk
      measurable_snd)).norm.ennreal_ofReal

include hK hL hF hg in
theorem integrated_product_weighted_energy_le (M : ℝ≥0∞)
    (hsecond : ∀ y, (∫⁻ a, AdmissibleTests.energy ν L (fun w ↦ F ((a, y), w)) ∂P) ≤ M) :
    (∫⁻ a, AdmissibleTests.energy (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L))
      (fun q ↦ g q.1 * F ((a, q.1), q.2)) ∂P) ≤
      M * AdmissibleTests.energy μ K g := by
  let U := integratedPrior ν F (L := L)
  have hU : Measurable U := measurable_integratedPrior ν hL F hF
  have hs : ∀ y, (∫⁻ ω, U (ω, y) ^ 2 ∂P.prod ν) ≤ M := by
    intro y
    have hm : Measurable (fun q : Ω × Y ↦ U (q, y) ^ 2) :=
      (hU.comp (measurable_id.prodMk measurable_const)).pow_const 2
    rw [lintegral_prod _ hm.aemeasurable]
    have he : (∫⁻ a, ∫⁻ z, U ((a, z), y) ^ 2 ∂ν ∂P) =
        ∫⁻ a, AdmissibleTests.energy ν L (fun w ↦ F ((a, y), w)) ∂P := by
      apply lintegral_congr
      intro a
      exact (AdmissibleTests.energy_eq_square ν hL
        (hF.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id))).symm
    rw [he]
    exact hsecond y
  have hb := weighted_energy_le (P.prod ν) μ
    (Function.uncurry (AdmissibleTests.covariance μ K))
    (AdmissibleTests.measurable_covariance μ hK)
    (fun y ↦ ENNReal.ofReal |g y|) hg.norm.ennreal_ofReal U hU M hs
  have hm : Measurable (fun q : Ω × Y ↦ ∫⁻ y, ∫⁻ z,
      (ENNReal.ofReal |g y| * U (q, y)) *
      (ENNReal.ofReal |g z| * U (q, z)) * AdmissibleTests.covariance μ K y z ∂μ ∂μ) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact ((((hg.comp measurable_fst.snd).norm.ennreal_ofReal).mul
      (hU.comp (measurable_fst.fst.prodMk measurable_fst.snd))).mul
      (((hg.comp measurable_snd).norm.ennreal_ofReal).mul
        (hU.comp (measurable_fst.fst.prodMk measurable_snd)))).mul
        ((AdmissibleTests.measurable_covariance μ hK).comp
          (measurable_fst.snd.prodMk measurable_snd))
  dsimp only [Function.uncurry] at hb
  rw [lintegral_prod _ hm.aemeasurable] at hb
  convert hb using 1
  · apply lintegral_congr
    intro a
    have hraw : Measurable (fun q : X × Y ↦ g q.1 * F ((a, q.1), q.2)) :=
      (hg.comp measurable_fst).mul
        (hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    rw [product_energy_expected μ ν hK hL
      (fun q : X × Y ↦ g q.1 * F ((a, q.1), q.2)) hraw]
    simp_rw [priorPotential_weighted ν _ g]
    rfl
  · rfl
end Integrated

end BCCK.ExtendedCovarianceEnergy
