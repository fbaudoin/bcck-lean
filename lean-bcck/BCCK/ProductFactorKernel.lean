module
public import BCCK.ProductCovarianceTensor
public import BCCK.CovariancePairing

/-! # Literal product factor kernels and original full-test transforms

The original product factor has the product covariance, absolute potential,
energy and signed potential. Every elementary product of original full tests
is genuinely admissible and retains the actual algebraic factor-tensor
transform. Extended-real infinities retain the original conventions.
General joint-test density remains a separate application.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.ProductFactorKernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))

/-- The literal original factorwise product, without modifying infinite values. -/
def kernel (a b : X × Y) : ℝ≥0∞ := K a.1 b.1 * L a.2 b.2

include hK hL

/-- Original joint factor measurability gives product-kernel measurability. -/
theorem measurable_kernel : Measurable (Function.uncurry (kernel (K := K) (L := L))) :=
  (hK.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hL.comp (measurable_fst.snd.prodMk measurable_snd.snd))

omit [SFinite μ] in
/-- Genuine Tonelli factors the actual extended covariance on original product measures. -/
theorem covariance (a b : X × Y) :
    AdmissibleTests.covariance (μ.prod ν) (kernel (K := K) (L := L)) a b =
      AdmissibleTests.covariance μ K a.1 b.1 * AdmissibleTests.covariance ν L a.2 b.2 := by
  simp only [AdmissibleTests.covariance, kernel]
  have he : (fun z : X × Y ↦ K z.1 a.1 * L z.2 a.2 * (K z.1 b.1 * L z.2 b.2)) =
      fun z ↦ (K z.1 a.1 * K z.1 b.1) * (L z.2 a.2 * L z.2 b.2) := by
    funext z
    ring
  rw [he]
  exact lintegral_prod_mul
    (((hK.comp (measurable_id.prodMk measurable_const)).mul
      (hK.comp (measurable_id.prodMk measurable_const))).aemeasurable)
    (((hL.comp (measurable_id.prodMk measurable_const)).mul
      (hL.comp (measurable_id.prodMk measurable_const))).aemeasurable)

omit [SFinite μ] in
/-- The actual absolute transform of a product test is the product of the factor transforms. -/
theorem absolutePotential {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (a : X × Y) :
    AdmissibleTests.absolutePotential (μ.prod ν) (kernel (K := K) (L := L))
      (fun z ↦ f z.1 * g z.2) a =
      AdmissibleTests.absolutePotential μ K f a.1 *
        AdmissibleTests.absolutePotential ν L g a.2 := by
  simp only [AdmissibleTests.absolutePotential, kernel, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _)]
  have he : (fun z : X × Y ↦ K a.1 z.1 * L a.2 z.2 *
      (ENNReal.ofReal |f z.1| * ENNReal.ofReal |g z.2|)) =
      fun z ↦ (K a.1 z.1 * ENNReal.ofReal |f z.1|) *
        (L a.2 z.2 * ENNReal.ofReal |g z.2|) := by
    funext z
    ring
  rw [he]
  exact lintegral_prod_mul
    (((hK.comp (measurable_const.prodMk measurable_id)).mul
      hf.norm.ennreal_ofReal).aemeasurable)
    (((hL.comp (measurable_const.prodMk measurable_id)).mul
      hg.norm.ennreal_ofReal).aemeasurable)

/-- The exact original absolute covariance energy factors, including possible infinities. -/
theorem energy {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    AdmissibleTests.energy (μ.prod ν) (kernel (K := K) (L := L)) (fun z ↦ f z.1 * g z.2) =
      AdmissibleTests.energy μ K f * AdmissibleTests.energy ν L g := by
  have hfg : Measurable (fun z : X × Y ↦ f z.1 * g z.2) := by fun_prop
  rw [AdmissibleTests.energy_eq_square (μ.prod ν) (measurable_kernel hK hL) hfg]
  simp_rw [absolutePotential μ ν hK hL hf hg, mul_pow]
  rw [lintegral_prod_mul
    ((AdmissibleTests.measurable_absolutePotential μ hK hf).pow_const 2).aemeasurable
    ((AdmissibleTests.measurable_absolutePotential ν hL hg).pow_const 2).aemeasurable,
    ← AdmissibleTests.energy_eq_square μ hK hf,
    ← AdmissibleTests.energy_eq_square ν hL hg]

omit hK hL in
/-- The literal signed product integral factors under the original Bochner convention. -/
theorem potential (f : X → ℝ) (g : Y → ℝ) (a : X × Y) :
    AdmissiblePotential.potential (μ.prod ν) (kernel (K := K) (L := L))
      (fun z ↦ f z.1 * g z.2) a =
      AdmissiblePotential.potential μ K f a.1 * AdmissiblePotential.potential ν L g a.2 := by
  simp only [AdmissiblePotential.potential, kernel, ENNReal.toReal_mul]
  have he : (fun z : X × Y ↦ ((K a.1 z.1).toReal * (L a.2 z.2).toReal) * (f z.1 * g z.2)) =
      fun z ↦ ((K a.1 z.1).toReal * f z.1) * ((L a.2 z.2).toReal * g z.2) := by
    funext z
    ring
  rw [he]
  exact integral_prod_mul (μ := μ) (ν := ν)
    (fun u : X ↦ (K a.1 u).toReal * f u) (fun v : Y ↦ (L a.2 v).toReal * g v)

/-- Every elementary product of original full tests is genuinely in the full joint class. -/
def test (f : AdmissibleTests.space μ hK) (g : AdmissibleTests.space ν hL) :
    AdmissibleTests.space (μ.prod ν) (measurable_kernel hK hL) :=
  ⟨fun z ↦ (f : X → ℝ) z.1 * (g : Y → ℝ) z.2,
    (f.property.1.comp measurable_fst).mul (g.property.1.comp measurable_snd), by
      rw [energy μ ν hK hL f.property.1 g.property.1]
      exact ENNReal.mul_lt_top f.property.2 g.property.2⟩
/-- Genuine factor-indicator admissibility gives a genuine admissible rectangle cutoff. -/
theorem admissible_indicator_prod (A : Set X) (B : Set Y)
    (ha : AdmissibleTests.Admissible μ K (A.indicator (fun _ ↦ (1 : ℝ))))
    (hb : AdmissibleTests.Admissible ν L (B.indicator (fun _ ↦ (1 : ℝ)))) :
    AdmissibleTests.Admissible (μ.prod ν) (kernel (K := K) (L := L))
      ((A ×ˢ B).indicator (fun _ ↦ (1 : ℝ))) := by
  have he : (fun q : X × Y ↦ A.indicator (fun _ ↦ (1 : ℝ)) q.1 *
      B.indicator (fun _ ↦ (1 : ℝ)) q.2) = (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) := by
    funext q
    by_cases hx : q.1 ∈ A <;> by_cases hy : q.2 ∈ B <;> simp [hx,hy]
  rw [← he]
  exact (test μ ν hK hL ⟨_,ha⟩ ⟨_,hb⟩).property

section SigmaFinite
variable [SigmaFinite μ] [SigmaFinite ν]

/-- The full joint transform equals the ACTUAL original factor-tensor transform. -/
theorem transform_test (f : AdmissibleTests.space μ hK) (g : AdmissibleTests.space ν hL) :
    AdmissiblePotential.transform (μ.prod ν) (measurable_kernel hK hL) (test μ ν hK hL f g) =
      ProductCovarianceTensor.transform μ ν (AdmissiblePotential.transform μ hK)
        (AdmissiblePotential.transform ν hL) (f ⊗ₜ[ℝ] g) := by
  rw [ProductCovarianceTensor.transform_tmul]
  apply Lp.ext
  have hf := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (AdmissiblePotential.transform_ae_eq μ hK f)
  have hg := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
    (AdmissiblePotential.transform_ae_eq ν hL g)
  have hj := AdmissiblePotential.transform_ae_eq (μ.prod ν) (measurable_kernel hK hL)
    (test μ ν hK hL f g)
  have hr := PAM.L2Fubini.row_ae_eq μ ν
    (AdmissiblePotential.transform ν hL g) (AdmissiblePotential.transform μ hK f)
  filter_upwards [hf,hg,hj,hr] with q hf hg hj hr
  rw [hj,hr]
  change AdmissiblePotential.potential (μ.prod ν) (kernel (K := K) (L := L))
    (fun z ↦ (f : X → ℝ) z.1 * (g : Y → ℝ) z.2) q = _
  rw [potential]
  exact congrArg₂ (fun a b : ℝ ↦ a*b) hf.symm hg.symm
end SigmaFinite
end BCCK.ProductFactorKernel
