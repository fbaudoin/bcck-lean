module
public import PAM.GaussianMehlerLp
public import Mathlib.Probability.ProductMeasure
/-! # Genuine arbitrary-product Gaussian copied mixing and L² averaging

The actual two-sequence product law is rearranged through proved measurable
curry/transpose equivalences. Coordinatewise Gaussian mixing is therefore
measure preserving for any index type. The generic ProductAverage construction
then gives a literal copied-section L² contraction, positivity preservation,
and conserved expectation. No conditional infinite-product absolute continuity,
strict positivity, tail measurability or original-noise identification is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.GaussianProductMix
/-- The genuine independent standard Gaussian product, with no countability premise. -/
abbrev law (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

/-- Literal coordinatewise mixing of two original independent sequences. -/
def mix {ι : Type*} (a : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i ↦ a*q.1 i + Real.sqrt (1-a^2)*q.2 i

/-- Transpose a genuine independent Gaussian matrix without any dimension assumption. -/
theorem measurePreserving_transpose (ι : Type*) :
    MeasurePreserving (fun x : Fin 2 → ι → ℝ ↦ fun i j ↦ x j i)
      (Measure.pi (fun _ : Fin 2 ↦ law ι))
      (Measure.infinitePi (fun _ : ι ↦ Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1))) := by
  have hunc : MeasurePreserving
      (fun x : Fin 2 → ι → ℝ ↦ fun q : Fin 2 × ι ↦ x q.1 q.2)
      (Measure.infinitePi (fun _ : Fin 2 ↦ law ι))
      (Measure.infinitePi (fun _ : Fin 2 × ι ↦ gaussianReal 0 1)) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry_symm (fun (_ : Fin 2) (_ : ι) ↦ gaussianReal 0 1)⟩
  have hswap : MeasurePreserving
      (fun x : Fin 2 × ι → ℝ ↦ fun q : ι × Fin 2 ↦ x (q.2, q.1))
      (Measure.infinitePi (fun _ : Fin 2 × ι ↦ gaussianReal 0 1))
      (Measure.infinitePi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) :=
    ⟨by fun_prop, Measure.infinitePi_map_piCongrLeft
      (fun _ : ι × Fin 2 ↦ gaussianReal 0 1) (Equiv.prodComm (Fin 2) ι)⟩
  have hcur : MeasurePreserving
      (fun x : ι × Fin 2 → ℝ ↦ fun i j ↦ x (i, j))
      (Measure.infinitePi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1))
      (Measure.infinitePi (fun _ : ι ↦ Measure.infinitePi (fun _ : Fin 2 ↦ gaussianReal 0 1))) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry (fun (_ : ι) (_ : Fin 2) ↦ gaussianReal 0 1)⟩
  simpa only [Measure.infinitePi_eq_pi, Function.comp_def] using hcur.comp (hswap.comp hunc)

/-- Two original independent coordinate sequences form the actual independent pair law. -/
theorem measurePreserving_pair (ι : Type*) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (q.1 i, q.2 i))
      ((law ι).prod (law ι))
      (Measure.infinitePi (fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  have hfirst := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ law ι)).symm
  have hlast : MeasurePreserving
      (fun x : ι → Fin 2 → ℝ ↦ fun i ↦ (x i 0, x i 1))
      (Measure.infinitePi (fun _ : ι ↦ Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)))
      (Measure.infinitePi (fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _
      (f := fun (_ : ι) (z : Fin 2 → ℝ) ↦ (z 0, z 1)) (fun _ ↦ by fun_prop)]
    congr 1
    funext i
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
  exact hlast.comp ((measurePreserving_transpose ι).comp hfirst)

/-- Mixing the actual original independent sequence pair preserves its genuine product law. -/
theorem measurePreserving_mix (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) :
    MeasurePreserving (mix (ι := ι) a) ((law ι).prod (law ι)) (law ι) := by
  have hmix : MeasurePreserving
      (fun q : ι → ℝ × ℝ ↦ fun i ↦ PAM.GaussianMehler.mix a (q i))
      (Measure.infinitePi (fun _ : ι ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)))
      (law ι) := by
    refine ⟨by unfold PAM.GaussianMehler.mix; fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ by unfold PAM.GaussianMehler.mix; fun_prop)]
    simp only [(PAM.GaussianMehler.measurePreserving_mix a ha 1).map_eq]
  exact hmix.comp (measurePreserving_pair ι)

/-- The genuine infinite-product copied-average L² operator. -/
def operator (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) :
    Lp ℝ 2 (law ι) →L[ℝ] Lp ℝ 2 (law ι) :=
  (PAM.ProductAverage.operator (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (mix a) (measurePreserving_mix ι a ha)).toContinuousLinearMap

/-- The actual operator retains the literal copied-coordinate section formula. -/
theorem operator_ae_eq (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) (f : Lp ℝ 2 (law ι)) :
    operator ι a ha f =ᵐ[law ι] (fun x ↦ ∫ z, f (mix a (x, z)) ∂law ι) := by
  have he := PAM.ProductAverage.operator_ae_eq (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.compMeasurePreserving (mix a) (measurePreserving_mix ι a ha) f)
  exact he.trans (PAM.ProductAverage.average_congr_ae
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mix ι a ha)))

/-- Section integrability is genuinely derived from the original product L² class. -/
theorem integrable_sections (ι : Type*) (a : ℝ) (ha : |a| ≤ 1)
    (f : Lp ℝ 2 (law ι)) :
    ∀ᵐ x ∂law ι, Integrable (fun z ↦ f (mix a (x, z))) (law ι) :=
  PAM.ProductAverage.integrable_sections (by norm_num)
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_mix ι a ha))

/-- Genuine copied averaging preserves nonnegativity on the original product law. -/
theorem operator_nonneg (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) (f : Lp ℝ 2 (law ι))
    (hn : 0 ≤ᵐ[law ι] f) : 0 ≤ᵐ[law ι] (operator ι a ha f) := by
  have hn' : ∀ᵐ q ∂(law ι).prod (law ι), 0 ≤ f (mix a q) :=
    (measurePreserving_mix ι a ha).quasiMeasurePreserving.ae hn
  filter_upwards [operator_ae_eq ι a ha f, Measure.ae_ae_of_ae_prod hn'] with x hx hn
  rw [hx]
  exact integral_nonneg_of_ae hn

/-- The constructed product-law operator is an actual L² contraction. -/
theorem norm_operator_le (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) (f : Lp ℝ 2 (law ι)) :
    ‖operator ι a ha f‖ ≤ ‖f‖ :=
  (PAM.ProductAverage.norm_value_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _).trans_eq
    (Lp.norm_compMeasurePreserving f (measurePreserving_mix ι a ha))

/-- The original product-law expectation is conserved by genuine copied mixing. -/
theorem integral_operator (ι : Type*) (a : ℝ) (ha : |a| ≤ 1) (f : Lp ℝ 2 (law ι)) :
    (∫ x, operator ι a ha f x ∂law ι) = ∫ x, f x ∂law ι := by
  have hi : Integrable (fun q ↦ f (mix a q)) ((law ι).prod (law ι)) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_mix ι a ha)).integrable (by norm_num)
  calc
    _ = ∫ x, ∫ z, f (mix a (x, z)) ∂law ι ∂law ι :=
      integral_congr_ae (operator_ae_eq ι a ha f)
    _ = ∫ q, f (mix a q) ∂(law ι).prod (law ι) := (integral_prod _ hi).symm
    _ = ∫ x, f x ∂law ι :=
      by
        rw [← integral_map (measurePreserving_mix ι a ha).measurable.aemeasurable
          ((measurePreserving_mix ι a ha).map_eq.symm ▸ Lp.aestronglyMeasurable f),
          (measurePreserving_mix ι a ha).map_eq]

end BCCK.GaussianProductMix
