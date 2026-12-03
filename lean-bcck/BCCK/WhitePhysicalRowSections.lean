module
public import BCCK.WhitePhysicalTensorRows
/-! # Original product sections of completed white chronological rows

The actual row isometry fixes its existing scalar action before lifting the
factor realization. Inverting the original coordinate measure equivalence and
using genuine product sections gives the literal represented tensor on almost
every positive real-time section. No row identity is a premise.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhitePhysicalRowSections
private theorem inverse_comp_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {η : Measure B} (e : A ≃ᵐ B) (he : MeasurePreserving e ν η)
    {f : B → ℝ} {g : A → ℝ} (h : (f ∘ e) =ᵐ[ν] g) : f =ᵐ[η] g ∘ e.symm := by
  have hh := (he.symm e).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hh] with b hb
  simpa only [Function.comp_def, e.apply_symm_apply] using hb

/-- A proved operator diagram retains the actual scalar product-space representative. -/
theorem product_of_read_comp {V K Z A : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [MeasurableSpace Z] [MeasurableSpace A]
    (u : K →ₗᵢ[ℝ] Lp V 2 PAM.HilbertStepEnergy.timeMeasure)
    (η : Measure Z) [SigmaFinite η] (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)
    (ρ : Measure A) (e : A ≃ᵐ ℝ × Z)
    (he : MeasurePreserving e ρ (TemporalNoise.timeMeasure.prod η))
    (g : K →L[ℝ] Lp ℝ 2 ρ)
    (h : (NormedTimeRowRealization.read η J ρ e he).toContinuousLinearMap.comp
      u.toContinuousLinearMap = g) (k : K) :
    NormedTimeRowRealization.product η J (u k) =ᵐ[TemporalNoise.timeMeasure.prod η]
      (fun z ↦ g k (e.symm z)) := by
  have heq := congrArg (fun L ↦ L k) h
  have hp := NormedTimeRowRealization.read_ae η J ρ e he (u k)
  apply inverse_comp_ae e he
  exact hp.symm.trans (Filter.Eventually.of_forall (fun w ↦
    congrArg (fun f : Lp ℝ 2 ρ ↦ f w) heq))

/-- Original time sections retain the actual row vector, with the supplied scalar action. -/
theorem sections_of_read_comp {V K Z A : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [MeasurableSpace Z] [MeasurableSpace A]
    (u : K →ₗᵢ[ℝ] Lp V 2 PAM.HilbertStepEnergy.timeMeasure)
    (η : Measure Z) [SigmaFinite η] (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)
    (ρ : Measure A) (e : A ≃ᵐ ℝ × Z)
    (he : MeasurePreserving e ρ (TemporalNoise.timeMeasure.prod η))
    (g : K →L[ℝ] Lp ℝ 2 ρ)
    (h : (NormedTimeRowRealization.read η J ρ e he).toContinuousLinearMap.comp
      u.toContinuousLinearMap = g) (k : K) :
    ∀ᵐ r ∂TemporalNoise.timeMeasure,
      (fun z ↦ g k (e.symm (r, z))) =ᵐ[η] (J (u k r.toNNReal) : Z → ℝ) := by
  have hp := Measure.ae_ae_eq_curry_of_prod (product_of_read_comp u η J ρ e he g h k)
  have hs := NormedTimeRowRealization.product_sections η J (u k)
  filter_upwards [hp, hs] with r hp hs
  exact hp.symm.trans hs

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- Actual completed white rows retain the full tensor under inverse last-slot splitting. -/
abbrev productRow_ae (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1)) :=
  product_of_read_comp (GivenChronologicalRows.row D basis n)
    (μ.prod (P n)) (WhiteChronologicalRows.value μ D basis n) (P (n + 1))
    (WhiteTemporalRows.lastSplit (X := X) n) (WhiteTemporalRows.measurePreserving_lastSplit μ n)
    ((WhiteHeatTensor.equivalence μ (n + 1)).toLinearIsometry.toContinuousLinearMap.comp
      (GivenChronologicalCreation.Kernel D basis (n + 1)).subtypeₗᵢ.toContinuousLinearMap)
    (WhitePhysicalTensorRows.completion_map_eq μ D basis n) h

/-- A genuine raw tensor representative gives original a.e. time/space/prior row sections. -/
theorem sections_of_tensor_ae (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis (n + 1))
    {F : (Fin (n + 1) → ℝ × X) → ℝ}
    (hF : WhiteHeatTensor.equivalence μ (n + 1) h.val =ᵐ[P (n + 1)] F) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z ↦ F ((WhiteTemporalRows.lastSplit (X := X) n).symm (s, z))) =ᵐ[μ.prod (P n)]
        (WhiteChronologicalRows.value μ D basis n
          (GivenChronologicalRows.row D basis n h s.toNNReal) :
          X × (Fin n → ℝ × X) → ℝ) := by
  have hs := sections_of_read_comp (GivenChronologicalRows.row D basis n)
    (μ.prod (P n)) (WhiteChronologicalRows.value μ D basis n) (P (n + 1))
    (WhiteTemporalRows.lastSplit (X := X) n) (WhiteTemporalRows.measurePreserving_lastSplit μ n)
    ((WhiteHeatTensor.equivalence μ (n + 1)).toLinearIsometry.toContinuousLinearMap.comp
      (GivenChronologicalCreation.Kernel D basis (n + 1)).subtypeₗᵢ.toContinuousLinearMap)
    (WhitePhysicalTensorRows.completion_map_eq μ D basis n) h
  have hf := Measure.ae_ae_eq_curry_of_prod
    (((WhiteTemporalRows.measurePreserving_lastSplit μ n).symm
      (WhiteTemporalRows.lastSplit (X := X) n)).quasiMeasurePreserving.ae_eq_comp hF)
  filter_upwards [hs, hf] with s hs hf
  exact hf.symm.trans hs

end BCCK.WhitePhysicalRowSections
