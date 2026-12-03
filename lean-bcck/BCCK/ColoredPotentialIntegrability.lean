module
public import BCCK.ProductPotentialRows
public import BCCK.ColoredPotentialRecursion

/-! # Actual outer integrability and last-time sections of colored source potentials

Source covariance energy and the genuine last-factor integral give actual
absolute outer integrability. Measurable finite-integral sets justify the
product a.e. passage. Literal original coordinate transports then give
real-time/spatial/prior a.e. sections of the exact signed source recursion.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace BCCK.ColoredPotentialIntegrability
open BCCK.ColoredPotentialRecursion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (γ : ℝ) (u₀ : X → ℝ) (β : ℝ)
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "Pot" => ColoredHeatPriorPotential.potential μ p γ u₀ β

/-- The literal original signed last-factor source potential integrand. -/
def integrand (n : ℕ) (T : ℝ) (x : X)
    (q : (Fin (n+1) → ℝ) × (Fin (n+1) → X)) (y : X) : ℝ :=
  (RieszKernel.kernel γ p (q.2 (Fin.last n)) y).toReal *
    (rawLast p β n T x q.1 y * Pot n (q.1 (Fin.last n)) y
      (fun i ↦ (q.1 i.castSucc,q.2 i.castSucc)))

/-- The same actual integrand in original last-time/spatial/prior coordinates. -/
def rowIntegrand (n : ℕ) (T : ℝ) (x : X) (s : ℝ) (z : X)
    (w : Fin n → ℝ × X) (y : X) : ℝ :=
  (RieszKernel.kernel γ p z y).toReal *
    (β * AdditiveHeatConvolution.kernel p T x (s,y) * Pot n s y w)

omit [SigmaFinite μ] in
/-- The genuine last-coordinate transport preserves every literal source integrand. -/
theorem integrand_split (n : ℕ) (T : ℝ) (x : X) (s : ℝ) (z : X)
    (w : Fin n → ℝ × X) :
    integrand μ p γ u₀ β n T x
      ((WhiteTupleMeasureSplit.split (X := X) (n+1))
        ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z,w))) =
      rowIntegrand μ p γ u₀ β n T x s z w := by
  have he := (WhiteTemporalRows.lastSplit (X := X) n).apply_symm_apply (s,z,w)
  rw [WhiteTemporalRows.lastSplit_apply] at he
  exact congrArg (fun q : ℝ × (X × (Fin n → ℝ × X)) ↦
    rowIntegrand μ p γ u₀ β n T x q.1 q.2.1 q.2.2) he

variable (k : SourceHeatKernelProperties.Properties μ p) (h₀ : Measurable u₀)

include k h₀ in
/-- The actual last-factor integrand is jointly measurable, before integrability is derived. -/
theorem measurable_integrand (n : ℕ) (T : ℝ) (x : X) :
    Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      integrand μ p γ u₀ β n T x q.1 q.2) := by
  have hA : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      (q.1.2 (Fin.last n),q.2)) := by fun_prop
  have hB : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      (q.1.1 (Fin.last n),q.2)) := by fun_prop
  have hC : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      ((q.1.1 (Fin.last n),q.2),
        fun i : Fin n ↦ (q.1.1 i.castSucc,q.1.2 i.castSucc))) := by fun_prop
  exact ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp hA).mul
    ((measurable_const.mul
      ((AdditiveHeatConvolution.measurable_kernel p k.measurable T x).comp hB)).mul
      ((ColoredHeatPriorPotential.measurable_potential μ p k γ u₀ h₀ β n).comp hC))

include k in
/-- Original full spatial admissibility derives the exact last-factor integrability. -/
theorem integrable_last (n : ℕ) (T : ℝ) (x : X) (a : Fin (n+1) → ℝ)
    (hf : AdmissibleTests.Admissible (PX (n+1)) (FK (n+1))
      (fun b ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x (a,b))) :
    ∀ᵐ b ∂PX (n+1), Integrable (integrand μ p γ u₀ β n T x (a,b)) μ := by
  have h := ProductPotentialRows.integrable_last μ
    (RieszKernel.measurable γ p k.measurable) n
    (fun b ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x (a,b)) hf
  filter_upwards [h] with b hb
  have heq : (fun y ↦ (RieszKernel.kernel γ p (b (Fin.last n)) y).toReal *
      AdmissiblePotential.potential (PX n) (FK n)
        (fun z ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x
          (a,(ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)))
        (fun i ↦ b i.castSucc)) = integrand μ p γ u₀ β n T x (a,b) := by
    funext y
    apply congrArg ((RieszKernel.kernel γ p (b (Fin.last n)) y).toReal * ·)
    have he : (fun z ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x
        (a,(ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z))) =
        rawLast p β n T x a y •
          (fun z ↦ ColoredHeatTensor.raw μ p u₀ β n (a (Fin.last n)) y
            ((fun i ↦ a i.castSucc),z)) := by
      funext z
      exact raw_last μ p u₀ β n T x a y z
    rw [he, AdmissiblePotential.potential_smul]
    rfl
  exact heq ▸ hb

variable (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (hb : MemLp u₀ ∞ μ)

include k h₀ hu hγ hγr hC hD hb in
/-- Source energy derives actual outer integrability a.e. on the original full mixed tuple. -/
theorem source_integrable (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ w ∂WhiteHeatChainMeasure.tuple μ (n+1),
      Integrable (integrand μ p γ u₀ β n T x
        ((WhiteTupleMeasureSplit.split (X := X) (n+1)) w)) μ := by
  have hraw := ColoredHeatTensor.measurable_raw μ p k.measurable u₀ h₀ β (n+1) T x
  have he := ColoredHeatTensor.energy_lt_top μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β (n+1) T hT x
  have ha := JointCovarianceEnergy.admissible_ae (PX (n+1))
    (FiniteFactorKernel.measurable_kernel (RieszKernel.measurable γ p k.measurable) (n+1))
    (PositiveTimePiL2Equivalence.realMeasure (n+1)) hraw he
  have hi : ∀ᵐ a ∂PositiveTimePiL2Equivalence.realMeasure (n+1), ∀ᵐ b ∂PX (n+1),
      Integrable (integrand μ p γ u₀ β n T x (a,b)) μ := by
    filter_upwards [ha] with a ha
    exact integrable_last μ p γ u₀ β k n T x a ha
  have hs := ProductPotentialRows.measurableSet_integrable_sections μ
    (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      integrand μ p γ u₀ β n T x q.1 q.2)
    (measurable_integrand μ p γ u₀ β k h₀ n T x)
  have hprod := (Measure.ae_prod_iff_ae_ae hs).mpr hi
  exact (WhiteTupleMeasureSplit.measurePreserving_split μ (n+1)).quasiMeasurePreserving.ae hprod

include k h₀ hu hγ hγr hC hD hb in
/-- Genuine last-slot transport retains actual real-time/spatial/prior integral existence. -/
theorem row_integrable (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ᵐ z ∂μ,
      ∀ᵐ w ∂WhiteHeatChainMeasure.tuple μ n,
        Integrable (rowIntegrand μ p γ u₀ β n T x s z w) μ := by
  have h := source_integrable μ p γ u₀ β k h₀ r C hu hγ hγr hC hD hb n T hT x
  have hp := ((WhiteTemporalRows.measurePreserving_lastSplit μ n).symm
    (WhiteTemporalRows.lastSplit (X := X) n)).quasiMeasurePreserving.ae h
  have hp' : ∀ᵐ q ∂TemporalNoise.timeMeasure.prod
      (μ.prod (WhiteHeatChainMeasure.tuple μ n)),
      Integrable (rowIntegrand μ p γ u₀ β n T x q.1 q.2.1 q.2.2) μ := by
    filter_upwards [hp] with q hq
    exact (integrand_split μ p γ u₀ β n T x q.1 q.2.1 q.2.2) ▸ hq
  have hs := Measure.ae_ae_of_ae_prod hp'
  filter_upwards [hs] with s hs
  exact Measure.ae_ae_of_ae_prod hs

include k h₀ hu hγ hγr hC hD hb in
/-- The original source signed-potential recursion retains its actual last-time sections. -/
theorem row_recursion (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ᵐ z ∂μ,
      ∀ᵐ w ∂WhiteHeatChainMeasure.tuple μ n,
        Pot (n+1) T x ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z,w)) =
          ∫ y, rowIntegrand μ p γ u₀ β n T x s z w y ∂μ := by
  have h := ColoredPotentialRecursion.source_recursion μ p γ u₀ β k h₀
    r C hu hγ hγr hC hD hb n T hT x
  have hp := ((WhiteTemporalRows.measurePreserving_lastSplit μ n).symm
    (WhiteTemporalRows.lastSplit (X := X) n)).quasiMeasurePreserving.ae h
  have hp' : ∀ᵐ q ∂TemporalNoise.timeMeasure.prod
      (μ.prod (WhiteHeatChainMeasure.tuple μ n)),
      Pot (n+1) T x ((WhiteTemporalRows.lastSplit (X := X) n).symm q) =
        ∫ y, rowIntegrand μ p γ u₀ β n T x q.1 q.2.1 q.2.2 y ∂μ := by
    filter_upwards [hp] with q hq
    have he := congrArg (fun f : X → ℝ ↦ ∫ y, f y ∂μ)
      (integrand_split μ p γ u₀ β n T x q.1 q.2.1 q.2.2)
    exact hq.trans he
  have hs := Measure.ae_ae_of_ae_prod hp'
  filter_upwards [hs] with s hs
  exact Measure.ae_ae_of_ae_prod hs

end BCCK.ColoredPotentialIntegrability
