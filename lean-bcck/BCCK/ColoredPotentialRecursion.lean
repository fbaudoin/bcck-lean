module
public import BCCK.ColoredHeatPriorPotential
public import BCCK.ProductPotentialFubini
/-! # Actual signed-potential recursion of original colored heat chains

The literal raw last-slot heat recursion and full admissible spatial Fubini
give the signed-potential recursion on the original finite time-space measure.
Actual source energy derives the needed spatial admissibility, and proved
joint measurability justifies the passage from iterated to product a.e. claims.
This is a scalar deterministic identity. The stochastic recursion is not treated in this file.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredPotentialRecursion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (γ : ℝ) (u₀ : X → ℝ) (β : ℝ)
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p)
local notation "Pot" => ColoredHeatPriorPotential.potential μ p γ u₀ β

/-- The literal last-slot heat coefficient, retaining its strict positive-time cutoff. -/
def rawLast (n : ℕ) (T : ℝ) (x : X) (a : Fin (n+1) → ℝ) (y : X) : ℝ :=
  β * AdditiveHeatConvolution.kernel p T x (a (Fin.last n),y)

omit [SigmaFinite μ] in
/-- The original raw chain splits into its exact last coefficient and original prefix. -/
theorem raw_last (n : ℕ) (T : ℝ) (x : X) (a : Fin (n+1) → ℝ)
    (y : X) (z : Fin n → X) :
    ColoredHeatTensor.raw μ p u₀ β (n+1) T x
      (a,(ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)) =
      rawLast p β n T x a y * ColoredHeatTensor.raw μ p u₀ β n (a (Fin.last n)) y
        ((fun i ↦ a i.castSucc),z) := by
  have h := ColoredHeatChainMeasure.separatedChain_last p v₀ β n T x a
    ((ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z))
  have hx : (((ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)) (Fin.last n),
      fun i ↦ ((ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)) i.castSucc) = (y,z) :=
    (ColoredHeatChainMeasure.splitLast_apply n _).symm.trans
      ((ColoredHeatChainMeasure.splitLast (X := X) n).apply_symm_apply (y,z))
  rw [hx] at h
  exact h

variable (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

include hp in
/-- Full spatial admissibility gives the genuine signed last-factor potential recursion. -/
theorem potential_last (n : ℕ) (T : ℝ) (x : X) (a : Fin (n+1) → ℝ)
    (hf : AdmissibleTests.Admissible (PX (n+1)) (FK (n+1))
      (fun b ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x (a,b))) :
    ∀ᵐ b ∂PX (n+1),
      Pot (n+1) T x (fun i ↦ (a i,b i)) =
      ∫ y, (RieszKernel.kernel γ p (b (Fin.last n)) y).toReal *
        (rawLast p β n T x a y * Pot n (a (Fin.last n)) y
          (fun i ↦ (a i.castSucc,b i.castSucc))) ∂μ := by
  have h := ProductPotentialFubini.potential_last μ (RieszKernel.measurable γ p hp) n
    (fun b ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x (a,b)) hf
  filter_upwards [h] with b hb
  change AdmissiblePotential.potential (PX (n+1)) (FK (n+1))
    (fun b ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x (a,b)) b = _
  rw [hb]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (RieszKernel.kernel γ p (b (Fin.last n)) y).toReal *
    AdmissiblePotential.potential (PX n) (FK n)
      (fun z ↦ ColoredHeatTensor.raw μ p u₀ β (n+1) T x
        (a,(ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)))
      (fun i ↦ b i.castSucc) = _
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


/-- The actual signed spatial last-factor integral on separated original coordinates. -/
def lastIntegral (n : ℕ) (T : ℝ) (x : X)
    (q : (Fin (n+1) → ℝ) × (Fin (n+1) → X)) : ℝ :=
  ∫ y, (RieszKernel.kernel γ p (q.2 (Fin.last n)) y).toReal *
    (rawLast p β n T x q.1 y * Pot n (q.1 (Fin.last n)) y
      (fun i ↦ (q.1 i.castSucc,q.2 i.castSucc))) ∂μ

variable (k : SourceHeatKernelProperties.Properties μ p) (h₀ : Measurable u₀)

include k h₀ in
/-- The actual last-factor signed integral is jointly measurable on original coordinates. -/
theorem measurable_lastIntegral (n : ℕ) (T : ℝ) (x : X) :
    Measurable (lastIntegral μ p γ u₀ β n T x) := by
  let f (q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X)) : ℝ :=
    (RieszKernel.kernel γ p (q.1.2 (Fin.last n)) q.2).toReal *
      (rawLast p β n T x q.1.1 q.2 * Pot n (q.1.1 (Fin.last n)) q.2
        (fun i : Fin n ↦ (q.1.1 i.castSucc,q.1.2 i.castSucc)))
  have hA : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      (q.1.2 (Fin.last n),q.2)) := by fun_prop
  have hB : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      (q.1.1 (Fin.last n),q.2)) := by fun_prop
  have hC : Measurable (fun q : (((Fin (n+1) → ℝ) × (Fin (n+1) → X)) × X) ↦
      ((q.1.1 (Fin.last n),q.2),
        fun i : Fin n ↦ (q.1.1 i.castSucc,q.1.2 i.castSucc))) := by fun_prop
  have hf : Measurable f :=
    ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp hA).mul
      ((measurable_const.mul
        ((AdditiveHeatConvolution.measurable_kernel p k.measurable T x).comp hB)).mul
        ((ColoredHeatPriorPotential.measurable_potential μ p k γ u₀ h₀ β n).comp hC))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

include k h₀ in
/-- The original separated signed source potential is jointly measurable. -/
theorem measurable_separated_potential (n : ℕ) (T : ℝ) (x : X) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
      Pot n T x (fun i ↦ (q.1 i,q.2 i))) := by
  have h := (ColoredHeatPriorPotential.measurable_potential μ p k γ u₀ h₀ β n).comp
    ((show Measurable (fun _ : (Fin n → ℝ) × (Fin n → X) ↦ (T,x)) from
      measurable_const).prodMk (WhiteTupleMeasureSplit.split (X := X) n).symm.measurable)
  exact h

variable (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (hb : MemLp u₀ ∞ μ)

include k h₀ hu hγ hγr hC hD hb in
/-- Derived source energy gives the exact scalar signed-potential recursion a.e. on original tuples.
-/
theorem source_recursion (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ w ∂WhiteHeatChainMeasure.tuple μ (n+1),
      Pot (n+1) T x w = lastIntegral μ p γ u₀ β n T x
        ((WhiteTupleMeasureSplit.split (X := X) (n+1)) w) := by
  have hraw := ColoredHeatTensor.measurable_raw μ p k.measurable u₀ h₀ β (n+1) T x
  have he := ColoredHeatTensor.energy_lt_top μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β (n+1) T hT x
  have ha := JointCovarianceEnergy.admissible_ae (PX (n+1))
    (FiniteFactorKernel.measurable_kernel (RieszKernel.measurable γ p k.measurable) (n+1))
    (PositiveTimePiL2Equivalence.realMeasure (n+1)) hraw he
  have hi : ∀ᵐ a ∂PositiveTimePiL2Equivalence.realMeasure (n+1), ∀ᵐ b ∂PX (n+1),
      Pot (n+1) T x (fun i ↦ (a i,b i)) = lastIntegral μ p γ u₀ β n T x (a,b) := by
    filter_upwards [ha] with a ha
    exact potential_last μ p γ u₀ β k.measurable n T x a ha
  have hL := measurable_separated_potential μ p γ u₀ β k h₀ (n+1) T x
  have hR := measurable_lastIntegral μ p γ u₀ β k h₀ n T x
  have hprod := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL hR)).mpr hi
  exact (WhiteTupleMeasureSplit.measurePreserving_split μ (n+1)).quasiMeasurePreserving.ae hprod

end BCCK.ColoredPotentialRecursion
