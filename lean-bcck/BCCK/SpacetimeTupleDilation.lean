module
public import BCCK.ScaledProductMeasure
public import BCCK.SpacetimeNoiseDilation
public import BCCK.TemporalTensorRealization

/-! # Normalized temporal tuple readout after a spatial isometry in every slot -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section

namespace BCCK.SpacetimeTupleDilation
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (a : ℝ) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)
local notation "V" => TemporalNoise.Space H
local notation "ν" => TemporalNoise.timeMeasure
local notation "M" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => SpacetimeNoiseDilation.isometry a ha J
local notation "R" => TemporalTensorRealization.equivalence H
local notation "A" => HilbertTensorTransport.completedMap J

/-- The actual dilation acts on every original positive-time coordinate. -/
def coordinates (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ ↦ MeasurableEquiv.mulLeft₀ a ha.ne')

local notation "D" => coordinates a ha

theorem map_measure (n : ℕ) :
    Measure.map (D n).symm (M n) = (ENNReal.ofReal a)^n • M n :=
  ScaledProductMeasure.tuple ν (MeasurableEquiv.mulLeft₀ a ha.ne') (ENNReal.ofReal a)
    (TemporalNoiseDilation.pushforward a ha) n

def time (n : ℕ) : Lp (HilbertPower H n) 2 (M n) →ₗᵢ[ℝ] Lp (HilbertPower H n) 2 (M n) :=
  ScaledMeasureL2.isometry (M n) (D n) ((ENNReal.ofReal a)^n) (map_measure a ha n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha).ne')

theorem time_ae (n : ℕ) (f : Lp (HilbertPower H n) 2 (M n)) :
    time a ha n f =ᵐ[M n] fun u ↦ (Real.sqrt a)⁻¹^n • f ((D n).symm u) := by
  have h := ScaledMeasureL2.isometry_ae (M n) (D n) ((ENNReal.ofReal a)^n) (map_measure a ha n)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha).ne') f
  have hs (n : ℕ) : Real.sqrt (a^n) = (Real.sqrt a)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha.le _), ih, pow_succ]
  simpa only [time, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, hs, inv_pow] using h

private theorem pure_smul_all {n : ℕ} (c : ℝ) (g : Fin n → H) :
    pure H (fun i ↦ c • g i) = c^n • pure H g := by
  induction n with
  | zero => change ULift.up (1:ℝ) = c^0 • ULift.up (1:ℝ); rw [pow_zero, one_smul]
  | succ n ih =>
    change (c • g 0) ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ c • g i.succ) =
      c^(n+1) • (g 0 ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ g i.succ))
    rw [ih, TensorProduct.smul_tmul_smul, pow_succ']

private theorem pureHilbert_smul_all {n : ℕ} (c : ℝ) (g : Fin n → H) :
    pureHilbert H (fun i ↦ c • g i) = c^n • pureHilbert H g := by
  change ((pure H (fun i ↦ c • g i) : Power H n) : HilbertPower H n) =
    c^n • (pure H g : HilbertPower H n)
  rw [pure_smul_all, UniformSpace.Completion.coe_smul]

/-- The actual completed map commutes with the original ordered time-tuple readout. -/
theorem tensor (n : ℕ) (f : HilbertPower V n) :
    R n (HilbertTensorTransport.completedMap E n f) =
      (A n).toContinuousLinearMap.compLp (time a ha n (R n f)) := by
  let L := (R n).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap E n).toContinuousLinearMap
  let K := ((A n).toContinuousLinearMap.compLpL 2 (M n)).comp
    ((time a ha n).toContinuousLinearMap.comp (R n).toLinearIsometry.toContinuousLinearMap)
  have hQ : QuasiMeasurePreserving (D n).symm (M n) (M n) := ⟨(D n).symm.measurable,by
    rw [map_measure a ha n]
    exact Measure.smul_absolutelyContinuous⟩
  have h := continuousLinearMap_ext_pure V L K (fun g ↦ by
    change R n (HilbertTensorTransport.completedMap E n (pureHilbert V g)) =
      (A n).toContinuousLinearMap.compLp (time a ha n (R n (pureHilbert V g)))
    rw [HilbertTensorTransport.completedMap_pure]
    have hl := TemporalTensorRealization.equivalence_pure_ae H n (fun i ↦ E (g i))
    have hr := hQ.ae_eq_comp (TemporalTensorRealization.equivalence_pure_ae H n g)
    have hc := (A n).toContinuousLinearMap.coeFn_compLp (time a ha n (R n (pureHilbert V g)))
    have ht := time_ae a ha n (R n (pureHilbert V g))
    have he (i : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ ν) i).ae
      (SpacetimeNoiseDilation.isometry_ae a ha J (g i))
    apply Lp.ext
    filter_upwards [hl,hr,hc,ht,ae_all_iff.mpr he] with u hl hr hc ht he
    change (R n (pureHilbert V g)) ((D n).symm u) = _ at hr
    rw [hl,hc,ht,hr]
    change pureHilbert H (fun i ↦ E (g i) (u i)) =
      A n ((Real.sqrt a)⁻¹^n • pureHilbert H (fun i ↦ g i (((D n).symm u) i)))
    rw [map_smul, HilbertTensorTransport.completedMap_pure,
      show (fun i ↦ E (g i) (u i)) =
        (fun i ↦ (Real.sqrt a)⁻¹ • J (g i (((D n).symm u) i))) from funext he,
      pureHilbert_smul_all])
  exact congrArg (fun l ↦ l f) h

theorem tensor_ae (n : ℕ) (f : HilbertPower V n) :
    R n (HilbertTensorTransport.completedMap E n f) =ᵐ[M n]
      fun u ↦ (Real.sqrt a)⁻¹^n • A n (R n f ((D n).symm u)) := by
  rw [tensor a ha J]
  filter_upwards [(A n).toContinuousLinearMap.coeFn_compLp (time a ha n (R n f)),
    time_ae a ha n (R n f)] with u h₁ h₂
  rw [h₁,h₂]
  exact (A n).map_smul _ _

end BCCK.SpacetimeTupleDilation
