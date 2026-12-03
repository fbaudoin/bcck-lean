module
public import BCCK.RealSeriesUniqueness
public import BCCK.IsonormalTimeTransport
public import BCCK.IsonormalWickIsometryLaw
public import BCCK.GivenWickSeries
public import BCCK.WickDiagonalDensity

/-! # The original Wiener integral intertwines temporal isometries -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology TensorProduct
noncomputable section
namespace BCCK.WienerIsometryTransport
open MeasureTheory ProbabilityTheory Filter Set UniformSpace PAM.OrderedWienerTensor
open scoped Topology ENNReal TensorProduct

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)

local notation "T" => TemporalNoise.Space H
local notation "D'" => IsonormalTimeTransport.data D e
local notation "W" => PAM.WickCylinderProjection.value D.isometry (GivenWickAverage.law D)
local notation "W'" => PAM.WickCylinderProjection.value (IsonormalData.Data.isometry D') (GivenWickAverage.law D')

omit [CompleteSpace H] [P.IsComplete] in
theorem wick_eq (v : T) : W' v = W (e v) := by
  apply Lp.ext
  filter_upwards [IsonormalWickIsometryLaw.value_ae D' v,
    IsonormalWickIsometryLaw.value_ae D (e v)] with ω h g
  rw [h,g,e.norm_map]
  rfl

theorem term_smul (v : T) (r : ℝ) (n : ℕ) :
    GivenWickSeries.term D basis (r • v) n = r^n • GivenWickSeries.term D basis v n := by
  unfold GivenWickSeries.term
  rw [PAM.WienerDiagonalTensor.diagonal_smul,map_smul,smul_comm]

/-- The literal all-order original diagonal coefficients commute with the given isometry. -/
theorem diagonal_integral (n : ℕ) (v : T) :
    HilbertWienerTransport.integral D' basis n (PAM.WienerDiagonalTensor.diagonal T n v) =
      HilbertWienerTransport.integral D basis n (PAM.WienerDiagonalTensor.diagonal T n (e v)) := by
  have ha (r : ℝ) : HasSum (fun n ↦ r^n • GivenWickSeries.term D' basis v n) (W' (r • v)) := by
    have he : GivenWickSeries.term D' basis (r • v) =
        (fun n ↦ r^n • GivenWickSeries.term D' basis v n) :=
      funext (term_smul D' basis v r)
    rw [← he]
    exact GivenWickSeries.hasSum_term D' basis (r • v)
  have hb (r : ℝ) : HasSum (fun n ↦ r^n • GivenWickSeries.term D basis (e v) n) (W' (r • v)) := by
    have h := wick_eq D e (r • v)
    rw [map_smul] at h
    rw [h]
    have he : GivenWickSeries.term D basis (r • e v) =
        (fun n ↦ r^n • GivenWickSeries.term D basis (e v) n) :=
      funext (term_smul D basis (e v) r)
    rw [← he]
    exact GivenWickSeries.hasSum_term D basis (r • e v)
  have h := RealSeriesUniqueness.coefficients_eq (fun r ↦ W' (r • v))
    (GivenWickSeries.term D' basis v) (GivenWickSeries.term D basis (e v))
    (Eventually.of_forall ha) (Eventually.of_forall hb)
  have hn : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h' := congrArg (fun f : ℕ → Lp ℝ 2 P ↦ (n.factorial:ℝ) • f n) h
  simpa only [GivenWickSeries.term,smul_smul,mul_inv_cancel₀ hn,one_smul] using h'

/-- The actual completed symmetric Wiener integral intertwines every temporal isometry. -/
theorem integral (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    HilbertWienerTransport.integral D' basis n f =
      HilbertWienerTransport.integral D basis n (HilbertTensorTransport.symmetricMap e n f) := by
  let L := HilbertWienerTransport.integral D' basis n
  let R := (HilbertWienerTransport.integral D basis n).comp
    (HilbertTensorTransport.symmetricMap e n).toContinuousLinearMap
  have h : EqOn L R (range (PAM.WienerDiagonalTensor.diagonal T n)) := by
    rintro _ ⟨v,rfl⟩
    change HilbertWienerTransport.integral D' basis n (PAM.WienerDiagonalTensor.diagonal T n v) =
      HilbertWienerTransport.integral D basis n
        (HilbertTensorTransport.symmetricMap e n (PAM.WienerDiagonalTensor.diagonal T n v))
    have he : HilbertTensorTransport.symmetricMap e n (PAM.WienerDiagonalTensor.diagonal T n v) =
        PAM.WienerDiagonalTensor.diagonal T n (e v) := by
      apply Subtype.ext
      change HilbertTensorTransport.completedMap e n
          (PAM.WienerDiagonalTensor.diagonal T n v).val =
        (PAM.WienerDiagonalTensor.diagonal T n (e v)).val
      rw [PAM.WienerDiagonalTensor.val_diagonal, PAM.WienerDiagonalTensor.val_diagonal,
        HilbertTensorTransport.completedMap_pure]
    rw [he]
    exact diagonal_integral D basis e n v
  have hd := WickDiagonalDensity.diagonal_span_dense D basis n
  exact (ContinuousLinearMap.eqOn_closure_span h) (hd f)

end BCCK.WienerIsometryTransport
