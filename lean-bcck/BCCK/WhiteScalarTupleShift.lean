module
public import BCCK.TemporalTupleShift
public import BCCK.WhiteSeparatedTensor

/-! # Actual scalar white-kernel representatives after all-slot interval shift -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 950000
namespace BCCK.WhiteScalarTupleShift
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "V" => WhiteNoiseSpace.Space μ
local notation "H" => Lp ℝ 2 μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "F" => TemporalTensorRealization.equivalence H
local notation "E" => FiniteProductL2Tensor.equivalence μ
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- The original scalar time-space tuple splits into its original scalar spatial sections. -/
theorem sections (n : ℕ) (u : HilbertPower V n) (k : (Fin n → ℝ × X) → ℝ)
    (hk : W n u =ᵐ[P n] k) : ∀ᵐ a ∂TM n,
      (E n (F n u a) : (Fin n → X) → ℝ) =ᵐ[PX n] fun b ↦ k (fun i ↦ (a i,b i)) := by
  have he := ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
    (WhiteTupleMeasureSplit.split (X := X) n)).quasiMeasurePreserving.ae_eq_comp hk
  have hs := (WhiteSeparatedTensor.fromTuple_ae μ n (W n u)).trans he
  rw [← WhiteSeparatedTensor.separated_eq_fromTuple] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs,WhiteSeparatedTensor.separated_sections μ n u]
    with a ha hu
  exact hu.symm.trans ha

/-- The scalar white realization after shift keeps the all-slot cutoff and literal lag. -/
theorem shifted_ae (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (u : HilbertPower V n)
    (k : (Fin n → ℝ × X) → ℝ) (hm : Measurable k) (hk : W n u =ᵐ[P n] k) :
    W n (HilbertTensorTransport.completedMap (TemporalExtension.shift a ha) n u) =ᵐ[P n]
      (fun z ↦ if ∀ i, a < (z i).1 then k (fun i ↦ ((z i).1-a,(z i).2)) else 0) := by
  classical
  let v := HilbertTensorTransport.completedMap (TemporalExtension.shift a ha) n u
  let s := TemporalTupleShift.window a n
  let k' (z : Fin n → ℝ × X) := if ∀ i, a < (z i).1 then k (fun i ↦ ((z i).1-a,(z i).2)) else 0
  have hsm : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦ k' (fun i ↦ (q.1 i,q.2 i))) := by
    have hset : MeasurableSet {q : (Fin n → ℝ) × (Fin n → X) | ∀ i, a < q.1 i} := by
      have heq : {q : (Fin n → ℝ) × (Fin n → X) | ∀ i, a < q.1 i} =
          Prod.fst ⁻¹' TemporalTupleShift.window a n := by
        ext q
        simp only [mem_ofPred_eq,mem_preimage,TemporalTupleShift.window,
          TemporalWindowTensor.window,mem_Ioi]
      rw [heq]
      exact (TemporalTupleShift.measurableSet_window a n).preimage measurable_fst
    dsimp only [k']
    apply Measurable.ite hset _ measurable_const
    apply hm.comp
    apply Measurable.of_eval
    intro i
    fun_prop
  have h := sections μ n u k hk
  have hLag := (ae_restrict_iff' (TemporalTupleShift.measurableSet_window a n)).mp
    ((TemporalTupleShift.preserving a ha n).quasiMeasurePreserving.ae h)
  have hs : WhiteSeparatedTensor.separated μ n v =ᵐ[(TM n).prod (PX n)]
      (fun q ↦ k' (fun i ↦ (q.1 i,q.2 i))) := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable hsm)).mpr
    filter_upwards [TemporalTupleShift.tensor_ae a ha n u, hLag,
      WhiteSeparatedTensor.separated_sections μ n v] with t ht hl hv
    by_cases hcut : t ∈ s
    · have ht' : F n v t = F n u (TemporalTupleShift.lag a n t) :=
        ht.trans (indicator_of_mem hcut _)
      rw [ht'] at hv
      filter_upwards [hl hcut,hv] with b hb hB
      have hcut' : ∀ i, a < t i := hcut
      exact hB.trans (hb.trans (by dsimp only [k']; rw [ite_eq_left hcut']; rfl))
    · have ht' : F n v t = 0 := ht.trans (indicator_of_notMem hcut _)
      rw [ht',map_zero] at hv
      filter_upwards [hv,Lp.coeFn_zero ℝ 2 (PX n)] with b hb h0
      have hcut' : ¬ ∀ i, a < t i := hcut
      exact hb.trans (h0.trans (by dsimp only [k']; rw [ite_eq_right hcut']; rfl))
  rw [WhiteSeparatedTensor.separated_eq_fromTuple] at hs
  have hm := WhiteTupleMeasureSplit.measurePreserving_split μ n
  have h1 := hm.quasiMeasurePreserving.ae_eq_comp (WhiteSeparatedTensor.fromTuple_ae μ n (W n v))
  have h2 := hm.quasiMeasurePreserving.ae_eq_comp hs
  filter_upwards [h1,h2] with z hz he
  exact hz.symm.trans he
end BCCK.WhiteScalarTupleShift
