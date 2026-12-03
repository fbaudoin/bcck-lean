module
public import BCCK.SourceWhiteRateConvexity
/-! # Strict intermittency and divergence of the original white rates

The structural lower constant precedes all positive couplings and real orders.
The exact source secant and the zero first-order endpoint imply strict increase
of the normalized rates on [1,∞), and the quantitative lower bound gives divergence. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteIntermittency
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
  (hcontinuous : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (β : ℝ) (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
set_option quotPrecheck false in
local notation "Sol" => fun u₀ ↦
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β

local notation "Λ" => fun b q ↦ SourceWhiteRateFamily.rate μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q
local notation "F" => SourceWhiteRateFamily.flat μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
  hcH hCH hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis

omit β in
/-- One structural lower constant is uniform over all positive couplings and real orders. -/
theorem lower_scaling : ∃ κ : ℝ, 0 < κ ∧ ∀ b > 0, ∀ q > 1,
    κ*q*(b^2*(q-1))^(dw/(dw-dh)) ≤ Λ b q := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  obtain ⟨κ,hκ,h⟩ := SourceWhiteMomentLower.lower μ o dh dw cμ Cμ hcμ hlower hupper p hp
    cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec hCμ D basis
  refine ⟨κ,hκ,?_⟩
  intro b hb q hq
  obtain ⟨L,hL,hRate⟩ := h b hb q hq
  let v := SourceWhiteRateFamily.flat μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
    hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec b D basis
  have hRate' := hRate (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    (ae_of_all μ (fun _ ↦ zero_le_one))
    (SourceWhiteRateFamily.one_not_ae_zero μ o dh cμ hcμ hlower) v o
  have hOwn := SourceWhiteRateFamily.flat_has_rate μ o dh dw cμ Cμ hcμ hlower hupper p hp
    cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q hq.le o
  have he : L = Λ b q := tendsto_nhds_unique hRate' hOwn
  exact he ▸ hL

/-- Every real higher-order rate is positive for every positive source coupling. -/
theorem rate_pos (hβ : 0 < β) (q : ℝ) (hq : 1 < q) : 0 < Λ β q := by
  obtain ⟨κ,hκ,h⟩ := lower_scaling μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
    hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec hCμ D basis
  have hpos : 0 < κ*q*(β^2*(q-1))^(dw/(dw-dh)) :=
    mul_pos (mul_pos hκ (zero_lt_one.trans hq))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hβ _) (sub_pos.mpr hq)) _)
  exact hpos.trans_le (h β hβ q hq)

/-- The literal real-order Hölder secant chain in the source intermittency proof. -/
theorem strict_chain (hβ : 0 < β) (q r : ℝ) (hq : 1 < q) (hqr : q < r) :
    (r-1)/(r*(q-1))*Λ β q ≤ Λ β r/r ∧ Λ β q/q < (r-1)/(r*(q-1))*Λ β q := by
  exact MomentRateConvexity.strict_normalized (Λ β)
    (SourceWhiteRateConvexity.convex_rate μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis)
    (SourceWhiteRateFamily.rate_one μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
      hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis)
    q r hq hqr (rate_pos μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B
      hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis hβ q hq)

/-- The normalized family is strictly increasing from the endpoint 1
through all real higher orders. -/
theorem strictMonoOn (hβ : 0 < β) : StrictMonoOn (fun q ↦ Λ β q/q) (Ici 1) := by
  intro q hq r _hrr hqr
  rcases hq.eq_or_lt with rfl | hq
  · change Λ β 1/1 < Λ β r/r
    rw [SourceWhiteRateFamily.rate_one μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
      hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis,zero_div]
    exact div_pos (rate_pos μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B
      hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis hβ r hqr) (zero_lt_one.trans hqr)
  · have h := strict_chain μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B
      hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis hβ q r hq hqr
    exact h.2.trans_le h.1

/-- The source normalized rates diverge at real moment orders,
including the exact endpoint distinction. -/
theorem tendsto_normalized (hβ : 0 < β) : Tendsto (fun q ↦ Λ β q/q) atTop atTop := by
  obtain ⟨κ,hκ,h⟩ := lower_scaling μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
    hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec hCμ D basis
  exact MomentRateConvexity.diverges (Λ β) κ β (dw/(dw-dh)) hκ hβ
    (div_pos (lt_of_lt_of_le zero_lt_two hdw) (sub_pos.mpr hrec)) (h β hβ)
end BCCK.SourceWhiteIntermittency
