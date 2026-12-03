module
public import BCCK.InteriorEnergyPairing
public import BCCK.InteriorCollarProfile
public import BCCK.SourceBallKilledState
public import BCCK.SemigroupEnergyEstimates
/-! # Actual zero-time full-versus-killed energy comparison on interior collars

The proved original L² Hunt comparison and exact profile limit show the actual
energy quotients differ by a quantity tending to zero. The supported L² state
is constructed from genuine interior separation, not assumed to be an energy
part domain. Compact interior support derives the required positive gap.
The original family is the GIVEN source semigroup on the SAME original L².
No target energy equality, bounded point evaluation or canonical part premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.InteriorEnergyLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
/-- The actual supported L² class, without any energy-domain identification. -/
def supportedClass (z : X) (R : ℝ) (f : X → ℝ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ Metric.ball z R → f v = 0) : SourceBallKilledState.space μ z R := by
  refine ⟨hf.toLp f,?_⟩
  change ∃ v : Lp ℝ 2 μ,
    L2SetProjection.operator μ (Metric.ball z R) measurableSet_ball v = hf.toLp f
  refine ⟨hf.toLp f,?_⟩
  apply Lp.ext
  filter_upwards [L2SetProjection.operator_ae μ (Metric.ball z R) measurableSet_ball (hf.toLp f),
    hf.coeFn_toLp] with v hv hfv
  rw [hv]
  by_cases hb : v ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem hb,hfv,hz v hb]

omit [SecondCountableTopology X] [SFinite μ] in
@[simp] theorem supportedClass_coe (z : X) (R : ℝ) (f : X → ℝ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ Metric.ball z R → f v = 0) :
    (supportedClass μ z R f hf hz : Lp ℝ 2 μ) = hf.toLp f := rfl

/-- Honest interior separation derives the actual supported state. -/
def collarClass (z : X) (R δ : ℝ) (hδ : 0 < δ)
    (A : Set X) (hgap : ∀ v ∈ A, δ ≤ R-dist v z)
    (f : X → ℝ) (hf : MemLp f 2 μ) (hz : ∀ v, v ∉ A → f v = 0) :
    SourceBallKilledState.space μ z R :=
  supportedClass μ z R f hf (by
    intro v hv
    apply hz v
    intro hA
    apply hv
    change dist v z < R
    have hh := hgap v hA
    linarith)

local notation "K" => SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym

theorem tendsto_difference_quotient (z : X) (R δ : ℝ) (hδ : 0 < δ)
    (A : Set X) (hA : MeasurableSet A) (hgap : ∀ v ∈ A, δ ≤ R-dist v z)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) :
    Tendsto (fun t : ℝ ↦
      (inner ℝ (hf.toLp f)
        (s.operator t.toNNReal (hf.toLp f)-K z R t.toNNReal (hf.toLp f)))/t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := InteriorEnergyPairing.uniform_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s
  have he := (InteriorCollarProfile.tendsto_gap_profile_div M δ dw r c (1/(dw-1))
    hδ hcv (one_div_pos.mpr (sub_pos.mpr hdw))).mul_const ((∫ v, ‖f v‖ ∂μ)^2)
  simp only [zero_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ he
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.rpow_pos_of_pos hδ dw)).filter_mono nhdsWithin_le_nhds]
    with t ht htd
  have htN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have htD : (t.toNNReal : ℝ) ≤ δ^dw := by
    simpa only [Real.coe_toNNReal t ht.le] using htd.le
  have hh := hbound z R t.toNNReal htN δ hδ A hA hgap htD f hi hf hz
  rw [Real.coe_toNNReal t ht.le] at hh
  calc
    _ = ‖inner ℝ (hf.toLp f)
        (s.operator t.toNNReal (hf.toLp f)-K z R t.toNNReal (hf.toLp f))‖/t := by
      rw [norm_div,Real.norm_of_nonneg ht.le]
    _ ≤ (M*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^(1/(dw-1))) *
        (∫ v, ‖f v‖ ∂μ)^2)/t := div_le_div_of_nonneg_right hh ht.le
    _ = _ := by ring

theorem finiteEnergy_difference_tendsto_zero (z : X) (R δ : ℝ) (hδ : 0 < δ)
    (A : Set X) (hA : MeasurableSet A) (hgap : ∀ v ∈ A, δ ≤ R-dist v z)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) :
    Tendsto (fun t : ℝ ↦
      SemigroupEnergyEstimates.finiteEnergy
        (SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
          hdw hcv hCv hlaw hlower hupper hp hsym z R) t (collarClass μ z R δ hδ A hgap f hf hz) -
      SemigroupEnergyEstimates.finiteEnergy s.operator t (hf.toLp f))
      (𝓝[>] 0) (𝓝 0) := by
  have he := tendsto_difference_quotient μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym s z R δ hδ A hA hgap f hi hf hz
  convert he using 1
  funext t
  change (inner ℝ (hf.toLp f) (hf.toLp f)-inner ℝ (hf.toLp f)
      (K z R t.toNNReal (hf.toLp f)))/t -
    (inner ℝ (hf.toLp f) (hf.toLp f)-inner ℝ (hf.toLp f)
      (s.operator t.toNNReal (hf.toLp f)))/t = _
  rw [inner_sub_right]
  ring

/-- Genuine compact interior support discharges the boundary-gap requirement. -/
theorem compact_difference_quotient (z : X) (R : ℝ) (A : Set X)
    (hA : IsCompact A) (hsub : A ⊆ Metric.ball z R)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) :
    Tendsto (fun t : ℝ ↦
      (inner ℝ (hf.toLp f)
        (s.operator t.toNNReal (hf.toLp f)-K z R t.toNNReal (hf.toLp f)))/t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ,hδ,hgap⟩ := InteriorCollarProfile.exists_gap hA z R hsub
  exact tendsto_difference_quotient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s z R δ hδ A hA.measurableSet hgap f hi hf hz
end BCCK.InteriorEnergyLimit
