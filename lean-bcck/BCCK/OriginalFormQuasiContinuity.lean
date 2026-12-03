module
public import BCCK.FormContinuousApproximation
public import BCCK.FastContinuousSequence
public import BCCK.NestedL2Sections
/-! # Quasi-continuous versions from actual fast continuous form approximants

Norm-summable scaled differences construct genuine small-capacity open tail
covers. The selected geometric limit is continuous off each tail cover and
is the actual spatial representative whenever the form sequence converges.
Continuous core approximation is an explicit input here, not a consequence of
spatial support; no polar hitting or killed-boundary assertion is made.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormQuasiContinuity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
open OriginalAbsoluteCapacityTest
variable (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s)
  (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n))
  (hrep : ∀ n, (OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
    (v n) : X → ℝ) =ᵐ[μ] f n)
  (hfast : Summable (fun n ↦ (scale n)⁻¹ * ‖v n-v (n+1)‖))

omit hf hrep hfast [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] in
theorem tail_increment (N : ℕ) : ∀ n, N ≤ n → ∀ x ∈ (⋃ k, bad f (k+N))ᶜ,
    edist (f n x) (f (n+1) x) ≤ (1/2 : ℝ≥0∞)^n := by
  intro n hn x hx
  have hnmem : x ∉ bad f n := by
    intro h
    exact hx (mem_iUnion.mpr ⟨n-N,by simpa only [Nat.sub_add_cancel hn] using h⟩)
  have hb : |f n x-f (n+1) x| ≤ scale n := le_of_not_gt hnmem
  rw [edist_dist,Real.dist_eq]
  calc
    ENNReal.ofReal |f n x-f (n+1) x| ≤ ENNReal.ofReal (scale n) :=
      ENNReal.ofReal_le_ofReal hb
    _ = (1/2 : ℝ≥0∞)^n := by
      rw [scale,ENNReal.ofReal_pow (by norm_num)]
      congr 1
      norm_num [ENNReal.ofReal_div_of_pos]

include hf hrep hfast in
theorem small_open_continuity (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧
      OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s U ≤
        ENNReal.ofReal (ε^2) ∧ ContinuousOn (FastContinuousSequence.value f) Uᶜ := by
  obtain ⟨N,hN,hcap⟩ := FormCapacityTail.exists_small_open_tail μ j
    (bad f) (bad_open f hf) (family μ p hp hn hmass hsym r C hu s v)
    (family_summable μ p hp hn hmass hsym r C hu s v hfast)
    (family_nonneg μ p hp hn hmass hsym r C hu s v)
    (family_admissible μ p hp hn hmass hsym r C hu s v f hf hrep) ε hε
  exact ⟨_,hN,hcap,FastContinuousSequence.continuousOn_value f _ N
    (tail_increment f N) hf⟩

include hf hrep hfast in
theorem tendsto_value_ae : ∀ᵐ x ∂μ,
    Tendsto (fun n ↦ f n x) atTop (𝓝 (FastContinuousSequence.value f x)) := by
  have hz := measure_bad_limsup_zero μ p hp hn hmass hsym r C hu s v f hf hrep hfast
  have hae : ∀ᵐ x ∂μ, x ∉ ⋂ m, ⋃ n, bad f (n+m) := by
    rw [ae_iff]
    simp only [not_not]
    change μ (⋂ m, ⋃ n, bad f (n+m)) = 0
    exact hz
  filter_upwards [hae] with x hx
  obtain ⟨N,hN⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  exact FastContinuousSequence.tendsto_on f _ N (tail_increment f N) x hN

include hf hrep hfast in
theorem representative (u : F) (hv : Tendsto v atTop (𝓝 u)) :
    FastContinuousSequence.value f =ᵐ[μ] (j u : X → ℝ) := by
  apply NestedL2Sections.ae_eq_of_L2_limit μ (fun n ↦ j (v n)) (j u)
    (FastContinuousSequence.value f) ((j).continuous.continuousAt.tendsto.comp hv)
  have hr : ∀ᵐ x ∂μ, ∀ n, (j (v n) : X → ℝ) x = f n x := ae_all_iff.mpr hrep
  filter_upwards [hr,tendsto_value_ae μ p hp hn hmass hsym r C hu s v f hf hrep hfast]
    with x hx hl
  exact (tendsto_congr' (Eventually.of_forall hx)).mpr hl
end BCCK.OriginalFormQuasiContinuity
