module
public import BCCK.MetricKolmogorovModulus

/-! # Actual metric Hölder modification on the original probability space

Finite nets, genuine dyadic Markov/Borel–Cantelli bounds and completeness
construct a fixed-parameter a.e. modification with global Hölder paths. For
real-valued processes on complete original P, index separability is DERIVED
from the finite nets and a common null exception is reset to zero, giving
genuine joint measurability. The sufficient fixed-p condition loses 2d;
arbitrarily large actual moment orders recover every strict exponent below1.
No alternative sample space, supplied modification theorem, or sharp fixed-p
covering loss is assumed. Source cylinder geometry and increments are separate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.MetricKolmogorovProjectionLimit
variable {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
  [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}
lemma ae_tendsto_projection (hX : IsKolmogorovProcess X P p q M)
    (π : ℕ → T → T)
    (hd : ∀ n t, edist t (π n t) ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))
    (γ : ℝ) (hγ : 0 < γ) (hgap : γ*p < q) (t : T) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (π n t) ω) atTop (𝓝 (X t ω)) := by
  classical
  let F (n : ℕ) : Finset (T × T) := {(π n t,t)}
  let r (n : ℕ) : ℝ≥0 := 3*(1/2 : ℝ≥0)^n
  let δ (n : ℕ) : ℝ≥0 := ((1/2 : ℝ≥0)^γ)^n
  let a : ℝ≥0∞ := 2^(γ*p-q)
  let K : ℝ≥0∞ := (M : ℝ≥0∞)*3^q
  have hδ (n : ℕ) : 0 < δ n :=
    pow_pos (NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 1/2)) n
  have he (n : ℕ) (e : T × T) (he : e ∈ F n) : edist e.1 e.2 ≤ r n := by
    simp only [F,Finset.mem_singleton] at he
    subst e
    rw [edist_comm]
    exact (hd n t).trans (by
      dsimp [r]
      push_cast
      simpa only [one_mul,mul_one,mul_comm] using
        mul_le_mul_right (by norm_num : (1 : ℝ≥0∞) ≤ 3) ((1/2 : ℝ≥0∞)^n))
  have hK : K ≠ ⊤ := by dsimp [K]; finiteness
  have ha : a < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := MetricKolmogorovDyadic.ae_eventually_of_geometric hX F r δ hδ he K a hK ha
    (fun n ↦ by
      have h := MetricKolmogorovDyadic.dyadic_moment_weight (M := M) (p := p) (q := q)
        0 γ hγ.le hX.q_pos.le n
      simpa only [F,Finset.card_singleton,Nat.cast_one,one_mul,r,δ,K,a,ENNReal.rpow_zero,
        one_pow,zero_mul,mul_zero,zero_add] using h.le)
  have hθ : (((1/2 : ℝ≥0)^γ : ℝ≥0) : ℝ≥0∞) < 1 := by
    rw [ENNReal.coe_lt_one_iff]
    exact NNReal.rpow_lt_one (by norm_num) hγ
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
  filter_upwards [hg] with ω hω
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [hω,(tendsto_order.mp hp).2 ε hε] with n hn hsmall
  exact (hn _ (Finset.mem_singleton_self _)).trans hsmall
end BCCK.MetricKolmogorovProjectionLimit

namespace BCCK.MetricKolmogorovModification
open MeasureTheory ProbabilityTheory
variable {T Ω E : Type*} [MetricSpace T] [MeasurableSpace Ω]
  [MetricSpace E] [CompleteSpace E]
  {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}
lemma exists_holder_modification (hX : IsKolmogorovProcess X P p q M)
    (c : ℝ≥0∞) (d γ : ℝ) (hcover : Metric.HasCoveringExponent (univ : Set T) c d)
    (hc : c ≠ ⊤) (hd : 0 ≤ d) (hγ : 0 < γ) (hgap : 2*d+γ*p < q) :
    ∃ Y : T → Ω → E, (∀ t, Y t =ᵐ[P] X t) ∧
      ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ Y t ω) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s ω) (Y t ω) ≤ K*dist s t^γ := by
  classical
  obtain ⟨F,hsub,hcov,hcard⟩ := MetricKolmogorovNets.exists_dyadic_nets hcover hc hd
  have hproj (n : ℕ) (t : T) := hcov n t (mem_univ t)
  choose π hπ hdist using hproj
  let θ : ℝ≥0∞ := (((1/2 : ℝ≥0)^γ : ℝ≥0) : ℝ≥0∞)
  have hθ : θ < 1 := by
    apply ENNReal.coe_lt_one_iff.mpr
    exact NNReal.rpow_lt_one (by norm_num) hγ
  let Good (ω : Ω) : Prop := ∀ᶠ n in atTop, ∀ e ∈ MetricKolmogorovDyadic.edges F n,
    edist (X e.1 ω) (X e.2 ω) < θ^n
  have hgood : ∀ᵐ ω ∂P, Good ω := by
    simpa only [Good,θ,ENNReal.coe_pow] using
      MetricKolmogorovDyadic.ae_eventually_dyadic hX F (c+1) (by finiteness) d γ hγ hgap hcard
  have htb : TotallyBounded (univ : Set T) :=
    MetricKolmogorovModulus.totallyBounded_of_nets F (fun n t ↦ hcov n t (mem_univ t))
  have hext (ω : Ω) (hω : Good ω) : ∃ Y : T → E,
      (∀ t, Tendsto (fun n ↦ X (π n t) ω) atTop (𝓝 (Y t))) ∧ UniformContinuous Y ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s) (Y t) ≤ K*dist s t^γ := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hω
    obtain ⟨Y,hY,htail,hmod⟩ := MetricKolmogorovChaining.exists_extension F π hπ hdist
      (fun t ↦ X t ω) θ hθ N (fun n hn e he ↦ (hN n hn e he).le)
    have hUC := MetricKolmogorovModulus.uniformContinuous_of_dyadic_modulus Y θ hθ N hmod
    let θN : ℝ≥0 := (1/2 : ℝ≥0)^γ
    have hθN : θN < 1 := NNReal.rpow_lt_one (by norm_num) hγ
    have hreal := MetricKolmogorovModulus.real_modulus Y θN hθN N hmod
    let A : ℝ := 2/(1-(θN : ℝ))+1
    have hA : 0 ≤ A := by
      have hθR : (θN : ℝ) < 1 := by exact_mod_cast hθN
      exact add_nonneg (div_nonneg (by norm_num) (by linarith)) zero_le_one
    have hreal' : ∀ n, N ≤ n → ∀ s t, dist s t ≤ (1/2 : ℝ)^n →
        dist (Y s) (Y t) ≤ A*((1/2 : ℝ)^γ)^n := by
      simpa only [A,θN,NNReal.coe_rpow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hreal
    have hnear := MetricKolmogorovModulus.holder_near Y γ A hγ hA N hreal'
    have hb : Bornology.IsBounded (range Y) := by
      simpa only [image_univ] using (htb.image hUC).isBounded
    have hglob := MetricKolmogorovModulus.holder_global Y hb γ (A*2^γ) ((1/2 : ℝ)^N)
      hγ.le (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _))
      (pow_pos (by norm_num) N) hnear
    exact ⟨Y,hY,hUC,hglob⟩
  let Y (t : T) (ω : Ω) : E := if hω : Good ω then (hext ω hω).choose t else X t ω
  refine ⟨Y,?_,?_⟩
  · intro t
    have hq : γ*p < q := by linarith
    filter_upwards [hgood,MetricKolmogorovProjectionLimit.ae_tendsto_projection
      hX π hdist γ hγ hq t] with ω hω ht
    have hy := (hext ω hω).choose_spec.1 t
    simpa only [Y,dite_eq_left hω] using tendsto_nhds_unique hy ht
  · filter_upwards [hgood] with ω hω
    simpa only [Y,dite_eq_left hω] using (hext ω hω).choose_spec.2

end BCCK.MetricKolmogorovModification

namespace BCCK.MetricKolmogorovJointModification
open MeasureTheory ProbabilityTheory TopologicalSpace
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  {X : T → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
lemma exists_joint_holder_modification (hX : IsKolmogorovProcess X P p q M)
    (c : ℝ≥0∞) (d γ : ℝ) (hcover : Metric.HasCoveringExponent (univ : Set T) c d)
    (hc : c ≠ ⊤) (hd : 0 ≤ d) (hγ : 0 < γ) (hgap : 2*d+γ*p < q) :
    ∃ Z : T → Ω → ℝ, Measurable (Function.uncurry Z) ∧ (∀ t, Z t =ᵐ[P] X t) ∧
      ∀ ω, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Z s ω) (Z t ω) ≤ K*dist s t^γ := by
  classical
  obtain ⟨F,hsub,hcov,hcard⟩ := MetricKolmogorovNets.exists_dyadic_nets hcover hc hd
  have htb : TotallyBounded (univ : Set T) :=
    MetricKolmogorovModulus.totallyBounded_of_nets F (fun n t ↦ hcov n t (mem_univ t))
  have : SeparableSpace T := isSeparable_univ_iff.mp htb.isSeparable
  have : SecondCountableTopology T := UniformSpace.secondCountable_of_separable T
  obtain ⟨Y,hYX,hpath⟩ := MetricKolmogorovModification.exists_holder_modification
    hX c d γ hcover hc hd hγ hgap
  let Good (ω : Ω) : Prop := UniformContinuous (fun t ↦ Y t ω) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s ω) (Y t ω) ≤ K*dist s t^γ
  have hg : ∀ᵐ ω ∂P, Good ω := hpath
  have hnull : P {ω | ¬Good ω} = 0 := ae_iff.mp hg
  have hm : MeasurableSet {ω | Good ω} := by
    simpa only [compl_ofPred,not_not] using (measurableSet_of_null hnull).compl
  let Z (t : T) (ω : Ω) : ℝ := if Good ω then Y t ω else 0
  have hZm (t : T) : Measurable (Z t) :=
    ((hX.measurable t).congr_ae (hYX t).symm).piecewise hm measurable_const
  have hZc (ω : Ω) : UniformContinuous (fun t ↦ Z t ω) := by
    by_cases hω : Good ω
    · simpa only [Z,ite_eq_left hω] using hω.1
    · simpa only [Z,ite_eq_right hω] using (uniformContinuous_const :
        UniformContinuous (fun _ : T ↦ (0 : ℝ)))
  refine ⟨Z,measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (hZc ω).continuous) hZm,?_,?_⟩
  · intro t
    filter_upwards [hg,hYX t] with ω hω ht
    simpa only [Z,ite_eq_left hω] using ht
  · intro ω
    by_cases hω : Good ω
    · simpa only [Z,ite_eq_left hω] using hω.2
    · refine ⟨0,le_refl _,?_⟩
      intro s t
      simp only [Z,ite_eq_right hω,dist_self,zero_mul,le_refl]
end BCCK.MetricKolmogorovJointModification

namespace BCCK.MetricKolmogorovAllOrders
open MeasureTheory ProbabilityTheory
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {X : T → Ω → ℝ}
lemma exists_joint_holder_modification_all_orders
    (hX : ∀ p : ℝ, 2 ≤ p → ∃ M : ℝ≥0, IsKolmogorovProcess X P p p M)
    (c : ℝ≥0∞) (d γ : ℝ) (hcover : Metric.HasCoveringExponent (univ : Set T) c d)
    (hc : c ≠ ⊤) (hd : 0 ≤ d) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ Z : T → Ω → ℝ, Measurable (Function.uncurry Z) ∧ (∀ t, Z t =ᵐ[P] X t) ∧
      ∀ ω, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Z s ω) (Z t ω) ≤ K*dist s t^γ := by
  let p : ℝ := 2+2*d/(1-γ)
  have hden : 0 < 1-γ := sub_pos.mpr hγ1
  have hp : 2 ≤ p := le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hd) hden.le)
  have hcan : (2*d/(1-γ))*(1-γ) = 2*d := div_mul_cancel₀ _ hden.ne'
  have hgap : 2*d+γ*p < p := by dsimp [p]; nlinarith
  obtain ⟨M,hM⟩ := hX p hp
  exact MetricKolmogorovJointModification.exists_joint_holder_modification
    hM c d γ hcover hc hd hγ hgap
end BCCK.MetricKolmogorovAllOrders
