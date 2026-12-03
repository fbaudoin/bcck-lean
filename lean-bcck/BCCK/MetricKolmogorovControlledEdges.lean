module
public import BCCK.MetricKolmogorovModification

/-! # Fixed-moment Kolmogorov estimates for dyadic nets with controlled nearby edges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.MetricKolmogorovControlledEdges

variable {T Ω E : Type*} [PseudoEMetricSpace T] [MeasurableSpace Ω]
  [PseudoEMetricSpace E] {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}

local notation "ε" => fun n : ℕ ↦ (1/2 : ℝ≥0)^n
local notation "θₙ" => fun γ : ℝ ↦ (1/2 : ℝ≥0)^γ

/-- Nearby edges with growth exponent `d` give summable tails under
`d + γ * p < q`. -/
theorem ae_eventually (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset T) (C : ℝ≥0∞) (hC : C ≠ ⊤) (d γ : ℝ) (hγ : 0 < γ)
    (hgap : d + γ * p < q)
    (hF : ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ≥0∞) ≤
      C * ((2 : ℝ≥0∞)^d)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ e ∈ MetricKolmogorovDyadic.edges F n,
      edist (X e.1 ω) (X e.2 ω) < (((θₙ γ)^n : ℝ≥0) : ℝ≥0∞) := by
  let r (n : ℕ) := 3 * ε n
  let δ (n : ℕ) := (θₙ γ)^n
  let a : ℝ≥0∞ := 2^(d+γ*p-q)
  let K : ℝ≥0∞ := C * ((M : ℝ≥0∞) * 3^q)
  have hδ (n : ℕ) : 0 < δ n :=
    pow_pos (NNReal.rpow_pos (by norm_num : (0 : ℝ≥0) < 1/2)) n
  have hK : K ≠ ⊤ := by dsimp [K]; finiteness
  have ha : a < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hgap)
  have hweight (n : ℕ) : ((2 : ℝ≥0∞)^d)^n *
      ((M : ℝ≥0∞) * (r n : ℝ≥0∞)^q / (δ n : ℝ≥0∞)^p) =
        ((M : ℝ≥0∞) * (3 : ℝ≥0∞)^q) * a^n := by
    have hsquare : (((2 : ℝ≥0∞)^(d/2))^2) = (2 : ℝ≥0∞)^d := by
      rw [← ENNReal.rpow_mul_natCast]
      congr 1
      push_cast
      ring
    simpa only [r, δ, a, hsquare, show 2*(d/2) = d by ring] using
      MetricKolmogorovDyadic.dyadic_moment_weight (M := M) (p := p) (q := q)
        (d/2) γ hγ.le hX.q_pos.le n
  apply MetricKolmogorovDyadic.ae_eventually_of_geometric hX
    (MetricKolmogorovDyadic.edges F) r δ hδ (MetricKolmogorovDyadic.edges_dist F) K a hK ha
  intro n
  exact (mul_le_mul_left (hF n) _).trans_eq (by rw [mul_assoc, hweight, ← mul_assoc])

end BCCK.MetricKolmogorovControlledEdges

namespace BCCK.MetricKolmogorovControlledNets

variable {T Ω E : Type*} [MetricSpace T] [MeasurableSpace Ω]
  [MetricSpace E] [CompleteSpace E]
  {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}

local notation "ε" => fun n : ℕ ↦ (1/2 : ℝ≥0)^n
local notation "θₙ" => fun γ : ℝ ↦ (1/2 : ℝ≥0)^γ

/-- A fixed-moment modification on complete metric targets, using the actual
dyadic projections and the proved deterministic chain extension. -/
theorem exists_holder_modification (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset T)
    (hnet : ∀ n t, ∃ s ∈ F n, edist t s ≤ (ε n : ℝ≥0∞))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (d γ : ℝ) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hgap : d + γ*p < q)
    (hF : ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ≥0∞) ≤
      C * ((2 : ℝ≥0∞)^d)^n) :
    ∃ Y : T → Ω → E, (∀ t, Y t =ᵐ[P] X t) ∧
      ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ Y t ω) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s ω) (Y t ω) ≤ K * dist s t ^ γ := by
  classical
  choose π hπ hdist using hnet
  let θ : ℝ≥0∞ := (θₙ γ : ℝ≥0)
  have hθN : θₙ γ < 1 := NNReal.rpow_lt_one (by norm_num) hγ
  have hθ : θ < 1 := ENNReal.coe_lt_one_iff.mpr hθN
  let Good (ω : Ω) : Prop := ∀ᶠ n in atTop, ∀ e ∈ MetricKolmogorovDyadic.edges F n,
    edist (X e.1 ω) (X e.2 ω) < θ^n
  have hgood : ∀ᵐ ω ∂P, Good ω := by
    simpa only [Good, θ, ENNReal.coe_pow] using
      MetricKolmogorovControlledEdges.ae_eventually hX F C hC d γ hγ hgap hF
  have htb : TotallyBounded (univ : Set T) :=
    MetricKolmogorovModulus.totallyBounded_of_nets F (fun n t ↦ ⟨π n t, hπ n t, hdist n t⟩)
  have hext (ω : Ω) (hω : Good ω) : ∃ Y : T → E,
      (∀ t, Tendsto (fun n ↦ X (π n t) ω) atTop (𝓝 (Y t))) ∧ UniformContinuous Y ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s) (Y t) ≤ K * dist s t ^ γ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    obtain ⟨Y, hY, _, hmod⟩ := MetricKolmogorovChaining.exists_extension F π hπ hdist
      (fun t ↦ X t ω) θ hθ N (fun n hn e he ↦ (hN n hn e he).le)
    have hUC := MetricKolmogorovModulus.uniformContinuous_of_dyadic_modulus Y θ hθ N hmod
    let A : ℝ := 2 / (1 - ((θₙ γ : ℝ≥0) : ℝ)) + 1
    have hA : 0 ≤ A := by
      have hθR : ((θₙ γ : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hθN
      exact add_nonneg (div_nonneg (by norm_num) (by linarith)) zero_le_one
    have hreal : ∀ n, N ≤ n → ∀ s t, dist s t ≤ (1/2 : ℝ)^n →
        dist (Y s) (Y t) ≤ A * ((1/2 : ℝ)^γ)^n := by
      simpa only [A, NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        MetricKolmogorovModulus.real_modulus Y (θₙ γ) hθN N hmod
    have hnear := MetricKolmogorovModulus.holder_near Y γ A hγ hA N hreal
    have hb : Bornology.IsBounded (range Y) := by
      simpa only [image_univ] using (htb.image hUC).isBounded
    exact ⟨Y, hY, hUC, MetricKolmogorovModulus.holder_global Y hb γ (A*2^γ) ((1/2 : ℝ)^N)
      hγ.le (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)) (pow_pos (by norm_num) N) hnear⟩
  let Y (t : T) (ω : Ω) : E := if hω : Good ω then (hext ω hω).choose t else X t ω
  refine ⟨Y, ?_, ?_⟩
  · intro t
    have hl := MetricKolmogorovProjectionLimit.ae_tendsto_projection
      hX π hdist γ hγ (by linarith) t
    filter_upwards [hgood, hl] with ω hω ht
    simpa only [Y, dite_eq_left hω] using
      tendsto_nhds_unique ((hext ω hω).choose_spec.1 t) ht
  · filter_upwards [hgood] with ω hω
    simpa only [Y, dite_eq_left hω] using (hext ω hω).choose_spec.2

end BCCK.MetricKolmogorovControlledNets

namespace BCCK.MetricKolmogorovControlledNets

variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  {X : T → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}

local notation "ε" => fun n : ℕ ↦ (1/2 : ℝ≥0)^n

/-- The same sharp fixed-moment threshold gives a jointly measurable real
modification on the original complete probability space. -/
theorem exists_joint_holder_modification (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset T)
    (hnet : ∀ n t, ∃ s ∈ F n, edist t s ≤ (ε n : ℝ≥0∞))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (d γ : ℝ) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hgap : d + γ*p < q)
    (hF : ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ≥0∞) ≤
      C * ((2 : ℝ≥0∞)^d)^n) :
    ∃ Z : T → Ω → ℝ, Measurable (Function.uncurry Z) ∧ (∀ t, Z t =ᵐ[P] X t) ∧
      ∀ ω, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Z s ω) (Z t ω) ≤ K * dist s t ^ γ := by
  classical
  have htb : TotallyBounded (univ : Set T) :=
    MetricKolmogorovModulus.totallyBounded_of_nets F hnet
  have : SeparableSpace T := isSeparable_univ_iff.mp htb.isSeparable
  have : SecondCountableTopology T := UniformSpace.secondCountable_of_separable T
  obtain ⟨Y, hYX, hpath⟩ := exists_holder_modification hX F hnet C hC d γ hd hγ hgap hF
  let Good (ω : Ω) : Prop := UniformContinuous (fun t ↦ Y t ω) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s ω) (Y t ω) ≤ K * dist s t ^ γ
  have hg : ∀ᵐ ω ∂P, Good ω := hpath
  have hnull : P {ω | ¬Good ω} = 0 := ae_iff.mp hg
  have hm : MeasurableSet {ω | Good ω} := by
    simpa only [compl_ofPred, not_not] using (measurableSet_of_null hnull).compl
  let Z (t : T) (ω : Ω) : ℝ := if Good ω then Y t ω else 0
  have hZm (t : T) : Measurable (Z t) :=
    ((hX.measurable t).congr_ae (hYX t).symm).piecewise hm measurable_const
  have hZc (ω : Ω) : Continuous (fun t ↦ Z t ω) := by
    by_cases hω : Good ω
    · simpa only [Z, ite_eq_left hω] using hω.1.continuous
    · simpa only [Z, ite_eq_right hω] using
        (continuous_const : Continuous (fun _ : T ↦ (0 : ℝ)))
  refine ⟨Z, measurable_uncurry_of_continuous_of_measurable hZc hZm, ?_, ?_⟩
  · intro t
    filter_upwards [hg, hYX t] with ω hω ht
    simpa only [Z, ite_eq_left hω] using ht
  · intro ω
    by_cases hω : Good ω
    · simpa only [Z, ite_eq_left hω] using hω.2
    · refine ⟨0, le_rfl, ?_⟩
      intro s t
      simp only [Z, ite_eq_right hω, dist_self, zero_mul, le_refl]

end BCCK.MetricKolmogorovControlledNets
