module
public import BCCK.MetricKolmogorovControlledEdges
public import BCCK.MetricKolmogorovPatching
public import BCCK.HolderExhaustion
public import Mathlib.Topology.MetricSpace.Holder

/-! # One jointly measurable version for every strict fixed-moment Hölder order -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.MetricKolmogorovControlledNets

variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  {X : T → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}

omit [MeasurableSpace T] [BorelSpace T] in
private theorem holderWith_of_real {f : T → ℝ} {K γ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ)
    (h : ∀ s t, dist (f s) (f t) ≤ K * dist s t ^ γ) :
    HolderWith ⟨K, hK⟩ ⟨γ, hγ.le⟩ f := by
  intro s t
  let A : ℝ≥0 := ⟨K, hK⟩
  rw [edist_nndist, edist_nndist]
  change (↑(nndist (f s) (f t)) : ℝ≥0∞) ≤
    (A : ℝ≥0∞) * (↑(nndist s t) : ℝ≥0∞) ^ γ
  rw [← ENNReal.coe_rpow_of_nonneg _ hγ.le, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (h s t))

/-- At one fixed moment assumption, a single jointly measurable version
has every positive Hölder order `γ` with `d + γ * p < q`. -/
theorem exists_joint_holder_all_strict (hX : IsKolmogorovProcess X P p q M)
    (F : ℕ → Finset T)
    (hnet : ∀ n t, ∃ s ∈ F n, edist t s ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (d : ℝ) (hd : 0 ≤ d) (hdq : d < q)
    (hF : ∀ n, ((MetricKolmogorovDyadic.edges F n).card : ℝ≥0∞) ≤
      C * ((2 : ℝ≥0∞)^d)^n) :
    ∃ Z : T → Ω → ℝ, Measurable (Function.uncurry Z) ∧ (∀ t, Z t =ᵐ[P] X t) ∧
      ∀ ω, Continuous (fun t ↦ Z t ω) ∧
        ∀ γ : ℝ, 0 < γ → d + γ*p < q →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Z s ω) (Z t ω) ≤ K * dist s t ^ γ := by
  classical
  let L := (q - d) / p
  have hL : 0 < L := div_pos (sub_pos.mpr hdq) hX.p_pos
  let e (n : ℕ) := L * (HolderExhaustion.fraction n)^2
  have epos (n : ℕ) : 0 < e n :=
    mul_pos hL (sq_pos_of_pos (HolderExhaustion.fraction_pos n))
  have elimit (n : ℕ) : e n < L := by
    have h := pow_lt_one₀ (HolderExhaustion.fraction_pos n).le
      (HolderExhaustion.fraction_lt_one n) (by decide : (2 : ℕ) ≠ 0)
    simpa only [e, mul_one] using mul_lt_mul_of_pos_left h hL
  have lgap {γ : ℝ} : γ < L ↔ d + γ*p < q := by
    rw [lt_div_iff₀ hX.p_pos]
    constructor <;> intro h <;> linarith
  have htb : TotallyBounded (univ : Set T) := MetricKolmogorovModulus.totallyBounded_of_nets F hnet
  have : SeparableSpace T := isSeparable_univ_iff.mp htb.isSeparable
  obtain ⟨B, hB⟩ := Metric.isBounded_iff_nndist.mp htb.isBounded
  have hB' (s t : T) : edist s t ≤ (B : ℝ≥0∞) := by
    rw [edist_nndist]
    exact ENNReal.coe_le_coe.mpr (hB (mem_univ s) (mem_univ t))
  have hm (n : ℕ) := exists_joint_holder_modification hX F hnet C hC d (e n)
    hd (epos n) (lgap.mp (elimit n)) hF
  choose V hVm hVmod hVhold using hm
  have hhold (n : ℕ) (ω : Ω) : ∃ K : ℝ≥0, HolderWith K ⟨e n, (epos n).le⟩
      (fun t ↦ V n t ω) := by
    obtain ⟨K, hK, hfit⟩ := hVhold n ω
    exact ⟨⟨K, hK⟩, holderWith_of_real hK (epos n) hfit⟩
  have hcont (n : ℕ) (ω : Ω) : Continuous (fun t ↦ V n t ω) := by
    obtain ⟨_, h⟩ := hhold n ω
    exact h.continuous (epos n)
  have hsame (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, V 0 t ω = V n t ω :=
    MetricKolmogorovAgreement.ae_equal_continuous_modifications (V 0) (V n)
      (ae_of_all _ (hcont 0)) (ae_of_all _ (hcont n))
      (fun t ↦ (hVmod 0 t).trans (hVmod n t).symm)
  let Good (ω : Ω) : Prop := ∀ n t, V 0 t ω = V n t ω
  have hg : ∀ᵐ ω ∂P, Good ω := ae_all_iff.mpr hsame
  have hgm : MeasurableSet {ω | Good ω} := by
    have hnull : P {ω | ¬Good ω} = 0 := ae_iff.mp hg
    simpa only [compl_ofPred, not_not] using (measurableSet_of_null hnull).compl
  let Z (t : T) (ω : Ω) : ℝ := if Good ω then V 0 t ω else 0
  have hZm : Measurable (Function.uncurry Z) :=
    (hVm 0).piecewise (hgm.preimage measurable_snd) measurable_const
  refine ⟨Z, hZm, ?_, ?_⟩
  · intro t
    filter_upwards [hg, hVmod 0 t] with ω hω ht
    simpa only [Z, ite_eq_left hω] using ht
  · intro ω
    by_cases hω : Good ω
    · refine ⟨by simpa only [Z, ite_eq_left hω] using hcont 0 ω, ?_⟩
      intro γ hγ hγq
      obtain ⟨n, hn⟩ := (HolderExhaustion.eventually_power_gt L γ hL (lgap.mpr hγq)).exists
      have he : γ ≤ e n := hn.le
      obtain ⟨K, hK⟩ := hhold n ω
      let g : ℝ≥0 := ⟨γ, hγ.le⟩
      have hgval : (g : ℝ) = γ := rfl
      have hs : g ≤ (⟨e n, (epos n).le⟩ : ℝ≥0) := he
      let J := K * B ^ ((⟨e n, (epos n).le⟩ : ℝ≥0) - g : ℝ)
      have hJ : HolderWith J g (fun t ↦ V n t ω) := hK.of_le hB' hs
      refine ⟨J, J.property, ?_⟩
      intro s t
      simpa only [Z, ite_eq_left hω, hω n s, hω n t, hgval] using hJ.dist_le s t
    · refine ⟨?_, ?_⟩
      · simpa only [Z, ite_eq_right hω] using
          (continuous_const : Continuous (fun _ : T ↦ (0 : ℝ)))
      · intro γ _ _
        refine ⟨0, le_rfl, ?_⟩
        intro s t
        simp only [Z, ite_eq_right hω, dist_self, zero_mul, le_rfl]

end BCCK.MetricKolmogorovControlledNets
