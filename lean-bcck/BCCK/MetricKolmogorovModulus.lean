module
public import BCCK.MetricKolmogorovChaining
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Explicit Hölder modulus from actual dyadic chains

The geometric chain modulus gives uniform continuity, a real local Hölder bound,
and a global bound using the actual totally bounded image. Finite nets prove
total boundedness; no bounded-image conclusion is supplied as a source premise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.MetricKolmogorovModulus
variable {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
lemma uniformContinuous_of_dyadic_modulus (Y : T → E) (θ : ℝ≥0∞) (hθ : θ < 1)
    (N : ℕ) (hY : ∀ n, N ≤ n → ∀ s t,
      edist s t ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) →
      edist (Y s) (Y t) ≤ θ^n/(1-θ)+θ^n+θ^n/(1-θ)) : UniformContinuous Y := by
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
  have hd := ENNReal.Tendsto.div_const hp (Or.inr (tsub_pos_of_lt hθ).ne')
  have hm : Tendsto (fun n : ℕ ↦ θ^n/(1-θ)+θ^n+θ^n/(1-θ)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div,zero_add,add_zero] using (hd.add hp).add hd
  apply EMetric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop N).and
    ((tendsto_order.mp hm).2 ε hε)).exists
  refine ⟨(((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞), ?_, ?_⟩
  · exact_mod_cast pow_pos (by norm_num : (0 : ℝ≥0) < 1/2) n
  · intro a b hab
    exact (hY n hn a b hab.le).trans_lt he
end BCCK.MetricKolmogorovModulus

namespace BCCK.MetricKolmogorovModulus
variable {T E : Type*} [MetricSpace T] [MetricSpace E]
lemma holder_near (Y : T → E) (γ A : ℝ) (hγ : 0 < γ) (hA : 0 ≤ A) (N : ℕ)
    (hY : ∀ n, N ≤ n → ∀ s t, dist s t ≤ (1/2 : ℝ)^n →
      dist (Y s) (Y t) ≤ A*((1/2 : ℝ)^γ)^n) :
    ∀ s t, dist s t ≤ (1/2 : ℝ)^N →
      dist (Y s) (Y t) ≤ (A*2^γ)*dist s t^γ := by
  intro s t hst
  by_cases heq : s=t
  · subst t
    simp only [dist_self,Real.zero_rpow hγ.ne',mul_zero,le_refl]
  have hd : 0 < dist s t := dist_pos.mpr heq
  have hpN : 0 < (1/2 : ℝ)^N := pow_pos (by norm_num) _
  obtain ⟨k,hk1,hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hpN)
    ((div_le_one hpN).mpr hst) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have hn1 : (1/2 : ℝ)^(N+k+1) < dist s t := by
    simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using (lt_div_iff₀ hpN).mp hk1
  have hn2 : dist s t ≤ (1/2 : ℝ)^(N+k) := by
    simpa only [pow_add,mul_comm] using (div_le_iff₀ hpN).mp hk2
  have hbase : (1/2 : ℝ)^(N+k) ≤ 2*dist s t := by
    rw [pow_succ] at hn1
    linarith
  have hpowers : ((1/2 : ℝ)^γ)^(N+k) = ((1/2 : ℝ)^(N+k))^γ := by
    rw [← Real.rpow_mul_natCast,← Real.rpow_natCast_mul,mul_comm γ] <;> norm_num
  calc
    dist (Y s) (Y t) ≤ A*((1/2 : ℝ)^γ)^(N+k) :=
      hY (N+k) (Nat.le_add_right N k) s t hn2
    _ = A*((1/2 : ℝ)^(N+k))^γ := congrArg (fun a : ℝ ↦ A*a) hpowers
    _ ≤ A*(2*dist s t)^γ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hbase hγ.le) hA
    _ = _ := by rw [Real.mul_rpow (by norm_num) dist_nonneg]; ring

lemma holder_global (Y : T → E) (hb : Bornology.IsBounded (range Y))
    (γ C δ : ℝ) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hloc : ∀ s t, dist s t ≤ δ → dist (Y s) (Y t) ≤ C*dist s t^γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, dist (Y s) (Y t) ≤ K*dist s t^γ := by
  let D := Metric.diam (range Y)
  let K := max C (D/δ^γ)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hpow : 0 < δ^γ := Real.rpow_pos_of_pos hδ γ
  refine ⟨K,le_trans hC (le_max_left _ _),?_⟩
  intro s t
  by_cases hst : dist s t ≤ δ
  · exact (hloc s t hst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg dist_nonneg γ))
  · have hfar : δ ≤ dist s t := (lt_of_not_ge hst).le
    have hp := Real.rpow_le_rpow hδ.le hfar hγ
    calc
      dist (Y s) (Y t) ≤ D := Metric.dist_le_diam_of_mem hb (mem_range_self _) (mem_range_self _)
      _ = (D/δ^γ)*δ^γ := (div_mul_cancel₀ D hpow.ne').symm
      _ ≤ (D/δ^γ)*dist s t^γ :=
        mul_le_mul_of_nonneg_left hp (div_nonneg hD hpow.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg dist_nonneg γ)
end BCCK.MetricKolmogorovModulus

namespace BCCK.MetricKolmogorovModulus
variable {T E : Type*} [MetricSpace T] [MetricSpace E]
lemma real_modulus (Y : T → E) (θ : ℝ≥0) (hθ : θ < 1) (N : ℕ)
    (hY : ∀ n, N ≤ n → ∀ s t,
      edist s t ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) →
      edist (Y s) (Y t) ≤ (θ : ℝ≥0∞)^n/(1-θ)+(θ : ℝ≥0∞)^n+(θ : ℝ≥0∞)^n/(1-θ)) :
    ∀ n, N ≤ n → ∀ s t, dist s t ≤ (1/2 : ℝ)^n →
      dist (Y s) (Y t) ≤ (2/(1-(θ : ℝ))+1)*(θ : ℝ)^n := by
  intro n hn s t hst
  have hst' : edist s t ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞) := by
    rw [edist_nndist,ENNReal.coe_le_coe]
    exact_mod_cast hst
  have hden : (1-(θ : ℝ≥0∞)) ≠ 0 := (tsub_pos_of_lt (ENNReal.coe_lt_one_iff.mpr hθ)).ne'
  have hp : (θ : ℝ≥0∞)^n ≠ ⊤ := by finiteness
  have hq : (θ : ℝ≥0∞)^n/(1-θ) ≠ ⊤ := by finiteness [hden]
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hq,hp⟩,hq⟩) (hY n hn s t hst')
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hq,hp⟩) hq,
    ENNReal.toReal_add hq hp,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hθ.le) (by simp),
    ENNReal.coe_toReal,ENNReal.toReal_one,← dist_edist] at he
  convert he using 1; ring
end BCCK.MetricKolmogorovModulus

namespace BCCK.MetricKolmogorovModulus
variable {T : Type*} [PseudoEMetricSpace T]
lemma totallyBounded_of_nets (F : ℕ → Finset T)
    (hcover : ∀ n t, ∃ s ∈ F n,
      edist t s ≤ (((1/2 : ℝ≥0)^n : ℝ≥0) : ℝ≥0∞)) : TotallyBounded (univ : Set T) := by
  apply EMetric.totallyBounded_iff.mpr
  intro ε hε
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1/2 : ℝ≥0∞) < 1)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hp).2 ε hε).exists
  refine ⟨↑(F n),(F n).finite_toSet,?_⟩
  intro t ht
  obtain ⟨s,hs,hd⟩ := hcover n t
  apply mem_iUnion.mpr
  refine ⟨s,mem_iUnion.mpr ⟨hs,?_⟩⟩
  apply lt_of_le_of_lt hd
  simpa only [ENNReal.coe_pow,ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_one,ENNReal.coe_ofNat] using hn
end BCCK.MetricKolmogorovModulus
