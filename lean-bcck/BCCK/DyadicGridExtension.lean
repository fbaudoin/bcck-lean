module
public import BCCK.DyadicClockApproximation
public import BCCK.MetricKolmogorovChaining

/-! # Continuous extension of a compatible dyadic trajectory -/

@[expose] public section
open Filter Set
open scoped NNReal ENNReal Topology
noncomputable section

namespace BCCK.DyadicGridExtension
open DyadicGridLaw DyadicClockApproximation

variable {X : Type*} [MetricSpace X]

/-- Eventual geometric control of all neighboring edges on each bounded time window. -/
def Good (θ : ℝ≥0∞) (a : ℕ → ℕ → X) : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < L*2^n,
    edist (a n k) (a n (k+1)) ≤ θ^n

def Coherent (a : ℕ → ℕ → X) : Prop :=
  ∀ n, DiscreteGridMarginals.evenSample (a (n+1)) = a n

theorem projection_step {a : ℕ → ℕ → X} (hc : Coherent a)
    {θ : ℝ≥0∞} (hθ : θ < 1) {L N : ℕ}
    (hgood : ∀ n ≥ N, ∀ k < L*2^n, edist (a n k) (a n (k+1)) ≤ θ^n)
    {t : ℝ≥0} (ht : t ≤ L) (n : ℕ) (hn : N ≤ n) :
    edist (a n (index n t)) (a (n+1) (index (n+1) t)) ≤ θ^n := by
  have heven : a (n+1) (2*index n t) = a n (index n t) := congrFun (hc n) (index n t)
  rcases index_succ n t with h | h
  · rw [h, heven, edist_self]
    exact zero_le
  · rw [h, ← heven]
    have hbound := index_bound L (n+1) ht
    rw [h] at hbound
    have hlt : 2*index n t < L*2^(n+1) := lt_of_lt_of_le (Nat.lt_succ_self _) hbound
    exact (hgood (n+1) (by omega) (2*index n t) hlt).trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_right zero_le hθ.le)

theorem projection_near {a : ℕ → ℕ → X} {θ : ℝ≥0∞} {L N : ℕ}
    (hgood : ∀ n ≥ N, ∀ k < L*2^n, edist (a n k) (a n (k+1)) ≤ θ^n)
    {s t : ℝ≥0} (hs : s ≤ L) (ht : t ≤ L) (n : ℕ) (hn : N ≤ n)
    (h : dist s t < mesh n) :
    edist (a n (index n s)) (a n (index n t)) ≤ θ^n := by
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm]
    exact this ht hs (by rwa [dist_comm]) (le_of_not_ge hst)
  rcases index_near_mono n hst h with heq | heq
  · rw [heq, edist_self]
    exact zero_le
  · have hbound := index_bound L n ht
    rw [heq] at hbound
    rw [heq]
    exact hgood n hn _ (lt_of_lt_of_le (Nat.lt_succ_self _) hbound)

/-- Eventual small dyadic edges and exact refinement give a continuous extension. -/
theorem exists_extension [CompleteSpace X] {a : ℕ → ℕ → X} (hc : Coherent a)
    {θ : ℝ≥0∞} (hθ : θ < 1) (hg : Good θ a) :
    ∃ f : C(ℝ≥0,X),
      (∀ t, Tendsto (fun n ↦ a n (index n t)) atTop (𝓝 (f t))) ∧
      ∀ n k, f (clock n k) = a n k := by
  have hlim (t : ℝ≥0) : ∃ y, Tendsto (fun n ↦ a n (index n t)) atTop (𝓝 y) := by
    obtain ⟨L,hL⟩ := exists_nat_gt t
    obtain ⟨N,hN⟩ := hg L
    obtain ⟨y,hy,_⟩ :=
      MetricKolmogorovChaining.exists_limit_of_eventual_geometric
        (fun n ↦ a n (index n t)) θ hθ N (projection_step hc hθ hN hL.le)
    exact ⟨y,hy⟩
  choose f hf using hlim
  have hbound (L : ℕ) :
      ∃ N, ∀ n ≥ N, ∀ s ≤ (L : ℝ≥0), ∀ t ≤ (L : ℝ≥0),
        dist s t < mesh n → edist (f s) (f t) ≤
          θ^n/(1-θ)+θ^n+θ^n/(1-θ) := by
    obtain ⟨N,hN⟩ := hg L
    have htail (t : ℝ≥0) (ht : t ≤ L) (n : ℕ) (hn : N ≤ n) :
        edist (a n (index n t)) (f t) ≤ θ^n/(1-θ) := by
      obtain ⟨y,hy,hyb⟩ :=
        MetricKolmogorovChaining.exists_limit_of_eventual_geometric
          (fun n ↦ a n (index n t)) θ hθ N (projection_step hc hθ hN ht)
      rw [tendsto_nhds_unique (hf t) hy]
      exact hyb n hn
    refine ⟨N,fun n hn s hs t ht hst ↦ ?_⟩
    calc
      edist (f s) (f t) ≤ edist (f s) (a n (index n s)) +
          edist (a n (index n s)) (a n (index n t)) + edist (a n (index n t)) (f t) :=
        edist_triangle4 _ _ _ _
      _ ≤ _ := by
        rw [edist_comm (f s)]
        exact add_le_add (add_le_add (htail s hs n hn) (projection_near hN hs ht n hn hst))
          (htail t ht n hn)
  have hfcont : Continuous f := by
    have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
    have hdiv : Tendsto (fun n : ℕ ↦ θ^n/(1-θ)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.div_const (b := 1-θ) hpow (Or.inr (tsub_pos_of_lt hθ).ne')
    have hsum : Tendsto (fun n : ℕ ↦ θ^n/(1-θ)+θ^n+θ^n/(1-θ)) atTop (𝓝 0) := by
      simpa using (hdiv.add hpow).add hdiv
    have hcOn (L : ℕ) : ContinuousOn f (Iic (L : ℝ≥0)) := by
      rw [EMetric.continuousOn_iff]
      intro s hs ε hε
      obtain ⟨N,hN⟩ := hbound L
      obtain ⟨n,hn,hnε⟩ : ∃ n, N ≤ n ∧ θ^n/(1-θ)+θ^n+θ^n/(1-θ) < ε := by
        have he := (tendsto_order.mp hsum).2 ε hε
        exact ((eventually_ge_atTop N).and he).exists
      refine ⟨(mesh n : ℝ≥0∞),by exact_mod_cast mesh_pos n,?_⟩
      intro t ht hst
      have hdist : dist s t < mesh n := by
        rw [edist_comm, edist_nndist] at hst
        exact_mod_cast hst
      rw [edist_comm]
      exact (hN n hn s hs t ht hdist).trans_lt hnε
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨L,hL⟩ := exists_nat_gt t
    exact (hcOn L t hL.le).continuousAt (Iic_mem_nhds hL)
  refine ⟨⟨f,hfcont⟩,hf,fun n k ↦ ?_⟩
  have hconst : (fun j ↦ a (n+j) (index (n+j) (clock n k))) = fun _ ↦ a n k := by
    funext j
    rw [index_clock_add]
    exact coherent_expand hc n k j
  have hshift : Tendsto (fun j ↦ a (n+j) (index (n+j) (clock n k))) atTop
      (𝓝 (f (clock n k))) := by
    simpa only [Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).mpr (hf (clock n k))
  rw [hconst] at hshift
  exact tendsto_nhds_unique hshift tendsto_const_nhds

end BCCK.DyadicGridExtension
