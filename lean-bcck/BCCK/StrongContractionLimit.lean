module
public import BCCK.ContractiveExponentialComparison
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # The genuine strong limit of commuting contraction exponentials -/

@[expose] public section
open Filter Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.StrongContractionLimit
open ContractiveOperatorExponential ContractiveExponentialComparison

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bounded commuting generators whose action converges on a dense core. -/
structure Approximation (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  generator : ℕ → H →L[ℝ] H
  commutes : ∀ m n, Commute (generator m) (generator n)
  contractive : ∀ n t, 0 ≤ t → ‖evolution (generator n) t‖ ≤ 1
  dense_core : Dense {f : H | CauchySeq (fun n ↦ generator n f)}

namespace Approximation

variable (A : Approximation H)

def stages (n : ℕ) (t : ℝ≥0) : H →L[ℝ] H := evolution (A.generator n) t

theorem stages_norm_apply (n : ℕ) (t : ℝ≥0) (f : H) : ‖A.stages n t f‖ ≤ ‖f‖ :=
  apply_norm_le (A.generator n) (A.contractive n) t t.property f

theorem stages_dist (n : ℕ) (t : ℝ≥0) (f g : H) :
    dist (A.stages n t f) (A.stages n t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact A.stages_norm_apply n t (f-g)

variable [CompleteSpace H]

theorem stage_difference (m n : ℕ) (t : ℝ≥0) (f : H) :
    dist (A.stages m t f) (A.stages n t f) ≤ (t:ℝ)*dist (A.generator m f) (A.generator n f) := by
  rw [dist_eq_norm,dist_eq_norm]
  exact difference_bound (A.generator n) (A.generator m) (A.commutes n m)
    (A.contractive n) (A.contractive m) t t.property f

/-- The actual stage orbits are uniformly Cauchy on every bounded time interval. -/
theorem uniform_cauchy (f : H) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      dist (A.stages m t f) (A.stages n t f) < ε := by
  obtain ⟨g,hfg,hg⟩ := Metric.dense_iff.mp A.dense_core f (ε/4) (by positivity)
  change dist g f < ε/4 at hfg
  change CauchySeq (fun n ↦ A.generator n g) at hg
  let δ := ε/(4*((T:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg δ hδ
  refine ⟨N,fun m hm n hn t ht ↦ ?_⟩
  have hgmn : dist (A.stages m t g) (A.stages n t g) ≤ ε/4 := by
    apply (A.stage_difference m n t g).trans
    have hb := mul_le_mul (show (t:ℝ) ≤ T from ht) (hN m hm n hn).le dist_nonneg T.property
    apply hb.trans
    dsimp [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hl := A.stages_dist m t f g
  rw [dist_comm f g] at hl
  have hr := A.stages_dist n t g f
  have htri := (dist_triangle (A.stages m t f) (A.stages m t g) (A.stages n t f)).trans
    (add_le_add le_rfl (dist_triangle (A.stages m t g) (A.stages n t g) (A.stages n t f)))
  linarith

theorem cauchy (t : ℝ≥0) (f : H) : CauchySeq (fun n ↦ A.stages n t f) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := A.uniform_cauchy f t ε hε
  exact ⟨N,fun m hm n hn ↦ hN m hm n hn t le_rfl⟩

/-- The completed orbit in the original Hilbert space. -/
def limit (t : ℝ≥0) (f : H) : H := (cauchySeq_tendsto_of_complete (A.cauchy t f)).choose

theorem tendsto_limit (t : ℝ≥0) (f : H) :
    Tendsto (fun n ↦ A.stages n t f) atTop (𝓝 (A.limit t f)) :=
  (cauchySeq_tendsto_of_complete (A.cauchy t f)).choose_spec

theorem limit_norm_le (t : ℝ≥0) (f : H) : ‖A.limit t f‖ ≤ ‖f‖ :=
  le_of_tendsto (A.tendsto_limit t f).norm (Eventually.of_forall (fun n ↦ A.stages_norm_apply n t f))

/-- The actual strong limit retains linearity and contraction. -/
def operator (t : ℝ≥0) : H →L[ℝ] H :=
  (show H →ₗ[ℝ] H from
    { toFun := A.limit t
      map_add' := fun f g ↦ tendsto_nhds_unique (A.tendsto_limit t (f+g))
        (by simpa only [map_add] using (A.tendsto_limit t f).add (A.tendsto_limit t g))
      map_smul' := fun a f ↦ tendsto_nhds_unique (A.tendsto_limit t (a • f))
        (by simpa only [map_smul,RingHom.id_apply] using (A.tendsto_limit t f).const_smul a) }).mkContinuous
    1 (fun f ↦ by
      change ‖A.limit t f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact A.limit_norm_le t f)

theorem operator_apply (t : ℝ≥0) (f : H) : A.operator t f = A.limit t f := rfl

theorem uniform_limit (f : H) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ t : ℝ≥0, t ≤ T →
      dist (A.stages m t f) (A.operator t f) ≤ ε := by
  obtain ⟨N,hN⟩ := A.uniform_cauchy f T ε hε
  refine ⟨N,fun m hm t ht ↦ ?_⟩
  rw [operator_apply]
  exact le_of_tendsto (tendsto_const_nhds.dist (A.tendsto_limit t f))
    (eventually_atTop.mpr ⟨N,fun n hn ↦ (hN m hm n hn t ht).le⟩)

theorem operator_zero : A.operator 0 = 1 := by
  ext f
  rw [operator_apply,one_apply_eq_self]
  apply tendsto_nhds_unique (A.tendsto_limit 0 f)
  simpa only [stages,NNReal.coe_zero,evolution_zero,one_apply_eq_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f) atTop (𝓝 f))

theorem continuous_orbit (f : H) : Continuous (fun t : ℝ≥0 ↦ A.operator t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let T := t+1
  obtain ⟨N,hN⟩ := A.uniform_limit f T (ε/4) (by positivity)
  have hC := ((orbit_continuous (A.generator N) f).comp NNReal.continuous_coe).continuousAt
    (x := t)
  obtain ⟨δ,hδ,hcont⟩ := (Metric.continuousAt_iff.mp hC) (ε/4) (by positivity)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun u hu ↦ ?_⟩
  have htu : u ≤ T := by
    change (u:ℝ) ≤ (t:ℝ)+1
    have h := (hu.trans_le (min_le_right _ _))
    change dist (u:ℝ) (t:ℝ) < 1 at h
    have hd := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using h : |(u:ℝ)-(t:ℝ)| < 1)).1
    linarith
  have htt : t ≤ T := le_add_of_nonneg_right zero_le_one
  have huv := hcont (hu.trans_le (min_le_left _ _))
  have hl := hN N le_rfl u htu
  rw [dist_comm] at hl
  have hr := hN N le_rfl t htt
  have htri := (dist_triangle (A.operator u f) (A.stages N u f) (A.operator t f)).trans
    (add_le_add le_rfl (dist_triangle (A.stages N u f) (A.stages N t f) (A.operator t f)))
  change dist (A.stages N u f) (A.stages N t f) < ε/4 at huv
  linarith

end Approximation

end BCCK.StrongContractionLimit
