module
public import BCCK.ClosedFormYosidaResolvent

/-! # Resolvent uniqueness and convergence on the genuine unbounded generator domain -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section

namespace BCCK.ClosedFormYosidaCore
open ClosedFormYosidaResolvent

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖)

local notation "R" => ClosedFormResolvent.resolvent j
local notation "J" => small j

include hj in
/-- Any solution of the weak shifted equation equals the constructed resolvent. -/
theorem small_unique (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f u : H)
    (h : ClosedFormAssociation.WeakGraph j u (δ⁻¹ • (u-f))) : J δ f = u := by
  have he := congrArg (δ • ·) ((ClosedFormAssociation.weakGraph_iff j _ _).mp h)
  change δ • R (u - δ⁻¹ • (u-f)) = δ • u at he
  rw [← map_smul,smul_sub,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul,
    map_sub,map_smul,map_sub] at he
  have hB : coefficient j δ u = R f := by
    rw [coefficient_eq]
    change δ • u + (1-δ) • R u = R f
    rw [← he]
    module
  have hk := coefficient_unit j hj δ hδ hδ₁
  rw [small]
  change Ring.inverse (coefficient j δ) (R f) = u
  rw [← hB]
  change (Ring.inverse (coefficient j δ) * coefficient j δ) u = u
  rw [Ring.inverse_mul_cancel _ hk]
  rfl

include hj in
theorem small_on_graph (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f a : H)
    (h : ClosedFormAssociation.WeakGraph j f a) : J δ f - f = δ • J δ a := by
  have he : J δ (f - δ • a) = f := by
    apply small_unique j hj δ hδ hδ₁
    rwa [sub_sub_cancel,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  rw [map_sub,map_smul] at he
  apply (sub_eq_iff_eq_add).mpr
  rw [add_comm]
  exact (sub_eq_iff_eq_add).mp he

include hj in
theorem small_error_on_graph (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f a : H)
    (h : ClosedFormAssociation.WeakGraph j f a) :
    ‖J δ f - f‖ ≤ δ * ‖a‖ := by
  rw [small_on_graph j hj δ hδ hδ₁ f a h,norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left (small_norm_apply_le j hj δ hδ hδ₁ a) hδ.le

include hj in
/-- For any positive sequence decreasing to zero, the actual resolvents tend strongly to one. -/
theorem small_strongly_converges (hd : DenseRange j) (d : ℕ → ℝ)
    (hpos : ∀ n, 0 < d n) (hle : ∀ n, d n ≤ 1) (hz : Tendsto d atTop (𝓝 0)) (f : H) :
    Tendsto (fun n ↦ J (d n) f) atTop (𝓝 f) := by
  let A := ClosedFormResolvent.generator j hd
  have hD : Dense (A.domain : Set H) := ClosedFormResolvent.generator_dense j hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g,hnear,hg⟩ := (Metric.dense_iff.mp hD) f (ε/3) (by positivity)
  change dist g f < ε/3 at hnear
  let v : A.domain := ⟨g,hg⟩
  have hw := (ClosedFormResolvent.weak_graph j hd g (A v)).mp (A.mem_graph v)
  have ht : Tendsto (fun n ↦ d n * ‖A v‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hz.mul_const ‖A v‖
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp ht) (ε/3) (by positivity)
  refine ⟨N,fun n hn ↦ ?_⟩
  have hcore := small_error_on_graph j hj (d n) (hpos n) (hle n) g (A v) hw
  have hmiddle : dist (J (d n) g) g < ε/3 := by
    rw [dist_eq_norm]
    apply hcore.trans_lt
    have h := hN n hn
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hpos n).le (norm_nonneg _))] at h
  have hleft : dist (J (d n) f) (J (d n) g) ≤ dist f g := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact small_norm_apply_le j hj (d n) (hpos n) (hle n) (f-g)
  have ht := (dist_triangle (J (d n) f) (J (d n) g) f).trans
    (add_le_add le_rfl (dist_triangle (J (d n) g) g f))
  rw [dist_comm f g] at hleft
  linarith

end BCCK.ClosedFormYosidaCore
