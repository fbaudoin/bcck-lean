module
public import BCCK.GasketSmallResolventMarkov
public import BCCK.ClosedFormYosidaApproximants
public import BCCK.ContractiveOperatorExponential
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Positivity and the unit interval for the literal bounded Yosida exponentials and their limits -/

@[expose] public section
open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.GasketYosidaOrder
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert

local notation "ν" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) ν
local notation "L" => (H →L[ℝ] H)
local notation "ev" => ContractiveOperatorExponential.evolution
local notation "𝒥" => GasketEnergyHilbert.inclusion

/-- Pointwise membership in a closed real set is stable under strong normalized L² convergence. -/
theorem ae_mem_of_tendsto (s : Set ℝ) (hs : IsClosed s) (f : ℕ → H) (g : H)
    (ht : Tendsto f atTop (𝓝 g)) (hf : ∀ n, ∀ᵐ x ∂ν, f n x ∈ s) :
    ∀ᵐ x ∂ν, g x ∈ s := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hk,ae_all_iff.mpr hf] with x hx hfx
  exact hs.mem_of_tendsto hx (Eventually.of_forall fun n ↦ hfx (k n))

/-- The classes with almost-everywhere membership in a closed real set are norm closed. -/
theorem isClosed_ae_mem (s : Set ℝ) (hs : IsClosed s) :
    IsClosed {f : H | ∀ᵐ x ∂ν, f x ∈ s} :=
  IsSeqClosed.isClosed (fun _ _ hf ht ↦ ae_mem_of_tendsto s hs _ _ ht hf)

/-- The exact real Poisson coefficients multiplying the powers of the resolvent. -/
def weight (q : ℝ) (n : ℕ) : ℝ := Real.exp (-q) * ((n.factorial:ℝ)⁻¹ * q^n)

theorem weight_nonneg (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : 0 ≤ weight q n := by
  unfold weight
  positivity

theorem weight_hasSum (q : ℝ) : HasSum (weight q) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) q).const_smul (Real.exp (-q))
  have he : Real.exp (-q) * NormedSpace.exp q = 1 := by
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold weight
  simpa only [smul_eq_mul,he] using h

/-- The original operator exponential is precisely the Poisson sum on every L² vector. -/
theorem shifted_hasSum (J : L) (q : ℝ) (f : H) :
    HasSum (fun n ↦ weight q n • (J^n) f) (ev (J-1) q f) := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (q • J)).const_smul (Real.exp (-q))
  have hm := hs.mapL (ContinuousLinearMap.apply ℝ H f)
  rw [ContractiveOperatorExponential.shifted_factor]
  have hp (n : ℕ) : (q • J)^n = q^n • J^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ q, pow_succ J, ih]
      apply ContinuousLinearMap.ext
      intro z
      simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm q (q ^ n)]
  simpa only [ContinuousLinearMap.apply_apply, smul_apply, hp, smul_smul, weight, mul_assoc]
    using hm

private theorem partial_values (J : L) (q : ℝ) (f : H) (n : ℕ) :
    ∀ᵐ x ∂ν, (∑ i ∈ Finset.range n, weight q i • (J^i) f : H) x =
      ∑ i ∈ Finset.range n, weight q i * ((J^i) f) x := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty, Pi.zero_apply]
      using (Lp.coeFn_zero ℝ 2 ν).mono (fun _ h ↦ h)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih,Lp.coeFn_add (∑ i ∈ Finset.range n, weight q i • (J^i) f)
      (weight q n • (J^n) f),Lp.coeFn_smul (weight q n) ((J^n) f)] with x hx ha hb
    rw [ha,Pi.add_apply,hx,hb,Pi.smul_apply,smul_eq_mul]

private theorem pow_mem (J : L) (s : Set ℝ)
    (hJs : ∀ f : H, (∀ᵐ x ∂ν, f x ∈ s) → ∀ᵐ x ∂ν, (J f) x ∈ s)
    (f : H) (hf : ∀ᵐ x ∂ν, f x ∈ s) (n : ℕ) :
    ∀ᵐ x ∂ν, ((J^n) f) x ∈ s := by
  induction n with
  | zero => simpa only [pow_zero,one_apply_eq_self] using hf
  | succ n ih => simpa only [pow_succ',mul_apply_eq_comp] using hJs _ ih

/-- The bounded Poisson exponential preserves nonnegativity. -/
theorem shifted_nonnegative (J : L) (q : ℝ) (hq : 0 ≤ q)
    (hJ : ∀ f : H, (∀ᵐ x ∂ν, 0 ≤ f x) → ∀ᵐ x ∂ν, 0 ≤ (J f) x)
    (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) : ∀ᵐ x ∂ν, 0 ≤ (ev (J-1) q f) x := by
  apply ae_mem_of_tendsto (Ici 0) isClosed_Ici _ _ (shifted_hasSum J q f).tendsto_sum_nat
  intro n
  filter_upwards [partial_values J q f n,ae_all_iff.mpr (pow_mem J (Ici 0) hJ f hf)]
    with x hx hp
  rw [mem_Ici,hx]
  exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (weight_nonneg q hq i) (hp i))

/-- The bounded Poisson exponential preserves the unit interval almost everywhere. -/
theorem shifted_unit_interval (J : L) (q : ℝ) (hq : 0 ≤ q)
    (hJ : ∀ f : H, (∀ᵐ x ∂ν, f x ∈ Icc 0 1) → ∀ᵐ x ∂ν, (J f) x ∈ Icc 0 1)
    (f : H) (hf : ∀ᵐ x ∂ν, f x ∈ Icc 0 1) : ∀ᵐ x ∂ν, (ev (J-1) q f) x ∈ Icc 0 1 := by
  apply ae_mem_of_tendsto (Icc 0 1) isClosed_Icc _ _ (shifted_hasSum J q f).tendsto_sum_nat
  intro n
  filter_upwards [partial_values J q f n,ae_all_iff.mpr (pow_mem J (Icc 0 1) hJ f hf)]
    with x hx hp
  rw [hx]
  refine ⟨Finset.sum_nonneg (fun i _ ↦ mul_nonneg (weight_nonneg q hq i) (hp i).1),?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, weight q i :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_of_le_one_right (weight_nonneg q hq i) (hp i).2)
    _ ≤ 1 := by
      rw [← (weight_hasSum q).tsum_eq]
      exact (weight_hasSum q).summable.sum_le_tsum _ (fun i _ ↦ weight_nonneg q hq i)

/-- The original bounded Yosida exponentials preserve positivity and the unit interval. -/
theorem bounded_order (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ f : H, (∀ᵐ x ∂ν, 0 ≤ f x) →
      ∀ᵐ x ∂ν, (ev (ClosedFormYosidaApproximants.approximant 𝒥 n) t f) x ≥ 0) ∧
    (∀ f : H, (∀ᵐ x ∂ν, f x ∈ Icc 0 1) →
      ∀ᵐ x ∂ν, (ev (ClosedFormYosidaApproximants.approximant 𝒥 n) t f) x ∈ Icc 0 1) := by
  let δ := ClosedFormYosidaApproximants.step n
  have hδ : 0 < δ := ClosedFormYosidaApproximants.step_pos n
  have hδ' : δ ≤ 1 := ClosedFormYosidaApproximants.step_le_one n
  let J := ClosedFormYosidaResolvent.small 𝒥 δ
  have hEq : ev (ClosedFormYosidaApproximants.approximant 𝒥 n) t = ev (J-1) (t*δ⁻¹) := by
    change NormedSpace.exp (t • δ⁻¹ • (J-1)) = NormedSpace.exp ((t*δ⁻¹) • (J-1))
    rw [smul_smul]
  rw [hEq]
  exact ⟨shifted_nonnegative J _ (mul_nonneg ht (inv_nonneg.mpr hδ.le))
      (GasketSmallResolventMarkov.nonnegative δ hδ hδ'),
    shifted_unit_interval J _ (mul_nonneg ht (inv_nonneg.mpr hδ.le))
      (GasketSmallResolventMarkov.unit_interval δ hδ hδ')⟩

/-- Every strong limit of the original bounded Yosida exponentials retains both order properties. -/
theorem strong_limit_order (t : ℝ) (ht : 0 ≤ t) (T : L)
    (hT : ∀ f : H, Tendsto
      (fun n ↦ ev (ClosedFormYosidaApproximants.approximant 𝒥 n) t f) atTop (𝓝 (T f))) :
    (∀ f : H, (∀ᵐ x ∂ν, 0 ≤ f x) → ∀ᵐ x ∂ν, 0 ≤ (T f) x) ∧
    (∀ f : H, (∀ᵐ x ∂ν, f x ∈ Icc 0 1) → ∀ᵐ x ∂ν, (T f) x ∈ Icc 0 1) := by
  exact ⟨fun f hf ↦ ae_mem_of_tendsto (Ici 0) isClosed_Ici _ _ (hT f)
    (fun n ↦ (bounded_order n t ht).1 f hf),
    fun f hf ↦ ae_mem_of_tendsto (Icc 0 1) isClosed_Icc _ _ (hT f)
    (fun n ↦ (bounded_order n t ht).2 f hf)⟩

end BCCK.GasketYosidaOrder
