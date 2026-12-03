module

public import BCCK.HilbertTensorTransport

/-! # Slotwise contractions on the actual complete Hilbert tensor powers -/

@[expose] public section
open Filter UniformSpace
open scoped NNReal Topology TensorProduct
noncomputable section
namespace BCCK.TensorContractionPower
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def algebraic (S : H →L[ℝ] H) : (n : ℕ) → Power H n →L[ℝ] Power H n
  | 0 => ContinuousLinearMap.id ℝ _
  | n + 1 => TensorProduct.mapL S (algebraic S n)

theorem algebraic_norm_le (S : H →L[ℝ] H) (hs : ‖S‖ ≤ 1) (n : ℕ) :
    ‖algebraic S n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    change ‖TensorProduct.mapL S (algebraic S n)‖ ≤ 1
    apply (TensorProduct.norm_mapL_le S (algebraic S n)).trans
    simpa only [mul_one] using mul_le_mul hs ih (norm_nonneg _) zero_le_one

theorem algebraic_pure (S : H →L[ℝ] H) {n : ℕ} (x : Fin n → H) :
    algebraic S n (pure H x) = pure H (fun i ↦ S (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.mapL S (algebraic S n)
      (x 0 ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ x i.succ)) =
      S (x 0) ⊗ₜ[ℝ] pure H (fun i : Fin n ↦ S (x i.succ))
    rw [TensorProduct.mapL_tmul, ih]

def operator (S : H →L[ℝ] H) (n : ℕ) : HilbertPower H n →L[ℝ] HilbertPower H n :=
  (algebraic S n).completion

theorem operator_pure (S : H →L[ℝ] H) {n : ℕ} (x : Fin n → H) :
    operator S n (pureHilbert H x) = pureHilbert H (fun i ↦ S (x i)) := by
  rw [operator, pureHilbert, ContinuousLinearMap.completion_apply_coe, algebraic_pure]
  rfl

theorem norm_operator_le (S : H →L[ℝ] H) (hs : ‖S‖ ≤ 1) (n : ℕ) :
    ‖operator S n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  induction f using Completion.induction_on with
  | hp => exact isClosed_le ((operator S n).continuous.norm) (continuous_const.mul continuous_norm)
  | ih f =>
    rw [operator, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact (algebraic S n).le_of_opNorm_le (algebraic_norm_le S hs n) _

theorem operator_id (n : ℕ) :
    operator (ContinuousLinearMap.id ℝ H) n = ContinuousLinearMap.id ℝ _ := by
  apply continuousLinearMap_ext_pure H
  intro h
  simp only [operator_pure, ContinuousLinearMap.id_apply]

theorem operator_permute (S : H →L[ℝ] H) {n : ℕ} (p : Equiv.Perm (Fin n))
    (u : HilbertPower H n) :
    operator S n (permute H p u) = permute H p (operator S n u) := by
  have he := continuousLinearMap_ext_pure H
    ((operator S n).comp (permute H p).toContinuousLinearMap)
    ((permute H p).toContinuousLinearMap.comp (operator S n))
    (fun h ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        permute_pureHilbert, operator_pure]
      rfl)
  exact congrArg (fun L ↦ L u) he

def symmetric (S : H →L[ℝ] H) (n : ℕ) : SymmetricPower H n →L[ℝ] SymmetricPower H n :=
  ((operator S n).comp (SymmetricPower H n).subtypeL).codRestrict _ (fun u p ↦ by
    change permute H p (operator S n u.val) = operator S n u.val
    rw [← operator_permute S, u.property p])

theorem norm_symmetric_le (S : H →L[ℝ] H) (hs : ‖S‖ ≤ 1) (n : ℕ) :
    ‖symmetric S n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  exact (operator S n).le_of_opNorm_le (norm_operator_le S hs n) u.val

theorem continuous_algebraic_orbit (S : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ u, Continuous (fun t ↦ S t u)) (n : ℕ) (u : Power H n) :
    Continuous (fun t ↦ algebraic (S t) n u) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun t ↦ TensorProduct.mapL (S t) (algebraic (S t) n) u)
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.mapL_tmul]
      exact TensorProduct.continuous_tmul.comp ((hc x).prodMk (ih y))
    | add x y hx hy =>
      simp only [map_add]
      exact hx.add hy

theorem continuous_orbit (S : ℝ≥0 → H →L[ℝ] H) (hs : ∀ t, ‖S t‖ ≤ 1)
    (hc : ∀ u, Continuous (fun t ↦ S t u)) (n : ℕ) (u : HilbertPower H n) :
    Continuous (fun t ↦ operator (S t) n u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv⟩ := (Completion.denseRange_coe (α := Power H n)).exists_dist_lt u (by positivity : 0 < ε/3)
  have hcv : Continuous (fun s : ℝ≥0 ↦ operator (S s) n (v : HilbertPower H n)) := by
    simp only [operator, ContinuousLinearMap.completion_apply_coe]
    exact (Completion.continuous_coe (α := Power H n)).comp (continuous_algebraic_orbit S hc n v)
  filter_upwards [Metric.tendsto_nhds.mp (hcv.tendsto t) (ε/3) (by positivity)] with s hvs
  have hd (a : ℝ≥0) : dist (operator (S a) n u) (operator (S a) n v) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (operator (S a) n).le_of_opNorm_le (norm_operator_le (S a) (hs a) n)
      (u - (v : HilbertPower H n))
  have htri := dist_triangle4 (operator (S s) n u) (operator (S s) n v)
    (operator (S t) n v) (operator (S t) n u)
  rw [dist_comm (operator (S t) n v)] at htri
  linarith [hd s, hd t]

end BCCK.TensorContractionPower
