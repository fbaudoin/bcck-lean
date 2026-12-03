module

public import BCCK.HilbertWienerTransport
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.LpOrder

/-! # Genuine continuity of Wiener expansions under degreewise contractions -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace BCCK.WienerSmoothingLimit

variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] [TopologicalSpace A]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "I" => HilbertWienerTransport.integral D basis

variable (M : A → (n : ℕ) →
    HilbertWienerTransport.Kernel H n →L[ℝ] HilbertWienerTransport.Kernel H n)
  (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
  (hs : ∀ a n, ‖M a n‖ ≤ 1)
  (hc : ∀ n (u : HilbertWienerTransport.Kernel H n), Continuous (fun a ↦ M a n u))
  (hf : Summable (fun n ↦ ‖HilbertWienerTransport.integral D basis n (f n)‖))

def value (a : A) : Lp ℝ 2 P := ∑' n, I n (M a n (f n))

include hs in
omit [TopologicalSpace A] in
theorem norm_integral_le (a : A) (n : ℕ) :
    ‖I n (M a n (f n))‖ ≤ ‖I n (f n)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [HilbertWienerTransport.norm_integral_sq, HilbertWienerTransport.norm_integral_sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using (M a n).le_of_opNorm_le (hs a n) (f n)

include hs hf in
omit [TopologicalSpace A] in
theorem hasSum_value (a : A) :
    HasSum (fun n ↦ I n (M a n (f n))) (value D basis M f a) :=
  (hf.of_norm_bounded (norm_integral_le D basis M f hs a)).hasSum

include hs hc hf in
theorem continuous_value : Continuous (value D basis M f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_tsum_of_dominated_convergence hf
    (fun n ↦ ((I n).continuous.comp (hc n (f n))).tendsto a)
    (Eventually.of_forall (norm_integral_le D basis M f hs))

omit [TopologicalSpace A] in
theorem value_eq (a : A) (hm : ∀ n, M a n (f n) = f n) :
    value D basis M f a = ∑' n, I n (f n) := by
  simp only [value, hm]

include hs hc hf in
theorem ae_nonneg_at_closure (E : Set A) (a : A) (ha : a ∈ closure E)
    (hE : ∀ b ∈ E, 0 ≤ᵐ[P] value D basis M f b) : 0 ≤ᵐ[P] value D basis M f a := by
  have hclosed : IsClosed {b : A | 0 ≤ value D basis M f b} :=
    (isClosed_Ici : IsClosed (Ici (0 : Lp ℝ 2 P))).preimage (continuous_value D basis M f hs hc hf)
  apply (Lp.coeFn_nonneg _).mpr
  exact closure_minimal (fun b hb ↦ (Lp.coeFn_nonneg _).mp (hE b hb)) hclosed ha

end BCCK.WienerSmoothingLimit
