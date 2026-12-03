module
public import BCCK.ResolventEnergySpace

/-! # Actual resolvent vectors have uniformly bounded completed energy norm

The proved weak resolvent identity and contractive original inclusion give
the true shifted-energy norm bound. No bounded original generator,
energy bound or target energy-domain membership is supplied as a premise.
-/
@[expose] public section
open UniformSpace
open scoped InnerProductSpace
noncomputable section
namespace BCCK.ResolventEnergyBound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (R : H →L[ℝ] H) (hi : Function.Injective R)
  (hs : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
  (hn : ∀ u : SymmetricResolventOperator.domain R,
    inner ℝ (u : H) (SymmetricResolventOperator.operator R hi u) ≤ 0)
local notation "V" => ResolventEnergySpace.Space R hi hs hn
local notation "F" => Completion V
local notation "j" => ResolventEnergySpace.completedInclusion R hi hs hn

/-- The existing actual resolvent range vector in the true completed energy. -/
def vector (f : H) : F := (ResolventEnergySpace.resolventVector R hi hs hn f : F)

/-- The original Hilbert representative is exactly the actual resolvent. -/
theorem inclusion_vector (f : H) : j (vector R hi hs hn f) = R f :=
  ResolventEnergySpace.completedInclusion_coe R hi hs hn _

/-- True coercive completed energy of the original resolvent is contractive. -/
theorem norm_vector_le (f : H) : ‖vector R hi hs hn f‖ ≤ ‖f‖ := by
  let w := vector R hi hs hn f
  have h : ‖w‖^2 ≤ ‖f‖*‖w‖ := by
    calc
      _ = inner ℝ f (j w) := by
        rw [← real_inner_self_eq_norm_sq]
        exact ResolventEnergySpace.inner_resolventVector R hi hs hn f w
      _ ≤ ‖f‖*‖j w‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (ResolventEnergySpace.norm_completedInclusion_le R hi hs hn w) (norm_nonneg f)
  change ‖w‖ ≤ ‖f‖
  by_cases hw : w = 0
  · simpa only [hw,norm_zero] using norm_nonneg f
  · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp (by simpa only [pow_two,mul_comm] using h)
end BCCK.ResolventEnergyBound
