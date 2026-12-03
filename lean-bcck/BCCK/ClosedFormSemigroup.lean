module
public import BCCK.ClosedFormYosidaApproximants
public import BCCK.StrongContractionDerivative

/-! # The actual associated evolution of a dense closed nonnegative form -/

@[expose] public section
open Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.ClosedFormSemigroup
open ClosedFormYosidaApproximants ClosedFormYosidaResolvent

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖) (hd : DenseRange j)

/-- Resolvent approximants converge on the dense actual weak-generator domain. -/
def family : StrongContractionLimit.Approximation H where
  generator := approximant j
  commutes := approximant_commute j hj
  contractive n t ht := by
    have hJ : ‖small j (step n)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f ↦ by
        simpa only [one_mul] using small_norm_apply_le j hj (step n) (step_pos n) (step_le_one n) f)
    exact ContractiveOperatorExponential.scaled_shifted_norm_le_one
      (small j (step n)) hJ (step n)⁻¹ (inv_nonneg.mpr (step_pos n).le) t ht
  dense_core := by
    let A := ClosedFormResolvent.generator j hd
    apply (ClosedFormResolvent.generator_dense j hd).mono
    intro f hf
    let v : A.domain := ⟨f,hf⟩
    exact (approximant_tendsto j hj hd f (A v)
      ((ClosedFormResolvent.weak_graph j hd f (A v)).mp (A.mem_graph v))).cauchySeq

/-- The original ambient-space semigroup, constructed as a strong limit. -/
def operator (t : ℝ≥0) : H →L[ℝ] H := (family j hj hd).operator t

local notation "T" => operator j hj hd

theorem continuous_orbit (f : H) : Continuous (fun t : ℝ≥0 ↦ T t f) :=
  (family j hj hd).continuous_orbit f

theorem contraction (t : ℝ≥0) (f : H) : ‖T t f‖ ≤ ‖f‖ :=
  (family j hj hd).operator_norm_apply t f

theorem add (t s : ℝ≥0) : (T t).comp (T s) = T (t+s) :=
  (family j hj hd).operator_add t s

theorem zero : T 0 = ContinuousLinearMap.id ℝ H :=
  (family j hj hd).operator_zero

theorem right_derivative_of_weak (f a : H) (h : ClosedFormAssociation.WeakGraph j f a) :
    SemigroupGeneratorGraph.HasRightDerivative T f a :=
  (family j hj hd).right_derivative f a (approximant_tendsto j hj hd f a h)

/-- The constructed heat evolution has the shifted resolvent of the actual form. -/
theorem resolvent_eq :
    SymmetricSemigroupResolvent.operator T (continuous_orbit j hj hd) (contraction j hj hd) =
      ClosedFormResolvent.resolvent j := by
  ext f
  let u := ClosedFormResolvent.resolvent j f
  have hw : ClosedFormAssociation.WeakGraph j u (u-f) := by
    rw [ClosedFormAssociation.weakGraph_iff,sub_sub_cancel]
    rfl
  have h := right_derivative_of_weak j hj hd u (u-f) hw
  have hR := (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T
    (continuous_orbit j hj hd) (contraction j hj hd) (add j hj hd) (zero j hj hd) u (u-f)).mp h
  simpa only [sub_sub_cancel] using hR

/-- The full right-derivative graph is exactly the original weak form graph. -/
theorem associated (f a : H) :
    SemigroupGeneratorGraph.HasRightDerivative T f a ↔ ClosedFormAssociation.WeakGraph j f a := by
  rw [SemigroupGeneratorGraph.rightDerivative_iff_resolvent T
    (continuous_orbit j hj hd) (contraction j hj hd) (add j hj hd) (zero j hj hd),
    resolvent_eq, ClosedFormAssociation.weakGraph_iff]
  rfl

include hj in
theorem stage_selfAdjoint (n : ℕ) (t : ℝ≥0) :
    IsSelfAdjoint (ContractiveOperatorExponential.evolution (approximant j n) t) := by
  have hJ : IsSelfAdjoint (small j (step n)) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (small_symmetric j hj _ (step_pos n) (step_le_one n))
  have hA : IsSelfAdjoint (approximant j n) :=
    (IsSelfAdjoint.all ((step n)⁻¹)).smul (hJ.sub (IsSelfAdjoint.one _))
  have hscaled := (IsSelfAdjoint.all (t:ℝ)).smul hA
  unfold ContractiveOperatorExponential.evolution
  rw [isSelfAdjoint_iff,NormedSpace.star_exp,hscaled.star_eq]

/-- Selfadjointness of the genuine approximants passes to the strong limit. -/
theorem symmetric (t : ℝ≥0) (f g : H) : inner ℝ (T t f) g = inner ℝ f (T t g) := by
  let B := family j hj hd
  have hf := (B.tendsto_limit t f).inner (tendsto_const_nhds (x := g)) (𝕜 := ℝ)
  have hg := (tendsto_const_nhds (x := f)).inner (B.tendsto_limit t g) (𝕜 := ℝ)
  have he (n : ℕ) : inner ℝ (B.stages n t f) g = inner ℝ f (B.stages n t g) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (stage_selfAdjoint j hj n t)) f g
  change inner ℝ (B.limit t f) g = inner ℝ f (B.limit t g)
  exact tendsto_nhds_unique (by simpa only [he] using hf) hg

end BCCK.ClosedFormSemigroup
