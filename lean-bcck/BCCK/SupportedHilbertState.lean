module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Genuine closed supported Hilbert states and restricted evolution

The actual range of an idempotent continuous operator is closed, so its subtype
is automatically a Hilbert space when the ambient space is complete. Restricting
an actual absorbed evolution to this SAME range preserves its values, CK,
contraction, strong continuity and selfadjointness. Its true zero-time projection
becomes identity on the range. This is a state-space construction, with no
Dirichlet energy-domain identification.
-/

@[expose] public section
open Set
open scoped Topology NNReal
noncomputable section
namespace BCCK.SupportedHilbertState
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (Q : H →L[ℝ] H) (hQ : IsIdempotentElem Q)

def state : ClosedSubmodule ℝ H where
  toSubmodule := Q.range
  isClosed' := ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ


theorem fixed (u : state Q hQ) : Q u = (u : H) := by
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact congrArg (fun F : H →L[ℝ] H ↦ F v) hQ

variable (E : ℝ≥0 → H →L[ℝ] H) (hleft : ∀ t, Q.comp (E t) = E t)

def operator (t : ℝ≥0) : state Q hQ →L[ℝ] state Q hQ :=
  (E t).restrict (p := (state Q hQ).toSubmodule) (q := (state Q hQ).toSubmodule)
    (fun u _ ↦ ⟨E t u, congrArg (fun F : H →L[ℝ] H ↦ F u) (hleft t)⟩)

theorem operator_coe (t : ℝ≥0) (u : state Q hQ) :
    (operator Q hQ E hleft t u : H) = E t u := rfl

theorem operator_zero (hzero : E 0 = Q) :
    operator Q hQ E hleft 0 = ContinuousLinearMap.id ℝ (state Q hQ) := by
  ext u
  change E 0 u = (u : H)
  rw [hzero]
  exact fixed Q hQ u

theorem operator_comp (hcomp : ∀ t s, (E t).comp (E s) = E (t+s)) (t s : ℝ≥0) :
    (operator Q hQ E hleft t).comp (operator Q hQ E hleft s) =
      operator Q hQ E hleft (t+s) := by
  ext u
  exact congrArg (fun F : H →L[ℝ] H ↦ F u) (hcomp t s)

theorem norm_operator_apply_le (hcon : ∀ t u, ‖E t u‖ ≤ ‖u‖)
    (t : ℝ≥0) (u : state Q hQ) : ‖operator Q hQ E hleft t u‖ ≤ ‖u‖ := hcon t u

theorem norm_operator_le (hcon : ∀ t u, ‖E t u‖ ≤ ‖u‖) (t : ℝ≥0) :
    ‖operator Q hQ E hleft t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using norm_operator_apply_le Q hQ E hleft hcon t u

theorem continuous_operator (hc : ∀ u, Continuous (fun t : ℝ≥0 ↦ E t u))
    (u : state Q hQ) : Continuous (fun t : ℝ≥0 ↦ operator Q hQ E hleft t u) :=
  (hc (u : H)).subtype_mk _

variable [CompleteSpace H]

theorem selfAdjoint_operator (hsym : ∀ t u v, inner ℝ (E t u) v = inner ℝ u (E t v))
    (t : ℝ≥0) : IsSelfAdjoint (operator Q hQ E hleft t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  exact hsym t u v

end BCCK.SupportedHilbertState
