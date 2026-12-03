module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Actual selfadjoint partial operator on an injective symmetric resolvent range

The inverse on the ACTUAL range defines A(u)=u−R⁻¹u without a boundedness claim.
Its graph is precisely R(f−a)=f and is closed. Injectivity and symmetry give a
dense range. Testing the genuine Mathlib partial adjoint on every Rv forces
its entire domain back into that same range; both partial-operator inclusions
therefore prove actual IsSelfAdjoint. No supplied adjoint-domain equality or
semigroup-generator identification is used.
-/

@[expose] public section
open Set
open scoped InnerProductSpace Topology
noncomputable section
namespace BCCK.SymmetricResolventOperator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (R : H →L[ℝ] H) (hR : Function.Injective R)
  (hsym : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))

def domain : Submodule ℝ H := R.range

def rangeEquiv : H ≃ₗ[ℝ] domain R := LinearEquiv.ofInjective R.toLinearMap hR

def preimage : domain R →ₗ[ℝ] H := (rangeEquiv R hR).symm.toLinearMap

theorem resolvent_preimage (u : domain R) : R (preimage R hR u) = (u : H) :=
  LinearEquiv.ofInjective_symm_apply R.toLinearMap u

theorem preimage_resolvent (f : H) : preimage R hR ⟨R f, ⟨f,rfl⟩⟩ = f :=
  (rangeEquiv R hR).symm_apply_apply f

def operator : H →ₗ.[ℝ] H where
  domain := domain R
  toFun := (domain R).subtype - preimage R hR

theorem operator_apply (u : domain R) : operator R hR u = (u : H) - preimage R hR u := rfl

theorem operator_resolvent (f : H) : operator R hR (⟨R f, ⟨f,rfl⟩⟩ : domain R) = R f - f := by
  rw [operator_apply, preimage_resolvent]

theorem mem_graph_iff (q : H × H) : q ∈ (operator R hR).graph ↔ R (q.1-q.2) = q.1 := by
  constructor
  · intro hq
    obtain ⟨u,hux,huv⟩ := (LinearPMap.mem_graph_iff _).mp hq
    rw [←hux,←huv]
    change R ((u : H) - ((u : H)-preimage R hR u)) = (u : H)
    rw [sub_sub_cancel]
    exact resolvent_preimage R hR u
  · intro hq
    let u : domain R := ⟨q.1,⟨q.1-q.2,hq⟩⟩
    apply (LinearPMap.mem_graph_iff _).mpr
    refine ⟨u,rfl,?_⟩
    have he : preimage R hR u = q.1-q.2 := by
      apply hR
      rw [resolvent_preimage]
      exact hq.symm
    rw [operator_apply,he]
    exact sub_sub_cancel _ _

theorem isClosed_operator : (operator R hR).IsClosed := by
  have he : ((operator R hR).graph : Set (H × H)) = {q | R (q.1-q.2) = q.1} := by
    ext q
    exact mem_graph_iff R hR q
  unfold LinearPMap.IsClosed
  rw [he]
  exact isClosed_eq (R.continuous.comp (continuous_fst.sub continuous_snd)) continuous_fst

variable [CompleteSpace H]

include hR hsym in
theorem dense_domain : Dense (domain R : Set H) := by
  have ho : R.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have hz := hf (R (R f)) ⟨R f,rfl⟩
    rw [hsym, real_inner_self_eq_norm_sq] at hz
    have hr0 : R f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    apply hR
    simpa only [map_zero] using hr0
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr ho)

include hsym in
omit [CompleteSpace H] in
theorem inner_operator (u v : domain R) :
    inner ℝ (operator R hR u) (v : H) = inner ℝ (u : H) (operator R hR v) := by
  rw [operator_apply,operator_apply,inner_sub_left,inner_sub_right]
  congr 1
  have he := hsym (preimage R hR u) (preimage R hR v)
  rw [resolvent_preimage,resolvent_preimage] at he
  exact he.symm

include hsym in
omit [CompleteSpace H] in
theorem resolvent_eq_of_pairing (f g : H)
    (hfg : ∀ u : domain R, inner ℝ (operator R hR u) f = inner ℝ (u : H) g) : R (f-g) = f := by
  have he : R f - f = R g := by
    apply ext_inner_left ℝ
    intro x
    have hx := hfg ⟨R x,⟨x,rfl⟩⟩
    rw [operator_resolvent,inner_sub_left,hsym,hsym] at hx
    rw [inner_sub_right]
    exact hx
  rw [map_sub,←he,sub_sub_cancel]

include hsym in
theorem adjoint_le_operator : (operator R hR).adjoint ≤ operator R hR := by
  have hd := dense_domain R hR hsym
  have hformal := (LinearPMap.adjoint_isFormalAdjoint (T := operator R hR) hd).symm
  constructor
  · intro f hf
    let u : (operator R hR).adjoint.domain := ⟨f,hf⟩
    exact ⟨f-(operator R hR).adjoint u,
      resolvent_eq_of_pairing R hR hsym f ((operator R hR).adjoint u) (fun v ↦ hformal v u)⟩
  · intro u v huv
    have he := resolvent_eq_of_pairing R hR hsym (u : H) ((operator R hR).adjoint u)
      (fun w ↦ hformal w u)
    have hp : preimage R hR v = (u : H) - (operator R hR).adjoint u := by
      apply hR
      exact (resolvent_preimage R hR v).trans (huv.symm.trans he.symm)
    change _ = (v : H) - preimage R hR v
    rw [hp,←huv,sub_sub_cancel]

include hsym in
theorem isSelfAdjoint_operator : IsSelfAdjoint (operator R hR) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm (adjoint_le_operator R hR hsym)
  exact LinearPMap.IsFormalAdjoint.le_adjoint (dense_domain R hR hsym) (inner_operator R hR hsym)

end BCCK.SymmetricResolventOperator
