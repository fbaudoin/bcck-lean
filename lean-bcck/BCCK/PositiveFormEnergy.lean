module

public import BCCK.SourceDirichletFormContract
public import PAM.L2Pairing

/-! # The energy sign of an original form vector against its positive part -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section

namespace BCCK.PositiveFormEnergy

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ)

/-- The two literal spatial sign parts pair to zero in the original L².
The original lattice norm inequality then gives the energy sign. -/
theorem energy_le (u v : V)
    (hv : (j v : X → ℝ) =ᵐ[μ] fun x ↦ max (j u x) 0)
    (hN : ‖v‖^2+‖u-v‖^2 ≤ ‖u‖^2) :
    ClosedFormAssociation.energy j v v ≤ ClosedFormAssociation.energy j u v := by
  have hL : inner ℝ (j u-j v) (j v) = 0 := by
    rw [PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [hv,Lp.coeFn_sub (j u) (j v)] with x hpos hsub
    rw [hsub,Pi.sub_apply,hpos,Pi.zero_apply]
    rcases le_total (j u x) 0 with h|h
    · rw [max_eq_right h,mul_zero]
    · rw [max_eq_left h,sub_self,zero_mul]
  have hN' : inner ℝ v v ≤ inner ℝ u v := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_comm v u] at hN
    linarith [real_inner_comm u v]
  have hJ : inner ℝ (j u) (j v) = inner ℝ (j v) (j v) :=
    sub_eq_zero.mp (by simpa only [inner_sub_left] using hL)
  unfold ClosedFormAssociation.energy
  rw [hJ]
  exact sub_le_sub_right hN' _

end BCCK.PositiveFormEnergy
