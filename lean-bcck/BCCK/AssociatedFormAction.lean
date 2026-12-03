module
public import BCCK.AssociatedFormContinuity

/-! # The actual associated evolution acts strongly continuously on form vectors -/

@[expose] public section
open Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.AssociatedFormAction
open AssociatedFormContraction

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : Function.Injective j)
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

local notation "B" => action j hj T hc hcon hsym hadd hzero hassoc

theorem action_sub (t : ℝ≥0) (u v : V) : B t (u-v) = B t u-B t v := by
  apply hj
  simp only [ambient_action,map_sub]

theorem action_comp (t s : ℝ≥0) (u : V) : B t (B s u) = B (t+s) u := by
  apply hj
  rw [ambient_action,ambient_action,ambient_action]
  exact DFunLike.congr_fun (hadd t s) (j u)

theorem distance_le_of_le (s t : ℝ≥0) (hst : s ≤ t) (u : V) :
    dist (B t u) (B s u) ≤ dist (B (t-s) u) u := by
  rw [dist_eq_norm,dist_eq_norm]
  have hx : B t u - B s u = B s (B (t-s) u - u) := by
    rw [action_sub,action_comp,add_tsub_cancel_of_le hst]
  rw [hx]
  exact norm_action j hj T hc hcon hsym hadd hzero hassoc s _

/-- Strong continuity at every nonnegative time in the unshifted form's Hilbert norm. -/
theorem continuous_orbit (u : V) : Continuous (fun t : ℝ≥0 ↦ B t u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have h0 : ContinuousAt (fun t : ℝ≥0 ↦ B t u) 0 := by
    rw [ContinuousAt,AssociatedFormContinuity.zero]
    exact AssociatedFormContinuity.strong_at_zero j hj T hc hcon hsym hadd hzero hassoc u
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp h0 ε hε
  refine ⟨δ,hδ,fun t ht ↦ ?_⟩
  have hd (r : ℝ≥0) (hr : (r:ℝ) = dist t s) : dist (B r u) u < ε := by
    have hh : dist r (0:ℝ≥0) < δ := by
      change dist (r:ℝ) (0:ℝ) < δ
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ (r:ℝ) from r.property),hr]
      exact ht
    have h := hs hh
    rwa [AssociatedFormContinuity.zero] at h
  rcases le_total s t with hst | hts
  · have he : ((t-s : ℝ≥0):ℝ) = dist t s := by
      change ((t-s : ℝ≥0):ℝ) = dist (t:ℝ) (s:ℝ)
      rw [NNReal.coe_sub hst,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ (t:ℝ) from hst))]
    exact (distance_le_of_le j hj T hc hcon hsym hadd hzero hassoc s t hst u).trans_lt (hd _ he)
  · have he : ((s-t : ℝ≥0):ℝ) = dist t s := by
      change ((s-t : ℝ≥0):ℝ) = dist (t:ℝ) (s:ℝ)
      rw [dist_comm,NNReal.coe_sub hts,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ (s:ℝ) from hts))]
    rw [dist_comm]
    exact (distance_le_of_le j hj T hc hcon hsym hadd hzero hassoc t s hts u).trans_lt (hd _ he)

end BCCK.AssociatedFormAction
