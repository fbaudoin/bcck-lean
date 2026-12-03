module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A forward difference and second derivative control the first derivative -/

@[expose] public section
open Set
noncomputable section

namespace BCCK.ForwardDifferenceDerivativeBound

theorem bound (f : ℝ → ℝ) (t h M : ℝ) (hh : 0 < h)
    (hf : ∀ s ∈ Icc t (t+h), DifferentiableAt ℝ f s)
    (hf' : ∀ s ∈ Icc t (t+h), DifferentiableAt ℝ (deriv f) s)
    (hM : ∀ s ∈ Icc t (t+h), |deriv (deriv f) s| ≤ M) :
    |deriv f t| ≤ (|f (t+h)|+|f t|)/h + M*h := by
  have hth : t < t+h := lt_add_of_pos_right _ hh
  obtain ⟨s, hs, hsec⟩ := exists_deriv_eq_slope f hth
    (fun a ha ↦ (hf a ha).continuousAt.continuousWithinAt)
    (fun a ha ↦ (hf a (Ioo_subset_Icc_self ha)).differentiableWithinAt)
  have hst : s-t ≤ h := by linarith [hs.2]
  have hsub : Icc t s ⊆ Icc t (t+h) := fun _ hb ↦ ⟨hb.1,hb.2.trans hs.2.le⟩
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope (deriv f) hs.1
    (fun a ha ↦ (hf' a (hsub ha)).continuousAt.continuousWithinAt)
    (fun a ha ↦ (hf' a (hsub (Ioo_subset_Icc_self ha))).differentiableWithinAt)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u (hsub (Ioo_subset_Icc_self hu)))
  have hm' : |deriv f t-deriv f s| ≤ M*h := by
    rw [abs_sub_comm]
    have hb := hM u (hsub (Ioo_subset_Icc_self hu))
    rw [hu',abs_div,abs_of_pos (sub_pos.mpr hs.1)] at hb
    exact ((div_le_iff₀ (sub_pos.mpr hs.1)).mp hb).trans
      (mul_le_mul_of_nonneg_left hst hM0)
  have hsec' : |deriv f s| ≤ (|f (t+h)|+|f t|)/h := by
    rw [hsec,show t+h-t=h by ring,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right (abs_sub _ _) hh.le
  calc
    _ = |(deriv f t-deriv f s)+deriv f s| := by rw [sub_add_cancel]
    _ ≤ |deriv f t-deriv f s|+|deriv f s| := abs_add_le _ _
    _ ≤ (|f (t+h)|+|f t|)/h+M*h := by linarith

end BCCK.ForwardDifferenceDerivativeBound
