module
public import BCCK.SemigroupGeneratorSymmetry

/-! Exact heat intertwining follows from scaling of the actual unbounded generator.
No kernel scaling or bounded generator is an input. -/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BCCK.SemigroupGeneratorDilation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : ℝ → H →L[ℝ] H)
  (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s+t))
  (A : H →ₗ.[ℝ] H)
  (hgen : ∀ f a : H, HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔
    (f,a) ∈ A.graph)
  (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))
  (hz : P 0 = ContinuousLinearMap.id ℝ H)
  (hs : ∀ u v : A.domain, inner ℝ (A u) (v : H) = inner ℝ (u : H) (A v))
  (hd : Dense (A.domain : Set H))
  (U : H →L[ℝ] H) (c : ℝ) (hcoef : 0 < c)
  (hscale : ∀ u : A.domain, ∃ v : A.domain,
    (v : H) = U u ∧ A v = c • U (A u))

include hadd hgen hc hz hs hcoef hscale in
/-- Differentiate actual orbits on the genuine generator domain, not point evaluations. -/
theorem pairing_domain (f g : A.domain) (T : ℝ) (hT : 0 ≤ T) :
    inner ℝ (P T (g : H)) (U f) = inner ℝ (g : H) (U (P (c*T) f)) := by
  have hcont : Continuous (fun s : ℝ ↦
      inner ℝ (P s (g : H)) (U (P (c*(T-s)) f))) :=
    (hc g).inner (U.continuous.comp ((hc f).comp
      (continuous_const.mul (continuous_const.sub continuous_id))))
  have hder : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun r : ℝ ↦
        inner ℝ (P r (g : H)) (U (P (c*(T-r)) f))) 0 (Ici s) s := by
    intro s hst
    have hg := SemigroupGeneratorDerivative.hasDerivWithinAt_time P hadd
      (SemigroupGeneratorSymmetry.hasDerivWithinAt_zero P A hgen g) s hst.1
    have hf : HasDerivAt (fun r : ℝ ↦ P (c*(T-r)) (f : H))
        ((-c) • P (c*(T-s)) (A f)) s := by
      have hh := (SemigroupGeneratorDerivative.hasDerivAt_time P hadd hc
        (SemigroupGeneratorSymmetry.hasDerivWithinAt_zero P A hgen f)
        (c*(T-s)) (mul_pos hcoef (sub_pos.mpr hst.2))).scomp s
          (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul c)
      simpa only [Function.comp_def,Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hh
    have hUf := U.hasFDerivAt.comp_hasDerivAt s hf
    obtain ⟨v,hv,hAv⟩ := SemigroupGeneratorSymmetry.evolution_generator P hadd A hgen g s hst.1
    obtain ⟨w,hw,hAw⟩ := SemigroupGeneratorSymmetry.evolution_generator P hadd A hgen f
      (c*(T-s)) (mul_nonneg hcoef.le (sub_nonneg.mpr hst.2.le))
    obtain ⟨z,hz',hAz⟩ := hscale w
    have he : inner ℝ (P s (A g)) (U (P (c*(T-s)) f)) =
        c * inner ℝ (P s (g : H)) (U (P (c*(T-s)) (A f))) := by
      simpa only [hv,hw,hAv,hAw,hz',hAz,real_inner_smul_right] using hs v z
    have hh := hg.inner ℝ hUf.hasDerivWithinAt
    simpa only [Function.comp_apply,map_smul,real_inner_smul_right,he,neg_mul,neg_add_cancel] using hh
  have he := constant_of_has_deriv_right_zero hcont.continuousOn hder T ⟨hT,le_rfl⟩
  simpa only [sub_self,mul_zero,sub_zero,hz,ContinuousLinearMap.id_apply] using he

include hadd hgen hc hz hs hd hcoef hscale in
/-- Domain scaling and density derive the actual entire heat-operator intertwining. -/
theorem intertwining (t : ℝ) (ht : 0 ≤ t) :
    (P t).comp U = U.comp (P (c*t)) := by
  have hcore (f : A.domain) : P t (U f) = U (P (c*t) f) := by
    apply ext_inner_left ℝ
    have hclosed : IsClosed {g : H |
        inner ℝ g (P t (U f)) = inner ℝ g (U (P (c*t) f))} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (A.domain : Set H) ⊆ {g : H |
        inner ℝ g (P t (U f)) = inner ℝ g (U (P (c*t) f))} := by
      intro g hg
      change inner ℝ g (P t (U f)) = inner ℝ g (U (P (c*t) f))
      rw [← SemigroupGeneratorSymmetry.pairing P hadd A hgen hc hz hs hd t ht g (U f)]
      exact pairing_domain P hadd A hgen hc hz hs U c hcoef hscale f ⟨g,hg⟩ t ht
    have hh := closure_minimal hsub hclosed
    rw [hd.closure_eq] at hh
    exact fun g ↦ hh (mem_univ g)
  ext f
  have hclosed : IsClosed {f : H | P t (U f) = U (P (c*t) f)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : (A.domain : Set H) ⊆ {f : H | P t (U f) = U (P (c*t) f)} :=
    fun f hf ↦ hcore ⟨f,hf⟩
  have hh := closure_minimal hsub hclosed
  rw [hd.closure_eq] at hh
  exact hh (mem_univ f)
end BCCK.SemigroupGeneratorDilation
