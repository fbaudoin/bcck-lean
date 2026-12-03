module

public import BCCK.OriginalPartCaloricOrbit
public import BCCK.WeakCaloricMaximum

/-! # The killed-orbit comparison from the original weak caloric equation -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
noncomputable section

namespace BCCK.OriginalCaloricComparison
open LocalCaloricL2

variable {X V S : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ)
  (T : ℝ≥0 → S →L[ℝ] S) (J : S →L[ℝ] Lp ℝ 2 μ)
  (hc : ∀ f : S, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ S)
  (hpos : ∀ t f, 0 ≤ J f → 0 ≤ J (T t f))
  (U : Set X)

local notation "R" => restrictLE (Measure.restrict_le_self (μ := μ) (s := U))
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "test" => OriginalWeakCaloricFamily.tests μ j U
local notation "E" => ClosedFormAssociation.energy j

variable (hGraph : ∀ f a : S, SemigroupGeneratorGraph.HasRightDerivative T f a →
  ∃ v ∈ OriginalWeakCaloricFamily.tests μ j U, j v = J f ∧
    ∀ h ∈ OriginalWeakCaloricFamily.tests μ j U,
      ClosedFormAssociation.energy j v h = -inner ℝ
        (restrictLE (Measure.restrict_le_self (s := U)) (J a))
        (restrictLE (Measure.restrict_le_self (s := U)) (j h)))
  (hTest : ∀ v k : V, k ∈ OriginalWeakCaloricFamily.tests μ j U → 0 ≤ j k → j v ≤ j k →
    ∃ w ∈ OriginalWeakCaloricFamily.tests μ j U, j w = Lp.posPart (j v) ∧
      0 ≤ ClosedFormAssociation.energy j v w)

omit [MetricSpace X] in
private theorem local_posPart (f : Lp ℝ 2 μ) : R (Lp.posPart f) = Lp.posPart (R f) := by
  apply Lp.ext
  have hle : μ.restrict U ≤ μ := Measure.restrict_le_self
  filter_upwards [restrictLE_ae hle (Lp.posPart f),
    (Lp.coeFn_posPart f).filter_mono (ae_mono hle),restrictLE_ae hle f,
    Lp.coeFn_posPart (R f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃]

variable (u : ℝ → V) (b : ℝ → Lp ℝ 2 (μ.restrict U)) (I : Set ℝ)
  (hcal : ∀ t ∈ I, (∀ g : Lp ℝ 2 (μ.restrict U),
    HasDerivWithinAt (fun q ↦ inner ℝ
      (restrictLE (Measure.restrict_le_self (s := U)) (j (u q))) g) (inner ℝ (b t) g) I t) ∧
    ∀ g ∈ OriginalWeakCaloricFamily.tests μ j U, ClosedFormAssociation.energy j (u t) g =
      -inner ℝ (b t) (restrictLE (Measure.restrict_le_self (s := U)) (j g)))
  (hGlobal : ∀ t ∈ I, 0 ≤ j (u t))

include hcal hGlobal hc hadd hzero hpos hGraph hTest in
/-- The original weak equation controls the positive part of the killed
comparison by the exact initial difference in the restricted L² space. -/
theorem energy_le_initial (s t top : ℝ) (hs : s ∈ I) (hst : s < t) (htt : t < top)
    (hI : Ioo s top ⊆ I) (f a : S) (hder : SemigroupGeneratorGraph.HasRightDerivative T f a)
    (hf : 0 ≤ J f) :
    ‖Lp.posPart (R (J (P (t-s) f)) - R (j (u t)))‖^2 ≤
      ‖Lp.posPart (R (J f) - R (j (u s)))‖^2 := by
  obtain ⟨k,hk,hkEq⟩ := OriginalPartCaloricOrbit.core_curve μ j T J hc hadd U hGraph f a hder
    (Ioo s top) s (fun _ h ↦ h.1)
  let F := fun q ↦ R (J (P (q-s) f)) - R (j (u q))
  let A := fun q ↦ R (J (P (q-s) a)) - b q
  have hRep (q : ℝ) (hq : q ∈ Ioo s top) : F q = R (j (k q - u q)) := by
    change R (J (P (q-s) f)) - R (j (u q)) = _
    rw [map_sub,map_sub,(hk q hq).2]
  apply WeakCaloricMaximum.energy_le_initial F A s top (hst.trans htt) _ _
    (R (J f) - R (j (u s))) _ t ⟨hst,htt⟩
  · intro q hq g
    have h₁ := (hkEq q hq).1 g
    have h₂ := ((hcal q (hI hq)).1 g).mono hI
    have h₃ := h₁.sub h₂
    rw [← inner_sub_left] at h₃
    apply h₃.congr_of_mem _ hq
    intro z hz
    rw [hRep z hz,map_sub,map_sub,inner_sub_left,Pi.sub_apply]
  · intro q hq
    have hkpos : 0 ≤ j (k q) := by
      rw [(hk q hq).2]
      exact hpos (q-s).toNNReal f hf
    have hle : j (k q-u q) ≤ j (k q) := by
      rw [map_sub]
      exact sub_le_self _ (hGlobal q (hI hq))
    obtain ⟨w,hw,hwEq,hwE⟩ := hTest (k q-u q) (k q) (hk q hq).1 hkpos hle
    have ha : E (k q) w = -inner ℝ (R (J (P (q-s) a))) (R (j w)) := (hkEq q hq).2 w hw
    have hb : E (u q) w = -inner ℝ (b q) (R (j w)) := (hcal q (hI hq)).2 w hw
    have hEnergy : E (k q-u q) w = -(inner ℝ (A q) (R (j w))) := by
      unfold ClosedFormAssociation.energy at ha hb ⊢
      simp only [map_sub,inner_sub_left,A]
      linarith
    rw [hRep q hq,← local_posPart μ U,← hwEq,← neg_nonneg]
    rwa [hEnergy] at hwE
  · have hu := WeakCurveQuadraticChain.continuousWithinAt _ (b s) I s (hcal s hs).1
    have hu' : Tendsto (fun q ↦ R (j (u q))) (𝓝[Ioo s top] s) (𝓝 (R (j (u s)))) :=
      hu.mono hI
    have hp : Continuous (fun q ↦ R (J (P (q-s) f))) :=
      (R).continuous.comp (J.continuous.comp
        ((SourceSemigroupKernelSymmetry.continuous_extend T hc f).comp (continuous_id.sub continuous_const)))
    have hP := (hp.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo s top))
    simpa only [F,sub_self,SourceSemigroupKernelSymmetry.extend,Real.toNNReal_zero,hzero,
      ContinuousLinearMap.id_apply] using hP.sub hu'

include hcal hGlobal hc hcon hadd hzero hpos hGraph hTest in
/-- The genuine original killed heat action is below the original
nonnegative weak caloric function at every later time section. -/
theorem compare (s t top : ℝ) (hs : s ∈ I) (hst : s < t) (htt : t < top)
    (hI : Ioo s top ⊆ I) (f : S) (hf : 0 ≤ J f) (hfEq : R (J f) = R (j (u s))) :
    R (J (P (t-s) f)) ≤ R (j (u t)) := by
  obtain ⟨g,hg,hga⟩ := PositiveSemigroupCore.exists_nonneg_core T J hc hcon hadd hzero hpos f hf
  let F := fun f : S ↦ ‖Lp.posPart (R (J (P (t-s) f)) - R (j (u t)))‖^2
  let G := fun f : S ↦ ‖Lp.posPart (R (J f) - R (j (u s)))‖^2
  have hp : Continuous (Lp.posPart : Lp ℝ 2 (μ.restrict U) → Lp ℝ 2 (μ.restrict U)) :=
    Lp.lipschitzWith_pos_part.continuous_compLp (max_eq_right le_rfl)
  have hF : Continuous F :=
    (hp.comp (((R).continuous.comp (J.continuous.comp (P (t-s)).continuous)).sub continuous_const)).norm.pow 2
  have hG : Continuous G :=
    (hp.comp (((R).continuous.comp J.continuous).sub continuous_const)).norm.pow 2
  have he : F f ≤ G f := by
    apply le_of_tendsto_of_tendsto ((hF.tendsto f).comp hg) ((hG.tendsto f).comp hg)
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hposx,a,hax⟩ := hga x hx
    exact energy_le_initial μ j T J hc hadd hzero hpos U hGraph hTest u b I hcal hGlobal
      s t top hs hst htt hI (g x) a hax hposx
  have hG₀ : G f = 0 := by
    simp only [G,hfEq,sub_self]
    have h₀ : Lp.posPart (0 : Lp ℝ 2 (μ.restrict U)) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_posPart (0 : Lp ℝ 2 (μ.restrict U)),Lp.coeFn_zero ℝ 2 (μ.restrict U)]
        with x hx hy
      rw [hx,hy,Pi.zero_apply,max_self]
    rw [h₀,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hz : Lp.posPart (R (J (P (t-s) f)) - R (j (u t))) = 0 := by
    apply norm_eq_zero.mp
    rw [hG₀] at he
    change ‖Lp.posPart (R (J (P (t-s) f)) - R (j (u t)))‖^2 ≤ 0 at he
    nlinarith [norm_nonneg (Lp.posPart (R (J (P (t-s) f)) - R (j (u t))))]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_posPart (R (J (P (t-s) f)) - R (j (u t))),
    Lp.coeFn_zero ℝ 2 (μ.restrict U),Lp.coeFn_sub (R (J (P (t-s) f))) (R (j (u t)))]
    with x hx h0 hd
  rw [hz,h0,hd,Pi.zero_apply,Pi.sub_apply] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans hx.symm.le)

end BCCK.OriginalCaloricComparison
