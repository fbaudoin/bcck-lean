module
public import BCCK.OriginalFormInteriorLattice
public import Mathlib.Topology.UrysohnsLemma

/-! # Actual compact-interior cutoff vectors from both regularity halves

A genuine uniform continuous compact form-core approximant to an interior
Urysohn profile gives an actual original form vector dominating any fixed
nonnegative bound on the inner compact set. A positive threshold creates a
compact level set strictly inside the open ball, preserving the boundary gap.
The actual normal contraction constructs its original form membership.

Combined with true form-norm continuous-core density and lattice localization,
this proves that bounded nonnegative original form vectors supported on a
compact subset of the OPEN ball lie in its actual compact-core closure.
Uniform and form-norm regularity are explicit hypotheses; neither target
membership nor canonical killed-domain equality is assumed or concluded.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormInteriorCutoff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "mn" => OriginalFormLattice.minimum μ p hp hn hmass hsym r C hu s
local notation "mx" => OriginalFormLattice.maximum μ p hp hn hmass hsym r C hu s

def threshold (a : ℝ) : ℝ := max (a-1/2) 0

theorem threshold_lipschitz : LipschitzWith 1 threshold := by
  have h : LipschitzWith 1 (fun a : ℝ ↦ a-1/2) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have he : (a-1/2)-(b-1/2) = a-b := by ring
    simp only [Real.dist_eq,he,NNReal.coe_one,one_mul,le_refl]
  exact h.max_const 0

theorem threshold_zero : threshold 0 = 0 := by norm_num [threshold]

/-- A genuine uniform core approximation constructs an actual compact interior majorant. -/
theorem cutoff_of_uniform_approximation (z : X) (R : ℝ) (K : Set X) (M : ℝ) (hM : 0 ≤ M)
    (w : F) (f ψ : X → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hrep : (j w : X → ℝ) =ᵐ[μ] f)
    (hψK : ∀ x ∈ K, ψ x = 1) (hψU : ∀ x, x ∉ Metric.ball z R → ψ x = 0)
    (happrox : ∀ x, |f x-ψ x| ≤ 1/4) :
    ∃ (v : F) (g : X → ℝ),
      OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R v ∧
      Continuous g ∧ (j v : X → ℝ) =ᵐ[μ] g ∧ (∀ x, 0 ≤ g x) ∧ ∀ x ∈ K, M ≤ g x := by
  let q := OriginalFormNormalContraction.contract μ p hp hn hmass hsym r C hu s
    threshold threshold_lipschitz threshold_zero w
  let v : F := (4*M) • q
  let g : X → ℝ := fun x ↦ (4*M)*threshold (f x)
  let A : Set X := {x | 1/2 ≤ f x}
  have hAc : IsClosed A := isClosed_le continuous_const hf
  have hAs : A ⊆ tsupport f := by
    intro x hx
    apply subset_tsupport
    change f x ≠ 0
    change 1/2 ≤ f x at hx
    intro hz
    linarith
  have hcompact : IsCompact A := hfc.isCompact.of_isClosed_subset hAc hAs
  have hAU : A ⊆ Metric.ball z R := by
    intro x hx
    by_contra hxu
    have ha := (abs_le.mp (happrox x)).2
    rw [hψU x hxu,sub_zero] at ha
    change 1/2 ≤ f x at hx
    linarith
  have hq : (j q : X → ℝ) =ᵐ[μ] fun x ↦ threshold (f x) := by
    rw [show j q = DominatedKernelNormalContraction.normalMap μ threshold
      threshold_lipschitz threshold_zero (j w) from
      OriginalFormNormalContraction.inclusion_contract μ p hp hn hmass hsym r C hu s
        threshold threshold_lipschitz threshold_zero w]
    filter_upwards [DominatedKernelNormalContraction.normalMap_ae μ threshold
      threshold_lipschitz threshold_zero (j w),hrep] with x hx he
    exact hx.trans (congrArg threshold he)
  have hv : (j v : X → ℝ) =ᵐ[μ] g := by
    dsimp only [v]
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (4*M) (j q),hq] with x hx he
    simpa only [Pi.smul_apply,smul_eq_mul,he,g] using hx
  have hg : Continuous g := continuous_const.mul
    (threshold_lipschitz.continuous.comp hf)
  have hgLp : MemLp g 2 μ := (Lp.memLp (j v)).ae_eq hv
  refine ⟨v,g,⟨A,hcompact,hAU,g,hg,hgLp,?_,?_⟩,hg,hv,?_,?_⟩
  · intro x hx
    have ha : f x < 1/2 := lt_of_not_ge hx
    simp only [g,threshold,max_eq_right (by linarith : f x-1/2 ≤ 0),mul_zero]
  · apply Lp.ext
    exact hv.trans hgLp.coeFn_toLp.symm
  · intro x
    exact mul_nonneg (by positivity) (le_max_right _ _)
  · intro x hx
    have ha := (abs_le.mp (happrox x)).1
    rw [hψK x hx] at ha
    have hlow : (1/4 : ℝ) ≤ threshold (f x) :=
      le_trans (by linarith) (le_max_left _ _)
    calc
      M = (4*M)*(1/4 : ℝ) := by ring
      _ ≤ (4*M)*threshold (f x) := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Both honest regularity halves localize bounded nonnegative compact-interior targets. -/
theorem bounded_compact_support_mem_closure [LocallyCompactSpace X]
    (z : X) (R : ℝ) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ Metric.ball z R)
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (u : F) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ j u x ∧ j u x ≤ M)
    (hsupp : ∀ᵐ x ∂μ, x ∉ K → j u x = 0) :
    u ∈ (OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R).topologicalClosure := by
  obtain ⟨ψ,hψK,hψU,hψc,_⟩ := exists_continuous_one_zero_of_isCompact hK
    Metric.isOpen_ball.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  obtain ⟨w,f,hf,hfc,hrep,happ⟩ := hUniform ψ ψ.continuous hψc (1/4) (by norm_num)
  obtain ⟨v,g,hv,hg,hvg,hgp,hgK⟩ := cutoff_of_uniform_approximation
    μ p hp hn hmass hsym r C hu s z R K M hM w f ψ hf hfc hrep
    (fun x hx ↦ hψK hx) (fun x hx ↦ hψU hx) happ
  apply OriginalFormInteriorLattice.closure_of_dominated μ p hp hn hmass hsym r C hu s
    z R u v hD hv (hbound.mono (fun _ h ↦ h.1))
  filter_upwards [hbound,hsupp,hvg] with x hb hs hv
  rw [hv]
  by_cases hx : x ∈ K
  · exact hb.2.trans (hgK x hx)
  · rw [hs hx]
    exact hgp x

end BCCK.OriginalFormInteriorCutoff
