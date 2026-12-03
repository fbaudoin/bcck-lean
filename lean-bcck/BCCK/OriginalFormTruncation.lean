module
public import BCCK.OriginalFormInteriorCutoff

/-! # Actual strong original-form convergence of positive truncations

The zero-preserving scalar normal contractions min(max(a,0),n+1) construct
actual original energy vectors. Their exact original spatial representatives
converge in L² by dominated squared-error integration, with no finite-volume
assumption. Genuine form-norm contraction and the proved inverse norm lower
semicontinuity then give true form-norm convergence at nonnegative targets.

No generator-domain stability, form-norm convergence or target compact-core
membership is supplied as a premise. Compact support and sign removal are
separate consequences to be composed next.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormTruncation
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


def scalar (n : ℕ) (a : ℝ) : ℝ := min (max a 0) ((n : ℝ)+1)

theorem scalar_lipschitz (n : ℕ) : LipschitzWith 1 (scalar n) :=
  (LipschitzWith.id.max_const 0).min_const _

theorem scalar_zero (n : ℕ) : scalar n 0 = 0 := by
  simp only [scalar,max_self]
  exact min_eq_left (by positivity)

theorem scalar_nonneg (n : ℕ) (a : ℝ) : 0 ≤ scalar n a :=
  le_min (le_max_right _ _) (by positivity)

theorem scalar_le (n : ℕ) (a : ℝ) : scalar n a ≤ (n : ℝ)+1 := min_le_right _ _

theorem scalar_le_self (n : ℕ) (a : ℝ) (ha : 0 ≤ a) : scalar n a ≤ a := by
  simp only [scalar,max_eq_left ha]
  exact min_le_left _ _

theorem scalar_eventually (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, scalar n a = a := by
  obtain ⟨N,hN⟩ := exists_nat_ge a
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : a ≤ (n : ℝ)+1 := by exact hN.trans (by exact_mod_cast (by omega : N ≤ n+1))
  simp only [scalar,max_eq_left ha,min_eq_left hle]

def truncate (n : ℕ) (u : F) : F :=
  OriginalFormNormalContraction.contract μ p hp hn hmass hsym r C hu s
    (scalar n) (scalar_lipschitz n) (scalar_zero n) u
local notation "tr" => truncate μ p hp hn hmass hsym r C hu s

theorem truncate_ae (n : ℕ) (u : F) :
    (j (tr n u) : X → ℝ) =ᵐ[μ] fun x ↦ scalar n (j u x) := by
  rw [truncate,OriginalFormNormalContraction.inclusion_contract]
  exact DominatedKernelNormalContraction.normalMap_ae μ _ (scalar_lipschitz n) (scalar_zero n) _

theorem norm_truncate_le (n : ℕ) (u : F) : ‖tr n u‖ ≤ ‖u‖ :=
  OriginalFormNormalContraction.norm_contract_le μ p hp hn hmass hsym r C hu s
    (scalar n) (scalar_lipschitz n) (scalar_zero n) u

theorem norm_sq_error (n : ℕ) (u : F) :
    ‖j (tr n u)-j u‖^2 = ∫ x, (scalar n (j u x)-j u x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [truncate_ae μ p hp hn hmass hsym r C hu s n u,
    Lp.coeFn_sub (j (tr n u)) (j u)] with x hx hs
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hs]
  simp only [Pi.sub_apply,hx]

theorem inclusion_tendsto (u : F) (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) :
    Tendsto (fun n ↦ j (tr n u)) atTop (𝓝 (j u)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦ (scalar n (j u x)-j u x)^2) μ :=
    (((scalar_lipschitz n).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (j u))).sub (Lp.aestronglyMeasurable (j u))).pow 2
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖(scalar n (j u x)-j u x)^2‖ ≤ (j u x)^2 := by
    filter_upwards [hpos] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 := scalar_nonneg n (j u x)
    have h1 := scalar_le_self n (j u x) hx
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 2*(j u x)-scalar n (j u x))]
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (scalar n (j u x)-j u x)^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpos] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [scalar_eventually (j u x) hx] with n hn
    simp only [hn,sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hsq : Tendsto (fun n ↦ ‖j (tr n u)-j u‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_sq_error,integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x ↦ (j u x)^2) hm
        (Lp.memLp (j u)).integrable_sq hb hl
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using hs

theorem strong_tendsto (u : F) (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) :
    Tendsto (fun n ↦ tr n u) atTop (𝓝 u) := by
  have hl := inclusion_tendsto μ p hp hn hmass hsym r C hu s u hpos
  have hd := OriginalFormLattice.denseRange_inclusion μ p hp hn hmass hsym r C hu s
  have hi := OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  have hn := HilbertImageConvergence.norm_tendsto j hd hi (fun n ↦ tr n u) u hl
    (fun b hb ↦ Eventually.of_forall (fun n ↦
      (norm_truncate_le μ p hp hn hmass hsym r C hu s n u).trans_lt hb))
  exact HilbertImageConvergence.strong_of_norm_tendsto j hd hi _ u hl hn

end BCCK.OriginalFormTruncation
