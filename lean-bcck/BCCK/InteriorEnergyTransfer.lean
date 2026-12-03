module
public import BCCK.OriginalHeatContraction
public import BCCK.InteriorEnergyLimit
public import BCCK.SourceBallKilledEnergyLimit
public import BCCK.SemigroupLocalEnergy
public import BCCK.AhlforsMeasure
/-! # Exact original-to-killed completed energy equality on genuine interior cores

The original full energy is the actual completion built from the GIVEN source
heat semigroup. Its contraction and symmetry are derived from the same kernel.
The true interior quotient limit transfers both domain membership and exact
energy in BOTH directions. Compact source support derives the collar gap, and
source volume growth derives every needed L¹ bound from L². This is an honest
interior energy comparison; no identification with a separately supplied
regular Dirichlet form or its canonical capacity part is assumed or concluded.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.InteriorEnergyTransfer
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
/-- Actual original transition laws supply the literal positive-time row mass. -/
theorem row_mass_positive : ∀ t > 0, ∀ x, ∫ v, p t x v ∂μ = 1 := by
  intro t ht x
  have h := SourceBallKilledL2.row_mass μ p P B hlaw t.toNNReal (Real.toNNReal_pos.mpr ht) x
  simpa only [Real.coe_toNNReal t ht.le] using h

local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "mass" => row_mass_positive μ p P B hlaw
local notation "hu" => SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn mass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn mass hsym r C hu s
local notation "F" => SemigroupClosedEnergy.Space s.operator s.continuous con sym s.comp s.zero
local notation "j" => SemigroupClosedEnergy.inclusion s.operator s.continuous con sym s.comp s.zero
local notation "E" => SemigroupClosedEnergy.energy s.operator s.continuous con sym s.comp s.zero
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ct" => SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kc" => SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ks" => SourceBallKilledState.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ka" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kz" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "KF" => fun z R ↦ SemigroupClosedEnergy.Space (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "kj" => fun z R ↦ SemigroupClosedEnergy.inclusion (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "KE" => fun z R ↦ SemigroupClosedEnergy.energy (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)

/-- Actual full energy membership transfers to actual killed energy with exact equality. -/
theorem exists_killed_of_original (z : X) (R δ : ℝ) (hδ : 0 < δ)
    (A : Set X) (hA : MeasurableSet A) (hgap : ∀ v ∈ A, δ ≤ R-dist v z)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) (u : F) (hrep : j u = hf.toLp f) :
    ∃ v : KF z R, kj z R v = InteriorEnergyLimit.collarClass μ z R δ hδ A hgap f hf hz ∧
      KE z R v v = E u u := by
  have hl := SemigroupEnergyLimit.tendsto_finiteEnergy s.operator s.continuous
    con sym s.comp s.zero u
  rw [hrep] at hl
  apply SemigroupLocalEnergy.exists_of_difference_limit (T z R) (ct z R) (kc z R)
    (ks z R) (ka z R) (kz z R) _ _ _ hl
  exact InteriorEnergyLimit.finiteEnergy_difference_tendsto_zero μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s z R δ hδ A hA hgap f hi hf hz

/-- The reverse interior transfer also preserves the exact actual energy. -/
theorem exists_original_of_killed (z : X) (R δ : ℝ) (hδ : 0 < δ)
    (A : Set X) (hA : MeasurableSet A) (hgap : ∀ v ∈ A, δ ≤ R-dist v z)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) (v : KF z R)
    (hrep : kj z R v = InteriorEnergyLimit.collarClass μ z R δ hδ A hgap f hf hz) :
    ∃ u : F, j u = hf.toLp f ∧ E u u = KE z R v v := by
  have hl := SemigroupEnergyLimit.tendsto_finiteEnergy (T z R) (ct z R) (kc z R)
    (ks z R) (ka z R) (kz z R) v
  rw [hrep] at hl
  apply SemigroupLocalEnergy.exists_of_difference_limit s.operator s.continuous con sym
    s.comp s.zero _ _ _ hl
  have hd := InteriorEnergyLimit.finiteEnergy_difference_tendsto_zero μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s z R δ hδ A hA hgap f hi hf hz
  simpa only [neg_sub,neg_zero] using hd.neg

/-- Exact original-to-killed core inclusion on genuine compact interior support. -/
theorem compact_exists_killed (z : X) (R : ℝ) (A : Set X)
    (hA : IsCompact A) (hsub : A ⊆ Metric.ball z R)
    (f : X → ℝ) (hi : Integrable f μ) (hf : MemLp f 2 μ)
    (hz : ∀ v, v ∉ A → f v = 0) (u : F) (hrep : j u = hf.toLp f) :
    ∃ v : KF z R, ((kj z R v : SourceBallKilledState.space μ z R) : Lp ℝ 2 μ) = hf.toLp f ∧
      KE z R v v = E u u := by
  obtain ⟨δ,hδ,hgap⟩ := InteriorCollarProfile.exists_gap hA z R hsub
  obtain ⟨v,hv,he⟩ := exists_killed_of_original μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym s z R δ hδ A hA.measurableSet hgap f hi hf hz u hrep
  exact ⟨v,by rw [hv]; rfl,he⟩

/-- Source volume growth derives L¹ integrability of every genuinely compact-supported L² core. -/
theorem compact_exists_killed_ahlfors (dh CV : ℝ)
    (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
    (z : X) (R : ℝ) (A : Set X) (hA : IsCompact A) (hsub : A ⊆ Metric.ball z R)
    (f : X → ℝ) (hf : MemLp f 2 μ) (hz : ∀ v, v ∉ A → f v = 0)
    (u : F) (hrep : j u = hf.toLp f) :
    ∃ v : KF z R, ((kj z R v : SourceBallKilledState.space μ z R) : Lp ℝ 2 μ) = hf.toLp f ∧
      KE z R v v = E u u := by
  have hsub' : A ⊆ Metric.ball z (max R 1) :=
    hsub.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hfin : μ A ≠ ∞ := ne_of_lt ((measure_mono hsub').trans_lt
    (AhlforsMeasure.measure_ball_lt_top (μ := μ) dh CV hvol z (max R 1)
      (zero_lt_one.trans_le (le_max_right _ _))))
  have hiA : IntegrableOn f A μ :=
    (integrableOn_Lp_of_measure_ne_top (hf.toLp f) (by norm_num) hfin).congr
      (ae_restrict_of_ae hf.coeFn_toLp)
  have hi := hiA.integrable_of_forall_notMem_eq_zero hz
  exact compact_exists_killed μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s z R A hA hsub f hi hf hz u hrep
end BCCK.InteriorEnergyTransfer
