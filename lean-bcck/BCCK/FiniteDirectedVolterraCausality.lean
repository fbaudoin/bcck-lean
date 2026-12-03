module

public import BCCK.FiniteDirectedVolterraPath
public import BCCK.GivenVolterraFieldRestriction
public import BCCK.GivenVolterraIntervalBounds

/-! # Causal timed updates for a finite family of original predictable classes -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraCausality

variable {H Ω V : Type*} [Fintype V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (A : V → V → ℝ) (sig : V → ℝ) (dir : V → H) (hdir : ∀ i, ‖dir i‖ = 1)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "P₁" => PAM.PredictableRestriction.horizon D.filtration P
local notation "Q₁" => PAM.PredictableRestriction.interval D.filtration P
local notation "window" t => Ioc (0:ℝ≥0) t ×ˢ (univ : Set Ω)
local notation "J" => GivenTimeVolterraLinear.operator D
local notation "I" => GivenItoVolterraLinear.operator D basis
local notation "R" => FiniteVolterraAffine.row A
local notation "Emb" i => GivenPredictableDirection.embed D (dir i) (hdir i)
local notation "inp" => FiniteDirectedVolterraPath.input D sig dir hdir
abbrev Full := V → Scalar

def stochastic (T : ℝ≥0) (i : V) : Scalar →L[ℝ] Scalar :=
  (I T).comp ((sig i) • (Emb i).toContinuousLinearMap)

omit [Fintype V] in
theorem stochastic_apply (T : ℝ≥0) (i : V) (u : Full (V := V) D) :
    stochastic D basis sig dir hdir T i (u i) = I T (inp u i) := rfl

def horizon (T : ℝ≥0) : Full (V := V) D →L[ℝ] Full (V := V) D :=
  ContinuousLinearMap.pi (fun i ↦ (P₁ T).comp (ContinuousLinearMap.proj i))

def interval (a b : ℝ≥0) : Full (V := V) D →L[ℝ] Full (V := V) D :=
  ContinuousLinearMap.pi (fun i ↦ (Q₁ a b).comp (ContinuousLinearMap.proj i))

def linearUpdate (T : ℝ≥0) : Full (V := V) D →L[ℝ] Full (V := V) D :=
  FiniteVolterraAffine.operator A (J T) (stochastic D basis sig dir hdir T)

omit [CompleteSpace H] [Fintype V] in
theorem horizon_apply (T : ℝ≥0) (u : Full (V := V) D) (i : V) : horizon D T u i = P₁ T (u i) := rfl

omit [CompleteSpace H] [Fintype V] in
theorem interval_apply (a b : ℝ≥0) (u : Full (V := V) D) (i : V) : interval D a b u i = Q₁ a b (u i) := rfl

theorem linearUpdate_apply (T : ℝ≥0) (u : Full (V := V) D) (i : V) :
    linearUpdate D basis A sig dir hdir T u i = J T (R i u) + stochastic D basis sig dir hdir T i (u i) := by
  exact (FiniteVolterraAffine.operator_apply A (J T) (stochastic D basis sig dir hdir T) u i).trans
    (congrArg (fun v : Scalar ↦ J T v + stochastic D basis sig dir hdir T i (u i))
      (FiniteVolterraAffine.row_apply A i u).symm)

omit [CompleteSpace H] [Fintype V] in
theorem horizon_zero : (horizon (V := V) D 0 : Full (V := V) D →L[ℝ] Full (V := V) D) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  change P₁ 0 (u i) = 0
  rw [PAM.PredictableRestriction.horizon_zero, zero_apply]

omit [CompleteSpace H] [Fintype V] in
theorem horizon_horizon (a b : ℝ≥0) :
    (horizon (V := V) D a).comp (horizon D b) = horizon D (min a b) := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  exact PAM.PredictableRestriction.horizon_horizon D.filtration P a b (u i)

omit [CompleteSpace H] [Fintype V] in
theorem interval_eq_sub {a b : ℝ≥0} (hab : a ≤ b) :
    interval (V := V) D a b = horizon D b - horizon D a := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  exact (PAM.PredictableRestriction.horizon_sub_horizon D.filtration P hab (u i)).symm

omit [CompleteSpace H] in
theorem row_horizon (a : ℝ≥0) (i : V) (u : Full (V := V) D) :
    R i (horizon D a u) = P₁ a (R i u) := by
  simp only [FiniteVolterraAffine.row_apply, horizon_apply, map_sum, map_smul]

omit [CompleteSpace H] in
theorem prefix_ae (a : ℝ≥0) (u v : Scalar) (he : P₁ a u = P₁ a v) :
    u.val =ᵐ[(ν).restrict (window a)] v.val := by
  have hd := ae_mono (Measure.restrict_le_self (μ := ν) (s := window a))
  filter_upwards [(PAM.PredictableRestriction.horizon_ae_eq D.filtration P a u).filter_mono hd,
    (PAM.PredictableRestriction.horizon_ae_eq D.filtration P a v).filter_mono hd,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q h₁ h₂ hq
  rw [indicator_of_mem hq] at h₁ h₂
  exact h₁.symm.trans ((congrArg (fun r : Scalar ↦ r.val q) he).trans h₂)

omit [CompleteSpace H] [Fintype V] in
theorem noise_prefix_ae (a : ℝ≥0) (i : V) (u v : Scalar)
    (he : P₁ a u = P₁ a v) :
    (sig i • (Emb i) u : GivenChronologicalCreation.Target D).val
      =ᵐ[(ν).restrict (window a)]
      (sig i • (Emb i) v : GivenChronologicalCreation.Target D).val := by
  have hd := ae_mono (Measure.restrict_le_self (μ := ν) (s := window a))
  filter_upwards [(Lp.coeFn_smul (sig i) ((Emb i) u).val).filter_mono hd,
    (Lp.coeFn_smul (sig i) ((Emb i) v).val).filter_mono hd,
    (GivenPredictableDirection.embed_ae D (dir i)
      (hdir i) u).filter_mono hd,
    (GivenPredictableDirection.embed_ae D (dir i)
      (hdir i) v).filter_mono hd,
    prefix_ae D a u v he] with q h₁ h₂ h₃ h₄ h₅
  change (sig i • ((Emb i) u).val) q = (sig i • ((Emb i) v).val) q
  change ((Emb i) u).val q = u.val q • dir i at h₃
  change ((Emb i) v).val q = v.val q • dir i at h₄
  simp only [h₁, h₂, Pi.smul_apply, h₃, h₄, h₅]

theorem update_prefix (a T : ℝ≥0) (ha : a ≤ T) (u v : Full (V := V) D)
    (he : horizon D a u = horizon D a v) :
    horizon D a (linearUpdate D basis A sig dir hdir T u) =
      linearUpdate D basis A sig dir hdir a v := by
  funext i
  have hr := congrArg (R i) he
  rw [row_horizon, row_horizon] at hr
  have hd : P₁ a (J T (R i u)) = J a (R i v) :=
    GivenVolterraFieldRestriction.drift_input_prefix D T a ha (R i u) (R i v)
      (prefix_ae D a _ _ hr)
  have hs : P₁ a (stochastic D basis sig dir hdir T i (u i)) =
      stochastic D basis sig dir hdir a i (v i) :=
    GivenVolterraFieldRestriction.ito_input_prefix D basis T a ha
      (inp u i) (inp v i) (noise_prefix_ae D sig dir hdir a i _ _ (congrFun he i))
  change P₁ a (linearUpdate D basis A sig dir hdir T u i) = _
  calc
    _ = P₁ a (J T (R i u) + stochastic D basis sig dir hdir T i (u i)) :=
      congrArg (P₁ a) (linearUpdate_apply D basis A sig dir hdir T u i)
    _ = P₁ a (J T (R i u)) + P₁ a (stochastic D basis sig dir hdir T i (u i)) := (P₁ a).map_add _ _
    _ = J a (R i v) + stochastic D basis sig dir hdir a i (v i) := congrArg₂ (·+·) hd hs
    _ = _ := (linearUpdate_apply D basis A sig dir hdir a v i).symm

end BCCK.FiniteDirectedVolterraCausality
