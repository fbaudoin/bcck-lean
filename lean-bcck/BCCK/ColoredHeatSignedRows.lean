module

public import BCCK.IsometricTemporalSeparation
public import BCCK.ColoredHeatChronology
public import BCCK.WhiteHeatRowSupport

/-! # Original colored signed-potential row sections and temporal support

The actual source chronological heat chain has literal signed product-potential
sections under its original spatial isometry. Their terminal-time zeros imply
zeros of the actual deterministic row, on original real and nonnegative time.
The given Sobolev space, original noise and probability measure are unchanged.
Identifying randomized prior coefficients with the physical heat convolution is separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatSignedRows
open PAM.OrderedWienerTensor
universe u
/-- A proved actual scalar representative gives genuine original row sections. -/
theorem sections_of_ae {X H : Type u} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) [SigmaFinite μ] (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (D : IsonormalData.Data H Ω Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (n : ℕ)
    (h : GivenChronologicalCreation.Kernel D basis (n + 1))
    (F : (Fin (n + 1) → ℝ × X) → ℝ)
    (hF : IsometricChronologicalRows.physical μ J (n + 1) h.val
      =ᵐ[WhiteHeatChainMeasure.tuple μ (n + 1)] F) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z ↦ F ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z)))
        =ᵐ[μ.prod (WhiteHeatChainMeasure.tuple μ n)]
        (IsometricChronologicalRows.value μ J D basis n
          (GivenChronologicalRows.row D basis n h s.toNNReal) :
            X × (Fin n → ℝ × X) → ℝ) := by
  have hs := IsometricChronologicalRows.sections μ J D basis n h
  have ht := Measure.ae_ae_eq_curry_of_prod
    (((WhiteTemporalRows.measurePreserving_lastSplit μ n).symm
      (WhiteTemporalRows.lastSplit (X := X) n)).quasiMeasurePreserving.ae_eq_comp hF)
  filter_upwards [hs, ht] with s hs ht
  exact ht.symm.trans hs

/-- A proved tensor equality retains its original represented row sections. -/
theorem sections_of_representation {X H : Type u} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) [SigmaFinite μ] (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (D : IsonormalData.Data H Ω Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (n : ℕ)
    (h : GivenChronologicalCreation.Kernel D basis (n + 1))
    (f : HilbertPower (TemporalNoise.Space H) (n + 1)) (hval : h.val = f)
    (F : (Fin (n + 1) → ℝ × X) → ℝ)
    (hF : IsometricChronologicalRows.physical μ J (n + 1) f
      =ᵐ[WhiteHeatChainMeasure.tuple μ (n + 1)] F) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z ↦ F ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z)))
        =ᵐ[μ.prod (WhiteHeatChainMeasure.tuple μ n)]
        (IsometricChronologicalRows.value μ J D basis n
          (GivenChronologicalRows.row D basis n h s.toNNReal) :
            X × (Fin n → ℝ × X) → ℝ) := by
  apply sections_of_ae μ J D basis n h F
  filter_upwards [hF] with w hw
  exact (congrArg (fun a ↦ IsometricChronologicalRows.physical μ J (n + 1) a w) hval).trans hw

/-- Literal scalar section zeros determine the original vector through its actual isometry. -/
theorem vector_zero_of_sections {A V Z : Type*} [MeasurableSpace A]
    [MeasurableSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Measure A) (η : Measure Z) (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)
    (S : A → Prop) {v : A → V} {F : A → Z → ℝ}
    (h : ∀ᵐ a ∂ν, F a =ᵐ[η] (J (v a) : Z → ℝ))
    (hzero : ∀ a, ¬S a → ∀ z, F a z = 0) :
    ∀ᵐ a ∂ν, ¬S a → v a = 0 := by
  filter_upwards [h] with a ha hn
  apply J.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℝ 2 η] with z hz hzeroLp
  exact hz.symm.trans ((hzero a hn z).trans hzeroLp.symm)

/-- Actual positive-real temporal support transfers to the original nonnegative-time row. -/
theorem nn_support_inferred {V : Type*} [Zero V] {v : ℝ≥0 → V} (T : ℝ)
    (h : ∀ᵐ s ∂TemporalNoise.timeMeasure, ¬(0 < s ∧ s < T) → v s.toNNReal = 0) :
    ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure,
      ¬(0 < s ∧ (s : ℝ) < T) → v s = 0 :=
  WhiteHeatRowSupport.nn_support_of_real v T h

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ) (β : ℝ)
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "Sob" => RieszSobolev.Sobolev μ γ p hp
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Ord" => ColoredHeatTensor.tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β

local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "J" => RieszSobolev.realization μ γ p hp
local notation "Raw" => ColoredHeatTensor.raw μ p u₀ β

/-- The actual signed spatial product potential of the original colored heat chain. -/
def potential (n : ℕ) (T : ℝ) (x : X) (w : Fin (n + 1) → ℝ × X) : ℝ :=
  AdmissibleJointFields.physical (PX (n + 1))
    (K := FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p) (n + 1))
    (Raw (n + 1) T x) ((WhiteTupleMeasureSplit.split (X := X) (n + 1)) w)

omit [SigmaFinite μ] in
/-- The literal potential vanishes outside the source terminal time interval. -/
theorem potential_zero_outside (n : ℕ) (T : ℝ) (x : X) (s : ℝ)
    (z : X × (Fin n → ℝ × X)) (hs : ¬(0 < s ∧ s < T)) :
    potential μ p γ u₀ β n T x
      ((WhiteTemporalRows.lastSplit (X := X) n).symm (s,z)) = 0 := by
  let w := (WhiteTemporalRows.lastSplit (X := X) n).symm (s,z)
  have hl : (w (Fin.last n)).1 = s := by
    have hh := congrArg Prod.fst
      ((WhiteTemporalRows.lastSplit (X := X) n).apply_symm_apply (s,z))
    simpa only [WhiteTemporalRows.lastSplit_apply] using hh
  have hz := ColoredHeatChainSupport.zero_unless_chronological p
    (HeatInitialProfile.value μ p u₀) β (n + 1) T x (fun i ↦ (w i).1)
      (fun hc ↦ hs (by simpa only [hl] using hc.2 (Fin.last n)))
  exact (congrArg (fun f : (Fin (n + 1) → X) → ℝ ↦
    AdmissiblePotential.potential (PX (n + 1))
      (FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p) (n + 1)) f
        (fun i ↦ (w i).2)) hz).trans (by simp [AdmissiblePotential.potential])

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
local notation "OK" => ColoredHeatChronology.orderedKernel μ p hp hn hmass hsym hCK r C hu
  γ hγ h2γr hC hD u₀ hu₀ huBound β D basis

/-- Fix the original source interface before supplying the concrete chronological kernel. -/
abbrev sourceSectionsFunction (n : ℕ) :=
  sections_of_representation (H := Sob) (X := X) μ J D basis n

/-- The literal previously constructed original chronological source kernel. -/
def actualKernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    GivenChronologicalCreation.Kernel D basis (n + 1) := OK n T hT x

/-- The original deterministic last-time operator with its source interface fixed. -/
abbrev sourceRowFunction (n : ℕ) := GivenChronologicalRows.row D basis n

/-- The actual original last-time row of the colored source ordered chain. -/
def actualRow (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  sourceRowFunction μ p hp γ D basis n
    (actualKernel μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β D basis n T hT x)

/-- Genuine signed-potential sections of every actual original colored heat row. -/
abbrev row_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  sourceSectionsFunction μ p hp γ D basis n
    (actualKernel μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β D basis n T hT x)
    (Ord (n + 1) T hT x) rfl (potential μ p γ u₀ β n T x)
    (IsometricTemporalSeparation.physical_ofEnergy_ae μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) (n + 1)
      (Raw (n + 1) T x) (ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β (n + 1) T x)
      (ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
        u₀ hu₀ huBound β (n + 1) T hT x))

/-- The actual injective source value realization determines the original row zeros. -/
abbrev sourceZeroFunction (n : ℕ) :=
  vector_zero_of_sections TemporalNoise.timeMeasure (μ.prod (P n))
    (IsometricChronologicalRows.value μ J D basis n)

/-- The actual original row vanishes a.e. outside the original real-time interval. -/
abbrev row_zero_outside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  sourceZeroFunction μ p hp γ D basis n (fun s ↦ 0 < s ∧ s < T)
    (row_sections μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β D basis n T hT x)
    (fun s hs z ↦ potential_zero_outside μ p γ u₀ β n T x s z hs)

/-- The same actual row has terminal support in original nonnegative time. -/
abbrev row_zero_outside_nn (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  nn_support_inferred T (row_zero_outside μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β D basis n T hT x)

end BCCK.ColoredHeatSignedRows
