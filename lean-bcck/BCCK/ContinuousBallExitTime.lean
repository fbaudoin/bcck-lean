module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Actual continuous-time first exit from an original open metric ball

The first hit of the closed radial threshold is defined with its true infinite
case. Compact-time maxima prove the stopping-time property in continuous time;
no discrete WellFoundedLT hitting-time theorem is used. The pure construction
uses an actual everywhere-continuous adapted model, explicitly as typed below.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.ContinuousBallExitTime

variable {X Ω : Type*} [MetricSpace X] (B : ℝ≥0 → Ω → X)

/-- Actual times at which the original path is outside the radius-R open ball. -/
def hitSet (x : X) (R : ℝ) (ω : Ω) : Set ℝ≥0 := {t | R ≤ dist (B t ω) x}

/-- The true first closed-threshold hit, with infinity when the original path never exits. -/
def firstHit (x : X) (R : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if (hitSet B x R ω).Nonempty then (sInf (hitSet B x R ω) : ℝ≥0) else ⊤

/-- A finite deterministic truncation, retaining the original first-hit time. -/
def bounded (x : X) (R : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if (hitSet B x R ω).Nonempty then min (sInf (hitSet B x R ω)) T else T

/-- Original continuous paths make the radial threshold time set closed. -/
theorem isClosed_hitSet (x : X) (R : ℝ) (ω : Ω)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) : IsClosed (hitSet B x R ω) :=
  isClosed_le continuous_const (hcont.dist continuous_const)

/-- When a hit exists, its actual infimum is attained; no discrete time-index hypothesis. -/
theorem first_mem (x : X) (R : ℝ) (ω : Ω)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) (hne : (hitSet B x R ω).Nonempty) :
    sInf (hitSet B x R ω) ∈ hitSet B x R ω :=
  (isClosed_hitSet B x R ω hcont).csInf_mem hne ⟨0, fun _ _ ↦ bot_le⟩

/-- The actual first exit occurs before T iff the original path hits the threshold on [0,T]. -/
theorem firstHit_le_iff (x : X) (R : ℝ) (ω : Ω) (T : ℝ≥0)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    firstHit B x R ω ≤ T ↔ ∃ t : ℝ≥0, t ≤ T ∧ R ≤ dist (B t ω) x := by
  by_cases hne : (hitSet B x R ω).Nonempty
  · rw [firstHit, ite_eq_left hne, WithTop.coe_le_coe]
    constructor
    · intro hT
      exact ⟨sInf (hitSet B x R ω), hT, first_mem B x R ω hcont hne⟩
    · rintro ⟨t, ht, hhit⟩
      exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ hhit).trans ht
  · rw [firstHit, ite_eq_right hne]
    constructor
    · intro h
      exact False.elim (WithTop.not_top_le_coe T h)
    · rintro ⟨t, _ht, hhit⟩
      exact False.elim (hne ⟨t, hhit⟩)

/-- The nonnegative-time truncation is literally min(firstHit,T), not a new stopping law. -/
theorem coe_bounded (x : X) (R : ℝ) (T : ℝ≥0) (ω : Ω) :
    (bounded B x R T ω : WithTop ℝ≥0) = min (firstHit B x R ω) T := by
  by_cases hne : (hitSet B x R ω).Nonempty
  · simp [bounded, firstHit, hne]
  · simp only [bounded, firstHit, ite_eq_right hne]
    exact (min_eq_right le_top).symm

/-- The original truncation is bounded by the same deterministic time at every sample. -/
theorem bounded_le (x : X) (R : ℝ) (T : ℝ≥0) (ω : Ω) : bounded B x R T ω ≤ T := by
  by_cases hne : (hitSet B x R ω).Nonempty <;> simp [bounded, hne]

/-- The actual compact-time radial maximum as an extended nonnegative scalar. -/
def radialSup (x : X) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : Icc (0 : ℝ≥0) T, ENNReal.ofReal (dist (B t ω) x)

/-- Compact-time continuity makes the supremum detect the original closed-threshold event. -/
theorem radialSup_ge_iff (x : X) (R : ℝ) (ω : Ω) (T : ℝ≥0)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    ENNReal.ofReal R ≤ radialSup B x T ω ↔
      ∃ t : ℝ≥0, t ≤ T ∧ R ≤ dist (B t ω) x := by
  have : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, by simp⟩⟩
  have : CompactSpace (Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun t : Icc (0 : ℝ≥0) T ↦ dist (B t ω) x) :=
    (hcont.comp continuous_subtype_val).dist continuous_const
  obtain ⟨u, _hu, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have he : radialSup B x T ω = ENNReal.ofReal (dist (B u ω) x) := by
    apply le_antisymm
    · exact iSup_le (fun v ↦ ENNReal.ofReal_le_ofReal (hmax (Set.mem_univ v)))
    · exact le_iSup (fun v : Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (dist (B v ω) x)) u
  constructor
  · intro h
    rw [he] at h
    exact ⟨u, u.property.2, (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h⟩
  · rintro ⟨t, ht, hhit⟩
    exact (ENNReal.ofReal_le_ofReal hhit).trans
      (le_iSup (fun v : Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (dist (B v ω) x)) ⟨t, bot_le, ht⟩)

/-- Starting strictly inside the ball forces a genuinely positive first exit time. -/
theorem firstHit_pos (x : X) (R : ℝ) (ω : Ω)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) (hstart : dist (B 0 ω) x < R) :
    0 < firstHit B x R ω := by
  by_cases hne : (hitSet B x R ω).Nonempty
  · have hmin := first_mem B x R ω hcont hne
    have hzero : sInf (hitSet B x R ω) ≠ 0 := by
      intro he
      change R ≤ dist (B (sInf (hitSet B x R ω)) ω) x at hmin
      rw [he] at hmin
      exact (not_le_of_gt hstart) hmin
    have hpos : 0 < sInf (hitSet B x R ω) := lt_of_le_of_ne bot_le (Ne.symm hzero)
    rw [firstHit, ite_eq_left hne]
    exact_mod_cast hpos
  · simp [firstHit, hne]

/-- Starting inside makes the time-zero threshold set exactly the source positive-time exit set. -/
theorem hitSet_eq_positive (x : X) (R : ℝ) (ω : Ω) (hstart : dist (B 0 ω) x < R) :
    hitSet B x R ω = {t : ℝ≥0 | 0 < t ∧ R ≤ dist (B t ω) x} := by
  ext t
  constructor
  · intro ht
    have hne : t ≠ 0 := by
      intro he
      subst t
      exact (not_le_of_gt hstart) ht
    exact ⟨lt_of_le_of_ne bot_le (Ne.symm hne), ht⟩
  · exact fun ht ↦ ht.2

/-- A finite continuous first exit reaches the actual boundary, without overshooting. -/
theorem first_boundary (x : X) (R : ℝ) (ω : Ω)
    (hcont : Continuous (fun t : ℝ≥0 ↦ B t ω)) (hstart : dist (B 0 ω) x < R)
    (hne : (hitSet B x R ω).Nonempty) :
    dist (B (sInf (hitSet B x R ω)) ω) x = R := by
  have hmin := first_mem B x R ω hcont hne
  have hiv := intermediate_value_Icc (show (0 : ℝ≥0) ≤ sInf (hitSet B x R ω) from bot_le)
    (f := fun t : ℝ≥0 ↦ dist (B t ω) x)
    (hcont.dist continuous_const).continuousOn
  obtain ⟨u, hu, hval⟩ := hiv (show R ∈ Icc (dist (B 0 ω) x)
    (dist (B (sInf (hitSet B x R ω)) ω) x) from ⟨hstart.le, hmin⟩)
  have hhit : u ∈ hitSet B x R ω := by change R ≤ dist (B u ω) x; exact hval.ge
  have hle := csInf_le (show BddBelow (hitSet B x R ω) from ⟨0, fun _ _ ↦ bot_le⟩) hhit
  have he : u = sInf (hitSet B x R ω) := le_antisymm hu.2 hle
  simpa only [he] using hval

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω))

include hadapt hcont in
/-- The actual compact-time radial supremum is measurable in the original time-T sigma algebra. -/
theorem measurable_radialSup (x : X) (T : ℝ≥0) : Measurable[ℱ T] (radialSup B x T) := by
  let : MeasurableSpace Ω := ℱ T
  have hsup : Measurable[ℱ T] (⨆ t : Icc (0 : ℝ≥0) T,
      fun ω : Ω ↦ ENNReal.ofReal (dist (B t ω) x)) := by
    apply measurable_iSup_of_lowerSemicontinuous (mδ := ℱ T)
    · intro t
      have hstate : Measurable[ℱ T] (B t) := (hadapt t).mono (ℱ.mono t.property.2) le_rfl
      have hdist : Measurable (fun y : X ↦ dist y x) :=
        (continuous_id.dist continuous_const).measurable
      exact (hdist.comp hstate).ennreal_ofReal
    · intro ω
      have hc : Continuous (fun t : Icc (0 : ℝ≥0) T ↦ dist (B t ω) x) :=
        ((hcont ω).comp continuous_subtype_val).dist continuous_const
      exact (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous
  change Measurable[ℱ T] (fun ω ↦ ⨆ t : Icc (0 : ℝ≥0) T, ENNReal.ofReal (dist (B t ω) x))
  convert hsup using 1
  funext ω
  exact (iSup_apply (f := fun t : Icc (0 : ℝ≥0) T ↦
    fun ω : Ω ↦ ENNReal.ofReal (dist (B t ω) x)) (a := ω)).symm

include hadapt hcont in
/-- Genuine continuous-time first exit is stopping for the SAME original adapted filtration. -/
theorem isStoppingTime (x : X) (R : ℝ) : IsStoppingTime ℱ (firstHit B x R) := by
  intro T
  have he : {ω | firstHit B x R ω ≤ T} = {ω | ENNReal.ofReal R ≤ radialSup B x T ω} := by
    ext ω
    exact (firstHit_le_iff B x R ω T (hcont ω)).trans (radialSup_ge_iff B x R ω T (hcont ω)).symm
  rw [he]
  exact measurableSet_le measurable_const (measurable_radialSup B ℱ hadapt hcont x T)

include hadapt hcont in
/-- The bounded finite truncation is an actual stopping time of the same original filtration. -/
theorem isStoppingTime_bounded (x : X) (R : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (bounded B x R T ω : WithTop ℝ≥0)) := by
  have hs := (isStoppingTime B ℱ hadapt hcont x R).min_const T
  simpa only [coe_bounded] using hs

include hadapt hcont in
/-- The original bounded exit time is measurable for its actual stopping-time sigma algebra. -/
theorem measurable_bounded (x : X) (R : ℝ) (T : ℝ≥0) :
    Measurable[(isStoppingTime_bounded B ℱ hadapt hcont x R T).measurableSpace]
      (bounded B x R T) := by
  have hm := (isStoppingTime_bounded B ℱ hadapt hcont x R T).measurable.untopD (0 : ℝ≥0)
  simpa only [WithTop.untopD_coe] using hm

end BCCK.ContinuousBallExitTime
