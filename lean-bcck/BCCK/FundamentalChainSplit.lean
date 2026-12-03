module
public import BCCK.FundamentalKernel
public import BCCK.SourceHeatKernelProperties
public import Mathlib.Data.Fin.Tuple.Basic
/-! # Literal ordered heat chains compose across a deterministic time split

The early tape and the translated local late tape are packed by actual finite
concatenation. Integrating their shared spatial endpoint is exactly the original
Chapman–Kolmogorov identity, including both empty-tape cases. The unrestricted
formula retains both strict split-window indicators; global chronology alone
does not enforce the prescribed split. No stochastic product identity is used.
-/
@[expose] public section
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 800000
namespace BCCK.FundamentalChainSplit
variable {X : Type*}

/-- The exact early tape followed by the shifted local late tape. -/
def packed {n : ℕ} (a : ℝ) (u : Fin n → ℝ × X) :
    (m : ℕ) → (Fin m → ℝ × X) → Fin (n+m) → ℝ × X
  | 0, _ => u
  | m+1, v => Fin.snoc (packed a u m (fun i ↦ v i.castSucc))
      (a+(v (Fin.last m)).1,(v (Fin.last m)).2)

/-- Recursive packing is exactly the literal finite concatenation. -/
theorem packed_eq_append {n m : ℕ} (a : ℝ) (u : Fin n → ℝ × X)
    (v : Fin m → ℝ × X) :
    packed a u m v = Fin.append u (fun j ↦ (a+(v j).1,(v j).2)) := by
  induction m with
  | zero =>
    change u = Fin.append u (fun j : Fin 0 ↦ (a+(v j).1,(v j).2))
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  | succ m ih =>
    have he : (fun j ↦ (a+(v j).1,(v j).2)) =
        Fin.snoc (fun i : Fin m ↦ (a+(v i.castSucc).1,(v i.castSucc).2))
          (a+(v (Fin.last m)).1,(v (Fin.last m)).2) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [he, Fin.append_snoc]
    simp only [packed, ih]

/-- Degree zero remains the actual heat segment. -/
theorem ordered_empty (p : ℝ → X → X → ℝ) (β T : ℝ) (x y : X)
    (w : Fin 0 → ℝ × X) : FundamentalKernel.ordered p β T x y w = p T x y := by
  rw [FundamentalKernel.ordered_eq_chain]
  rfl

/-- Appending the latest slot gives the literal last heat segment. -/
theorem ordered_snoc {n : ℕ} (p : ℝ → X → X → ℝ) (β T : ℝ) (x y : X)
    (w : Fin n → ℝ × X) (z : ℝ × X) :
    FundamentalKernel.ordered p β T x y (Fin.snoc w z) =
      if 0 < z.1 ∧ z.1 < T then β*p (T-z.1) x z.2 *
        FundamentalKernel.ordered p β z.1 z.2 y w else 0 := by
  rw [FundamentalKernel.ordered_eq_chain, WhiteHeatChainRecursion.chain]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, FundamentalKernel.ordered_eq_chain]

/-- The empty tape satisfies the slot chronology predicate vacuously. -/
theorem chrono_empty (T : ℝ) (w : Fin 0 → ℝ × X) :
    HeatChaosKernel.chronological (fun i ↦ (w i).1) T :=
  ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩

/-- Chronology separates into prefix chronology and the last strict cutoff. -/
theorem chrono_snoc {n : ℕ} (w : Fin n → ℝ × X) (z : ℝ × X) (T : ℝ) :
    HeatChaosKernel.chronological (fun i ↦ ((Fin.snoc w z : Fin (n+1) → ℝ × X) i).1) T ↔
      HeatChaosKernel.chronological (fun i ↦ (w i).1) z.1 ∧ 0 < z.1 ∧ z.1 < T := by
  rw [WhiteHeatChainRecursion.chronological_succ]
  simp


/-- Strict local windows concatenate to genuine global chronology. -/
theorem chronological_packed {n m : ℕ} (a T : ℝ) (ha : 0 < a) (haT : a < T)
    (u : Fin n → ℝ × X) (v : Fin m → ℝ × X)
    (hu : HeatChaosKernel.chronological (fun i ↦ (u i).1) a)
    (hv : HeatChaosKernel.chronological (fun i ↦ (v i).1) (T-a)) :
    HeatChaosKernel.chronological (fun i ↦ (packed a u m v i).1) T := by
  induction m generalizing T with
  | zero => exact ⟨hu.1,fun i ↦ ⟨(hu.2 i).1,(hu.2 i).2.trans haT⟩⟩
  | succ m ih =>
    let v' : Fin m → ℝ × X := fun i ↦ v i.castSucc
    let q := v (Fin.last m)
    have hparts := (WhiteHeatChainRecursion.chronological_succ m
      (fun i ↦ (v i).1) (T-a)).mp hv
    have hq : 0 < q.1 ∧ q.1 < T-a := hparts.2
    change HeatChaosKernel.chronological
      (fun i ↦ ((Fin.snoc (packed a u m v') (a+q.1,q.2) :
        Fin (n+m+1) → ℝ × X) i).1) T
    rw [chrono_snoc]
    refine ⟨ih (a+q.1) (by linarith [hq.1]) v' ?_,by linarith [hq.1],by linarith [hq.2]⟩
    simpa only [add_sub_cancel_left] using hparts.1

/-- The literal global coefficient restricted to the prescribed split windows. -/
def splitOrdered {n m : ℕ} (p : ℝ → X → X → ℝ) (β a T : ℝ) (x y : X)
    (u : Fin n → ℝ × X) (v : Fin m → ℝ × X) : ℝ := by
  classical
  exact if HeatChaosKernel.chronological (fun i ↦ (u i).1) a ∧
      HeatChaosKernel.chronological (fun i ↦ (v i).1) (T-a) then
    FundamentalKernel.ordered p β T x y (packed a u m v) else 0

variable [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

include hCK in
/-- The empty late tape is still a genuine heat segment and is integrated by CK. -/
theorem integral_empty_late {n : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (u : Fin n → ℝ × X)
    (hu : HeatChaosKernel.chronological (fun i ↦ (u i).1) a) :
    Integrable (fun z ↦ p (T-a) x z * FundamentalKernel.ordered p β a z y u) μ ∧
      (∫ z, p (T-a) x z * FundamentalKernel.ordered p β a z y u ∂μ) =
        FundamentalKernel.ordered p β T x y u := by
  cases n with
  | zero =>
    simp only [ordered_empty]
    simpa only [sub_add_cancel] using hCK (T-a) (sub_pos.mpr haT) a ha x y
  | succ n =>
    let v : Fin n → ℝ × X := fun i ↦ u i.castSucc
    let q := u (Fin.last n)
    have he : u = Fin.snoc v q := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [v,q]
    have hq := hu.2 (Fin.last n)
    have hqT : 0 < q.1 ∧ q.1 < T := ⟨hq.1,hq.2.trans haT⟩
    have hqa : 0 < q.1 ∧ q.1 < a := hq
    rw [he]
    simp only [ordered_snoc, ite_eq_left hqa, ite_eq_left hqT]
    let c := β*FundamentalKernel.ordered p β q.1 q.2 y v
    have hI := hCK (T-a) (sub_pos.mpr haT) (a-q.1) (sub_pos.mpr hqa.2) x q.2
    have hfun : (fun z ↦ p (T-a) x z * (β*p (a-q.1) z q.2 *
        FundamentalKernel.ordered p β q.1 q.2 y v)) =
        (fun z ↦ (p (T-a) x z * p (a-q.1) z q.2)*c) := by funext z; dsimp [c]; ring
    rw [hfun]
    refine ⟨hI.1.mul_const c, ?_⟩
    rw [integral_mul_const, hI.2]
    have ht : T-a+(a-q.1) = T-q.1 := by ring
    rw [ht]
    dsimp [c]
    ring

include hCK in
/-- Integrating the common spatial endpoint joins both original ordered tapes. -/
theorem integral_split {n m : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (u : Fin n → ℝ × X) (v : Fin m → ℝ × X)
    (hu : HeatChaosKernel.chronological (fun i ↦ (u i).1) a)
    (hv : HeatChaosKernel.chronological (fun i ↦ (v i).1) (T-a)) :
    Integrable (fun z ↦ FundamentalKernel.ordered p β (T-a) x z v *
      FundamentalKernel.ordered p β a z y u) μ ∧
      (∫ z, FundamentalKernel.ordered p β (T-a) x z v *
        FundamentalKernel.ordered p β a z y u ∂μ) =
          FundamentalKernel.ordered p β T x y (packed a u m v) := by
  induction m generalizing T x with
  | zero =>
    simpa only [ordered_empty, packed] using
      integral_empty_late μ p hCK β a T ha haT x y u hu
  | succ m ih =>
    let v' : Fin m → ℝ × X := fun i ↦ v i.castSucc
    let q := v (Fin.last m)
    have he : v = Fin.snoc v' q := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [v',q]
    have hparts := (WhiteHeatChainRecursion.chronological_succ m
      (fun i ↦ (v i).1) (T-a)).mp hv
    have hq : 0 < q.1 ∧ q.1 < T-a := hparts.2
    have hqGlobal : 0 < a+q.1 ∧ a+q.1 < T := ⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hIa := ih (a+q.1) (by linarith [hq.1]) q.2 v' (by
      simpa only [add_sub_cancel_left] using hparts.1)
    have hI : Integrable (fun z ↦ FundamentalKernel.ordered p β q.1 q.2 z v' *
        FundamentalKernel.ordered p β a z y u) μ := by
      simpa only [add_sub_cancel_left] using hIa.1
    have hEq : (∫ z, FundamentalKernel.ordered p β q.1 q.2 z v' *
        FundamentalKernel.ordered p β a z y u ∂μ) =
        FundamentalKernel.ordered p β (a+q.1) q.2 y (packed a u m v') := by
      simpa only [add_sub_cancel_left] using hIa.2
    rw [he]
    have hpack : packed a u (m+1) (Fin.snoc v' q) =
        Fin.snoc (packed a u m v') (a+q.1,q.2) := by simp [packed]
    rw [hpack, ordered_snoc]
    simp only [ordered_snoc, ite_eq_left hq, ite_eq_left hqGlobal]
    let c := β*p (T-a-q.1) x q.2
    have hfun : (fun z ↦ (β*p (T-a-q.1) x q.2 *
        FundamentalKernel.ordered p β q.1 q.2 z v') *
          FundamentalKernel.ordered p β a z y u) =
        (fun z ↦ c*(FundamentalKernel.ordered p β q.1 q.2 z v' *
          FundamentalKernel.ordered p β a z y u)) := by funext z; dsimp [c]; ring
    rw [hfun]
    refine ⟨hI.const_mul c, ?_⟩
    rw [integral_const_mul, hEq]
    dsimp [c]
    have ht : T-a-q.1 = T-(a+q.1) := by ring
    rw [ht]


include hCK in
/-- The all-tape coefficient retains both strict local split windows. -/
theorem integral_split_cutoff {n m : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (u : Fin n → ℝ × X) (v : Fin m → ℝ × X) :
    Integrable (fun z ↦ FundamentalKernel.ordered p β (T-a) x z v *
      FundamentalKernel.ordered p β a z y u) μ ∧
      (∫ z, FundamentalKernel.ordered p β (T-a) x z v *
        FundamentalKernel.ordered p β a z y u ∂μ) =
        splitOrdered p β a T x y u v := by
  classical
  unfold splitOrdered
  by_cases hE : HeatChaosKernel.chronological (fun i ↦ (u i).1) a
  · by_cases hL : HeatChaosKernel.chronological (fun i ↦ (v i).1) (T-a)
    · simpa only [hE,hL,and_self,ite_true] using
        integral_split μ p hCK β a T ha haT x y u v hE hL
    · have hz (z : X) : FundamentalKernel.ordered p β (T-a) x z v = 0 := by
        simp only [FundamentalKernel.ordered, ite_eq_right hL]
      simp [hz,hL]
  · have hz (z : X) : FundamentalKernel.ordered p β a z y u = 0 := by
      simp only [FundamentalKernel.ordered, ite_eq_right hE]
    simp [hz,hE]

end BCCK.FundamentalChainSplit
