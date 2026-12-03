module
public import BCCK.FundamentalTimeReversal

/-! # The literal finite fundamental heat kernel and its time reversal -/
@[expose] public section
noncomputable section
namespace BCCK.FundamentalKernel
open Finset
open scoped BigOperators
variable {X : Type*}

/-- The ordered tuple with the two actual heat-chain endpoints inserted. -/
def endpoints {n : ℕ} (T : ℝ) (x y : X) (w : Fin n → ℝ × X) : Fin (n+2) → ℝ × X :=
  Fin.snoc (Fin.cons (0,y) w) (T,x)

/-- The actual product of all adjacent heat segments, with no point vector. -/
def pathProduct {n : ℕ} (p : ℝ → X → X → ℝ) (T : ℝ) (x y : X) (w : Fin n → ℝ × X) : ℝ :=
  ∏ i : Fin (n+1), let a := endpoints T x y w i.castSucc
    let b := endpoints T x y w i.succ
    p (b.1-a.1) b.2 a.2

/-- Literal fundamental ordered coefficient before symmetrization, including degree zero. -/
def ordered {n : ℕ} (p : ℝ → X → X → ℝ) (β T : ℝ) (x y : X) (w : Fin n → ℝ × X) : ℝ := by
  classical
  exact if HeatChaosKernel.chronological (fun i ↦ (w i).1) T then β^n*pathProduct p T x y w else 0

/-- Reversing the finite tape reverses the endpoints and reflects every time. -/
theorem endpoints_reverse {n : ℕ} (T : ℝ) (x y : X) (w : Fin n → ℝ × X) (i : Fin (n+2)) :
    endpoints T y x (FundamentalTimeReversal.reverse T w) i =
      (T-(endpoints T x y w i.rev).1,(endpoints T x y w i.rev).2) := by
  let f : ℝ × X → ℝ × X := fun a ↦ (T-a.1,a.2)
  change endpoints T y x (FundamentalTimeReversal.reverse T w) i =
    (f ∘ (endpoints T x y w ∘ Fin.rev)) i
  have h : endpoints T y x (FundamentalTimeReversal.reverse T w) =
      f ∘ (endpoints T x y w ∘ Fin.rev) := by
    rw [endpoints,endpoints,Fin.snoc_comp_rev,Fin.cons_comp_rev,Fin.comp_cons,Fin.comp_snoc,
      Fin.cons_snoc_eq_snoc_cons]
    have hf₁ : f (T,x) = (0,x) := by simp [f]
    have hf₂ : f (0,y) = (T,y) := by simp [f]
    rw [hf₁,hf₂]
    rfl
  exact congrFun h i

/-- Every heat product reverses exactly under symmetric kernels, with the endpoints interchanged. -/
theorem pathProduct_reverse {n : ℕ} (p : ℝ → X → X → ℝ)
    (hsym : ∀ t x y, p t x y = p t y x) (T : ℝ) (x y : X) (w : Fin n → ℝ × X) :
    pathProduct p T y x (FundamentalTimeReversal.reverse T w) = pathProduct p T x y w := by
  unfold pathProduct
  let E := endpoints T x y w
  let f := fun i : Fin (n+1) ↦ p ((E i.succ).1-(E i.castSucc).1) (E i.succ).2 (E i.castSucc).2
  calc
    _ = ∏ i : Fin (n+1), f i.rev := by
      apply prod_congr rfl
      intro i _
      dsimp only
      rw [endpoints_reverse,endpoints_reverse,Fin.rev_castSucc,Fin.rev_succ]
      dsimp [E,f]
      rw [show T - (endpoints T x y w i.rev.castSucc).1 - (T - (endpoints T x y w i.rev.succ).1) =
        (endpoints T x y w i.rev.succ).1-(endpoints T x y w i.rev.castSucc).1 by ring]
      exact hsym _ _ _
    _ = _ := Equiv.prod_comp Fin.revPerm f

/-- Reversal preserves the literal ordered chaos coefficient at swapped endpoints. -/
theorem ordered_reverse {n : ℕ} (p : ℝ → X → X → ℝ)
    (hsym : ∀ t x y, p t x y = p t y x) (β T : ℝ) (x y : X) (w : Fin n → ℝ × X) :
    ordered p β T y x (FundamentalTimeReversal.reverse T w) = ordered p β T x y w := by
  classical
  have hh := FundamentalTimeReversal.chronological_reverse T w
  by_cases h : HeatChaosKernel.chronological (fun i ↦ (w i).1) T
  · simp only [ordered,ite_eq_left h,ite_eq_left (hh.mpr h),pathProduct_reverse p hsym]
  · simp only [ordered,ite_eq_right h,ite_eq_right (fun h' ↦ h (hh.mp h'))]

end BCCK.FundamentalKernel

namespace BCCK.FundamentalKernel
open Finset
open scoped BigOperators
variable {X : Type*}

/-- The last-slot path expansion is the genuine earlier endpoint product times the last heat factor. -/
theorem pathProduct_succ (p : ℝ → X → X → ℝ) (T : ℝ) (x y : X) (n : ℕ)
    (w : Fin (n+1) → ℝ × X) :
    pathProduct p T x y w =
      pathProduct p (w (Fin.last n)).1 (w (Fin.last n)).2 y (fun i ↦ w i.castSucc) *
      p (T-(w (Fin.last n)).1) x (w (Fin.last n)).2 := by
  let z := w (Fin.last n)
  let v := fun i : Fin n ↦ w i.castSucc
  have hv : Fin.snoc v z = w := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [z]
    · simp [v]
  have he : endpoints T x y w = Fin.snoc (endpoints z.1 z.2 y v) (T,x) := by
    unfold endpoints
    rw [show (z.1,z.2) = z from Prod.eta z,← Fin.cons_snoc_eq_snoc_cons (0,y) v z,hv]
  unfold pathProduct
  rw [he,Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
  rw [show endpoints z.1 z.2 y v (Fin.last (n+1)) = z by simp [endpoints]]

/-- The ordered product expands into the actual source last-slot chain at a fixed terminal endpoint. -/
theorem ordered_eq_chain (p : ℝ → X → X → ℝ) (β : ℝ) (y : X) (n : ℕ)
    (T : ℝ) (x : X) (w : Fin n → ℝ × X) :
    ordered p β T x y w = WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y) β n w T x := by
  classical
  induction n generalizing T x with
  | zero =>
    have h : HeatChaosKernel.chronological (fun i ↦ (w i).1) T := by
      constructor
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    simp [ordered,h,pathProduct,endpoints,WhiteHeatChainRecursion.chain]
    rw [hlast,Fin.snoc_last]
  | succ n ih =>
    unfold ordered
    rw [WhiteHeatChainRecursion.chronological_succ,WhiteHeatChainRecursion.chain]
    by_cases h : 0 < (w (Fin.last n)).1 ∧ (w (Fin.last n)).1 < T
    · simp only [h,and_true,ite_true,pathProduct_succ,pow_succ]
      rw [← ih]
      unfold ordered
      split_ifs <;> ring
    · simp [h]

end BCCK.FundamentalKernel
