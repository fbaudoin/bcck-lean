module
public import BCCK.WhiteHeatMildIdentity

/-! Summability of original predictable lifts through the actual Itô isometry. -/

@[expose] public section
namespace BCCK.RestartSeriesSummability

theorem hasSum_preimage {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →ₗᵢ[ℝ] B) (g : ℕ → A) (f : ℕ → B)
    (h : ∀ n, L (g n) = f (n+1)) (hs : Summable (fun n ↦ ‖f n‖)) :
    HasSum g (∑' n, g n) := by
  have hn : Summable (fun n ↦ ‖f (n+1)‖) := (summable_nat_add_iff 1).mpr hs
  have hnorm (n : ℕ) : ‖f (n+1)‖ = ‖g n‖ :=
    (congrArg norm (h n)).symm.trans (L.norm_map _)
  have hN : Summable (fun n ↦ ‖g n‖) := hn.congr hnorm
  have hG : Summable g := Summable.of_norm hN
  exact hG.hasSum

theorem exists_hasSum_preimage {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →ₗᵢ[ℝ] B) (g : ℕ → A) (f : ℕ → B)
    (h : ∀ n, L (g n) = f (n+1)) (hs : Summable (fun n ↦ ‖f n‖)) :
    ∃ b, HasSum g b :=
  ⟨_, hasSum_preimage L g f h hs⟩

end BCCK.RestartSeriesSummability
