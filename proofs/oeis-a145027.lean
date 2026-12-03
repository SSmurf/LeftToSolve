import OMAStatements.S_oeis_a145027
import Mathlib

namespace OMA.Aux145027

open OMA.S_oeis_a145027

theorem row_succ (k : ℕ) : matrixRow (k + 1) =
    (2 * (matrixRow k).1 - (matrixRow k).2.2.2, (matrixRow k).1, (matrixRow k).2.1,
      (matrixRow k).2.2.1) := by
  rw [matrixRow]

theorem z_rec (k : ℕ) : (matrixRow (k + 4)).2.2.2 =
    2 * (matrixRow (k + 3)).2.2.2 - (matrixRow k).2.2.2 := by
  rw [row_succ (k + 3), row_succ (k + 2), row_succ (k + 1), row_succ k]

theorem A_eq (n : ℕ) (h : 5 ≤ n) : A000382 n = (matrixRow (n - 2)).2.2.2 := by
  unfold A000382
  rw [if_neg (by omega), if_neg (by omega)]

theorem key : ∀ m : ℕ,
    (a (m + 4) : ℤ) = (matrixRow (m + 4)).2.2.2 - (matrixRow (m + 3)).2.2.2 ∧
    (a (m + 5) : ℤ) = (matrixRow (m + 5)).2.2.2 - (matrixRow (m + 4)).2.2.2 ∧
    (a (m + 6) : ℤ) = (matrixRow (m + 6)).2.2.2 - (matrixRow (m + 5)).2.2.2 := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have ha : a (m + 1 + 6) = a (m + 6) + a (m + 5) + a (m + 4) := by
      show a (m + 3 + 4) = _
      rw [a]
    have hz := z_rec (m + 3)
    rw [ha]
    push_cast
    rw [h1, h2, h3]
    show _ = (matrixRow (m + 3 + 4)).2.2.2 - (matrixRow (m + 3 + 3)).2.2.2
    rw [hz]
    ring

end OMA.Aux145027

open OMA.Aux145027 OMA.S_oeis_a145027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [A_eq (m + 4 + 2) (by omega), A_eq (m + 4 + 1) (by omega)]
  exact (key m).1
