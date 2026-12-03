import OMAStatements.S_oeis_a305314
import Mathlib

namespace OMA.Aux305314

lemma cassini (n : ℕ) :
    Nat.fib (2*n+2) ^ 2 + 1 = Nat.fib (2*n+1) ^ 2 + Nat.fib (2*n+1) * Nat.fib (2*n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e3 : Nat.fib (2*(n+1)+1) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
      rw [show 2*(n+1)+1 = (2*n+1) + 2 from by ring, Nat.fib_add_two]
    have e4 : Nat.fib (2*(n+1)+2) = Nat.fib (2*n+2) + Nat.fib (2*(n+1)+1) := by
      rw [show 2*(n+1)+2 = (2*n+2) + 2 from by ring, Nat.fib_add_two,
        show 2*n+2+1 = 2*(n+1)+1 from by ring]
    rw [e4, e3]
    nlinarith [ih]

end OMA.Aux305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  have h := OMA.Aux305314.cassini n
  have e3 : Nat.fib (2*n+3) = Nat.fib (2*n+1) + Nat.fib (2*n+2) := by
    rw [show 2*n+3 = (2*n+1) + 2 from by ring, Nat.fib_add_two]
  refine ⟨Nat.fib_pos.mpr (by omega), by rw [e3]; omega, ?_⟩
  rw [e3]
  nlinarith [h]
