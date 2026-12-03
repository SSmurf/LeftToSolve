import OMAStatements.S_oeis_a173515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  refine ⟨(N + 2) ^ 3 - 2, ?_, 1, 1, N + 2, one_pos, one_pos, by omega, ?_⟩
  · have : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  · have : 2 ≤ (N + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (N + 2))
    omega
