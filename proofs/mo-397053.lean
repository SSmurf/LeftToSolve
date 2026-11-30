import OMAStatements.S_mo_397053

theorem OMA.solution : type_of% @OMA.S_mo_397053.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [OMA.S_mo_397053.step, Prod.mk.injEq, true_and]
    rw [Nat.fib_add_two, Nat.add_comm]
