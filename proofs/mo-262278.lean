import OMAStatements.S_mo_262278

namespace P262278

def al : ℕ → ℕ := fun _ => 0

def be : ℕ → ℕ := fun n => if n = 0 then 0 else n + 1

theorem al_it (n x : ℕ) : al^[n + 1] x = 0 := by
  rw [Function.iterate_succ_apply']; rfl

theorem be_zero (m : ℕ) : be^[m] 0 = 0 :=
  Function.iterate_fixed (by simp [be]) m

theorem be_it (m n : ℕ) (hn : 1 ≤ n) : be^[m] n = n + m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [be]
    rw [if_neg (by omega)]
    omega

end P262278

open P262278 in
theorem OMA.solution : type_of% @OMA.S_mo_262278.main := by
  refine ⟨al, be, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m m'
    rcases n with _ | n
    · simp [be_zero]
    · rw [al_it, al_it, be_it m (n + 1) (by omega), show n + 1 + m = (n + m) + 1 by omega, al_it]
  · intro m n n'
    rcases n with _ | n
    · simp [be_zero]
    · rw [al_it, Function.iterate_zero, id, be_it m (n + 1) (by omega),
        be_it m (n + 1 + n') (by omega)]
      omega
  · rintro ⟨p, h1, -⟩
    have := h1 1
    simp [al] at this
  · rintro ⟨p, -, h2⟩
    have := h2 1
    simp [be] at this
  · rintro ⟨h1, -⟩
    have := h1 2
    simp [al] at this
