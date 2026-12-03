import OMAStatements.S_mo_436347

open OMA.S_mo_436347 in
theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  refine ⟨fun i => (a % 2 ^ k).testBit i, ?_, fun h => ?_⟩
  · simp only [cylinder, Set.mem_ofPred_eq]
    intro i hi
    simp [Nat.testBit_mod_two_pow, hi]
  · have hT : IsTest (fun n w => w = (k + n, a % 2 ^ k)) := by
      refine ⟨?_, ?_⟩
      · have hp : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.2 = (k + p.1, a % 2 ^ k)) :=
          Primrec.eq.comp Primrec.snd
            (Primrec.pair (Primrec.nat_add.comp (Primrec.const k) Primrec.fst) (Primrec.const _))
        exact hp.computablePred.to_re
      · intro n s hs
        calc ∑ w ∈ s, (1 / 2 : ℝ) ^ w.1
            ≤ ∑ w ∈ ({(k + n, a % 2 ^ k)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ) ^ w.1 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro w hw
                simp [hs w hw]
              · intros
                positivity
          _ = (1 / 2 : ℝ) ^ (k + n) := by simp
          _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    obtain ⟨n, hn⟩ := h _ hT
    exact hn _ rfl (fun i _ => rfl)
