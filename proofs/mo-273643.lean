import OMAStatements.S_mo_273643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  refine ⟨(rows.biUnion fun i => Finset.univ.filter fun j => A i j = true)ᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    have : (rows.biUnion fun i => Finset.univ.filter fun j => A i j = true).card ≤ rows.card * d := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ rows, (Finset.univ.filter fun j => A i j = true).card ≤ ∑ _i ∈ rows, d :=
            Finset.sum_le_sum fun i _ => hA i
        _ = rows.card * d := by simp
    omega
  · intro i hi j hj
    rw [Finset.mem_compl, Finset.mem_biUnion] at hj
    by_contra h
    exact hj ⟨i, hi, by simpa using h⟩
