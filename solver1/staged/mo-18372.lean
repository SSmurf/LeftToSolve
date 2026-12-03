import OMAStatements.S_mo_18372

open OMA.S_mo_18372 in
/-- Two disjoint `k`-sets with the same colour would either share their least element
(colours at most `d + 1`) or both live in the last `2 k - 1` points (colour `d + 2`). -/
theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d hd A B hA hB hAB hne
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact absurd ((Finset.card_eq_zero.1 hA).trans (Finset.card_eq_zero.1 hB).symm) hne
    · exact h
  have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; exact hk)
  have hBne : B.Nonempty := Finset.card_pos.1 (by rw [hB]; exact hk)
  unfold col
  rw [dif_pos hAne, dif_pos hBne]
  intro heq
  by_cases ha : (A.min' hAne).val + 1 ≤ d + 1
  · by_cases hb : (B.min' hBne).val + 1 ≤ d + 1
    · rw [if_pos ha, if_pos hb] at heq
      have hm : A.min' hAne = B.min' hBne := Fin.ext (by omega)
      have h2 : A.min' hAne ∈ B := by
        rw [hm]
        exact Finset.min'_mem B hBne
      exact Finset.disjoint_left.1 hAB (Finset.min'_mem A hAne) h2
    · rw [if_pos ha, if_neg hb] at heq
      omega
  · by_cases hb : (B.min' hBne).val + 1 ≤ d + 1
    · rw [if_neg ha, if_pos hb] at heq
      omega
    · have hsub : (A ∪ B).map Fin.valEmbedding ⊆ Finset.Ico (d + 1) (2 * k + d) := by
        intro x hx
        simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        simp only [Finset.mem_Ico]
        refine ⟨?_, y.isLt⟩
        rcases Finset.mem_union.1 hy with hy | hy
        · have : (A.min' hAne).val ≤ y.val := Finset.min'_le A y hy
          omega
        · have : (B.min' hBne).val ≤ y.val := Finset.min'_le B y hy
          omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_union_of_disjoint hAB, hA, hB, Nat.card_Ico] at hcard
      omega
