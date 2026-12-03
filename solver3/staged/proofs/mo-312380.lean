import OMAStatements.S_mo_312380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312380.main := by
  refine ⟨?_, ?_⟩
  · intro n k S hn hS hk hint
    have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
      intro A hA B hB hAB
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_offDiag] at h1 h2
      have hsub : ({a, b} : Finset (Fin n)) ⊆ A ∩ B := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.2 ⟨h1.1, h2.1⟩
        · exact Finset.mem_inter.2 ⟨h1.2.1, h2.2.1⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_pair h1.2.2] at h3
      have := hint A hA B hB hAB
      omega
    have hcard := Finset.card_biUnion hdisj
    have hle : (S.biUnion fun A => A.offDiag).card ≤ (Finset.univ : Finset (Fin n)).offDiag.card :=
      Finset.card_le_card (by
        intro p hp
        obtain ⟨A, -, hpA⟩ := Finset.mem_biUnion.1 hp
        rw [Finset.mem_offDiag] at hpA ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hpA.2.2⟩)
    rw [hcard, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hle
    have hsum : ∑ A ∈ S, A.offDiag.card = n * (k * (k - 1)) := by
      rw [Finset.sum_congr rfl (fun A hA => by
        rw [Finset.offDiag_card, hk A hA]), Finset.sum_const, hS, smul_eq_mul,
        Nat.mul_sub_one k k]
    rw [hsum] at hle
    have h4 : n * n - n = n * (n - 1) := (Nat.mul_sub_one n n).symm
    rw [h4] at hle
    exact Nat.le_of_mul_le_mul_left hle hn
  · refine ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}, ?_, ?_, ?_⟩
    · decide
    · decide +kernel
    · decide +kernel
