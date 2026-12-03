import OMAStatements.S_oeis_a066886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a066886.main := by
  intro p hp σ _
  have h1 : ∑ i : Fin p, (σ i).val = ∑ i : Fin p, i.val :=
    Equiv.sum_comp σ (fun i : Fin p => i.val)
  have h2 : (∑ i : Fin p, i.val) * 2 = p * (p - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) p, Finset.sum_range_id_mul_two]
  have hs : ∑ i, OMA.S_oeis_a066886.entry p i (σ i) =
      p * ∑ i : Fin p, i.val + ∑ i : Fin p, (σ i).val + p := by
    simp only [OMA.S_oeis_a066886.entry, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hs, h1]
  have hp1 : 1 ≤ p := hp.one_lt.le
  apply (Nat.div_eq_of_eq_mul_left (by norm_num) _).symm
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  nlinarith [h2]
